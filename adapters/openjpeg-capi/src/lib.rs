use jpeg2000_decoder::{
    COOPERATIVE_DEADLINES_ENABLED, ChannelAssociation, ChannelDefinition, ChannelType, DecodeError,
    DecodeOptions, DecodeSelection, DecodedImageOutput, MalformedKind, TypedSamples, codestream,
    jp2,
};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const PREFIX_PLANES: usize = 4;

static LIVE_OWNED_PLANES: AtomicUsize = AtomicUsize::new(0);
static OWNED_PLANES: Mutex<Vec<(usize, usize, usize)>> = Mutex::new(Vec::new());

pub struct CompatImage {
    output: DecodedImageOutput,
    order: Vec<u16>,
}

impl CompatImage {
    fn new(output: DecodedImageOutput, reorder_cdef: bool) -> Self {
        let order = if reorder_cdef {
            cdef_component_order(&output)
        } else {
            Vec::new()
        };
        Self { output, order }
    }

    fn map_index(&self, index: u16) -> Option<u16> {
        if self.order.is_empty() {
            Some(index)
        } else {
            self.order.get(usize::from(index)).copied()
        }
    }
}

fn cdef_component_order(output: &DecodedImageOutput) -> Vec<u16> {
    let count = output.component_count();
    let Ok(count_u16) = u16::try_from(count) else {
        return Vec::new();
    };
    let defs_at = |index: u16| -> &[ChannelDefinition] {
        match output {
            DecodedImageOutput::Compact(c) => c
                .component(index)
                .map_or(&[], |comp| comp.channel_definitions()),
            DecodedImageOutput::Wide(w) => w
                .component(index)
                .map_or(&[], |comp| comp.channel_definitions()),
        }
    };
    if !(0..count_u16).any(|i| !defs_at(i).is_empty()) {
        return Vec::new();
    }
    let mut colors: Vec<(u16, u16)> = Vec::new();
    let mut implicit_colors: Vec<u16> = Vec::new();
    let mut alphas: Vec<u16> = Vec::new();
    let mut others: Vec<u16> = Vec::new();
    for index in 0..count_u16 {
        let defs = defs_at(index);
        if defs.is_empty() {
            implicit_colors.push(index);
            continue;
        }
        let mut color_assoc: Option<u16> = None;
        let mut is_alpha = false;
        for def in defs {
            match (def.channel_type(), def.association()) {
                (ChannelType::Color, ChannelAssociation::Color(assoc)) if assoc >= 1 => {
                    color_assoc = Some(color_assoc.map_or(assoc, |cur| cur.min(assoc)));
                }
                (
                    ChannelType::Color,
                    ChannelAssociation::WholeImage | ChannelAssociation::Unassociated,
                ) => {
                    color_assoc = Some(color_assoc.unwrap_or(u16::MAX));
                }
                (ChannelType::Opacity | ChannelType::PremultipliedOpacity, _) => {
                    is_alpha = true;
                }
                _ => {}
            }
        }
        if let Some(assoc) = color_assoc {
            colors.push((assoc, index));
        } else if is_alpha {
            alphas.push(index);
        } else {
            others.push(index);
        }
    }
    colors.sort_by_key(|&(assoc, index)| (assoc, index));
    let mut ordered = Vec::with_capacity(count);
    ordered.extend(colors.into_iter().map(|(_, index)| index));
    ordered.extend(implicit_colors);
    ordered.extend(alphas);
    ordered.extend(others);
    if ordered
        .iter()
        .enumerate()
        .all(|(pos, &idx)| usize::from(idx) == pos)
    {
        Vec::new()
    } else {
        ordered
    }
}

#[repr(C)]
pub struct Header {
    x0: u32,
    y0: u32,
    x1: u32,
    y1: u32,
    count: u32,
    color: i32,
    filled: u32,
    prefix: [Plane; PREFIX_PLANES],
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Plane {
    width: u32,
    height: u32,
    precision: u32,
    signed: u32,
    dx: u32,
    dy: u32,
    alpha: u32,
}

unsafe fn input<'a>(data: *const u8, size: usize) -> Option<&'a [u8]> {
    if data.is_null() || size == 0 || size > 16 * 1024 * 1024 {
        return None;
    }
    // The C adapter owns this allocation for the duration of the call.
    Some(unsafe { std::slice::from_raw_parts(data, size) })
}

// The caller must have validated lenient input with the crate's recovery API
// before reopening the JP2 metadata prefix.
fn parse_container<'a>(
    data: &'a [u8],
    limits: &jpeg2000_decoder::ResourceLimits,
    recovered: bool,
) -> Option<jp2::Jp2File<'a>> {
    match jp2::parse(data, limits) {
        Ok(file) => Some(file),
        Err(DecodeError::MalformedInput {
            offset,
            kind: MalformedKind::InvalidBoxLength | MalformedKind::TrailingData,
        }) if recovered => {
            let (prefix, suffix) = data.split_at_checked(usize::try_from(offset).ok()?)?;
            if !prefix.ends_with(&[0xff, 0xd9]) || !matches!(suffix, b"\r" | b"\n" | b"\r\n") {
                return None;
            }
            jp2::parse(prefix, limits).ok()
        }
        Err(_) => None,
    }
}

fn inspect(data: &[u8], boxed: bool, strict: bool) -> Option<(codestream::ImageSize, i32)> {
    let options = DecodeOptions::default();
    let limits = options.limits();
    let recovered = if strict {
        None
    } else {
        Some(jpeg2000_decoder::inspect_pdf_compatible(data, &options).ok()?)
    };
    let (stream, color) = if boxed {
        let file = parse_container(data, limits, recovered.is_some())?;
        if (strict && !file.file_type().is_compatible_with(jp2::BoxType::JP2_BRAND))
            || file.codestream_count() != 1
        {
            return None;
        }
        let color = match file.header.color.method {
            jp2::ColorMethod::Enumerated { color_space: 16 } => 1,
            jp2::ColorMethod::Enumerated { color_space: 17 } => 2,
            jp2::ColorMethod::Enumerated { color_space: 18 } => 3,
            jp2::ColorMethod::Enumerated { color_space: 12 } => 5,
            _ => 0,
        };
        (file.codestream(0).ok()?.data(), color)
    } else {
        if !data.starts_with(&[0xff, 0x4f]) {
            return None;
        }
        (data, 0)
    };
    let size = match recovered {
        Some(info) => info.image_size,
        None => codestream::parse(stream, limits).ok()?.image_size,
    };
    if size.components == 0
        || u64::from(size.width) * u64::from(size.height) > 32_000_000 / u64::from(size.components)
    {
        return None;
    }
    for i in 0..size.components {
        let c = size.component(i).ok()?;
        if !(1..=31).contains(&c.precision) {
            return None;
        }
    }
    Some((size, color))
}

fn project_plane(size: &codestream::ImageSize, index: u16, x1: u32, y1: u32) -> Option<Plane> {
    plane_from_component(
        size.component(index).ok()?,
        size.x_origin,
        size.y_origin,
        x1,
        y1,
    )
}

fn plane_from_component(
    c: codestream::ComponentInfo,
    x0: u32,
    y0: u32,
    x1: u32,
    y1: u32,
) -> Option<Plane> {
    let dx = u32::from(c.x_subsampling);
    let dy = u32::from(c.y_subsampling);
    if dx == 0 || dy == 0 {
        return None;
    }
    Some(Plane {
        width: x1.div_ceil(dx) - x0.div_ceil(dx),
        height: y1.div_ceil(dy) - y0.div_ceil(dy),
        precision: c.precision.into(),
        signed: c.signed.into(),
        dx,
        dy,
        alpha: 0,
    })
}

fn project_header(
    size: &codestream::ImageSize,
    color: i32,
    index: u32,
    batch: bool,
) -> Option<(Header, Plane)> {
    project_header_with(size, color, index, batch, |index, x1, y1| {
        project_plane(size, index, x1, y1)
    })
}

fn project_header_with(
    size: &codestream::ImageSize,
    color: i32,
    index: u32,
    batch: bool,
    project: impl Fn(u16, u32, u32) -> Option<Plane>,
) -> Option<(Header, Plane)> {
    let index = u16::try_from(index).ok()?;
    let x1 = size.x_origin.checked_add(size.width)?;
    let y1 = size.y_origin.checked_add(size.height)?;
    let plane = project(index, x1, y1)?;
    let mut header = Header {
        x0: size.x_origin,
        y0: size.y_origin,
        x1,
        y1,
        count: size.components.into(),
        color,
        filled: 0,
        prefix: [Plane::default(); PREFIX_PLANES],
    };
    if batch && index == 0 {
        header.prefix[0] = plane;
        header.filled = 1;
        for (index, slot) in (1..size.components).zip(header.prefix[1..].iter_mut()) {
            let Some(next) = project(index, x1, y1) else {
                break; // Let the shim reach this index after its C allocations.
            };
            *slot = next;
            header.filled += 1;
        }
    }
    Some((header, plane))
}

#[unsafe(no_mangle)]
/// # Safety
/// `data` must point to `len` readable bytes. The output references must be
/// valid, exclusive, and disjoint from the input.
pub unsafe extern "C" fn jpeg2000_compat_inspect_v3(
    data: *const u8,
    len: usize,
    boxed: bool,
    strict: bool,
    index: u32,
    header: &mut Header,
    plane: &mut Plane,
) -> bool {
    let Some((size, color)) =
        (unsafe { input(data, len) }).and_then(|bytes| inspect(bytes, boxed, strict))
    else {
        return false;
    };
    let Some((projected, selected)) =
        project_header(&size, color, index, !COOPERATIVE_DEADLINES_ENABLED)
    else {
        return false;
    };
    *header = projected;
    *plane = selected;
    true
}

#[unsafe(no_mangle)]
/// # Safety
/// `data` must point to `len` readable bytes. A non-null result must be released
/// exactly once with `jpeg2000_compat_destroy_v3`.
pub unsafe extern "C" fn jpeg2000_compat_decode_v3(
    data: *const u8,
    len: usize,
    boxed: bool,
    indexed: bool,
    strict: bool,
    reduce: u8,
) -> *mut CompatImage {
    let Some(bytes) = (unsafe { input(data, len) }) else {
        return std::ptr::null_mut();
    };
    let Ok(limits) =
        jpeg2000_decoder::ResourceLimits::default().with_maximum_decoded_bytes(256 * 1024 * 1024)
    else {
        return std::ptr::null_mut();
    };
    let options = DecodeOptions::new(limits);
    let selection = DecodeSelection::default().with_discard_levels(reduce);
    let result = if boxed && indexed {
        let recovered =
            !strict && jpeg2000_decoder::inspect_pdf_compatible(bytes, &options).is_ok();
        if !strict && !recovered {
            return std::ptr::null_mut();
        }
        let Some(file) = parse_container(bytes, options.limits(), recovered) else {
            return std::ptr::null_mut();
        };
        if (strict && !file.file_type().is_compatible_with(jp2::BoxType::JP2_BRAND))
            || file.codestream_count() != 1
        {
            return std::ptr::null_mut();
        }
        file.codestream(0).and_then(|stream| {
            let stream = stream.data();
            if !recovered {
                jpeg2000_decoder::decode_codestream_selected_compact(stream, &options, &selection)
            } else {
                jpeg2000_decoder::decode_pdf_compatible_compact(stream, &options, &selection)
            }
        })
    } else if !strict {
        jpeg2000_decoder::decode_pdf_compatible_compact(bytes, &options, &selection)
    } else if boxed {
        jpeg2000_decoder::decode_jp2_selected_compact(bytes, &options, &selection)
    } else {
        jpeg2000_decoder::decode_codestream_selected_compact(bytes, &options, &selection)
    };
    result.map_or(std::ptr::null_mut(), |image| {
        Box::into_raw(Box::new(CompatImage::new(image, boxed && !indexed)))
    })
}

fn plane_alpha(definitions: &[jpeg2000_decoder::ChannelDefinition]) -> u32 {
    definitions
        .iter()
        .find_map(|definition| match definition.channel_type() {
            ChannelType::Opacity => Some(1),
            ChannelType::PremultipliedOpacity => Some(2),
            _ => None,
        })
        .unwrap_or(0)
}

#[unsafe(no_mangle)]
/// # Safety
/// `image` must be a live result of `jpeg2000_compat_decode_v3`; `plane` must be
/// a valid, exclusive output reference.
pub unsafe extern "C" fn jpeg2000_compat_plane_v3(
    image: &CompatImage,
    index: u32,
    plane: &mut Plane,
) -> bool {
    let Ok(index) = u16::try_from(index) else {
        return false;
    };
    let Some(index) = image.map_index(index) else {
        return false;
    };
    match &image.output {
        DecodedImageOutput::Compact(compact) => {
            let Ok(c) = compact.component(index) else {
                return false;
            };
            let info = c.info();
            *plane = Plane {
                width: c.width(),
                height: c.height(),
                precision: info.precision.into(),
                signed: info.signed.into(),
                dx: info.x_subsampling.into(),
                dy: info.y_subsampling.into(),
                alpha: plane_alpha(c.channel_definitions()),
            };
            true
        }
        DecodedImageOutput::Wide(wide) => {
            let Ok(c) = wide.component(index) else {
                return false;
            };
            let info = c.info();
            *plane = Plane {
                width: c.width(),
                height: c.height(),
                precision: info.precision.into(),
                signed: info.signed.into(),
                dx: info.x_subsampling.into(),
                dy: info.y_subsampling.into(),
                alpha: plane_alpha(c.channel_definitions()),
            };
            true
        }
    }
}

#[unsafe(no_mangle)]
/// # Safety
/// `image` must be a live result of `jpeg2000_compat_decode_v3`.
pub unsafe extern "C" fn jpeg2000_compat_component_count_v3(image: &CompatImage) -> usize {
    image.output.component_count()
}

#[unsafe(no_mangle)]
/// # Safety
/// `image` must be a live decoded image and `plane` a valid reference. `dest`
/// must point to `len` writable `i32` values, disjoint from the image and plane.
pub unsafe extern "C" fn jpeg2000_compat_copy_plane_v3(
    image: &CompatImage,
    index: u32,
    dest: *mut i32,
    len: usize,
    plane: &Plane,
) -> bool {
    let Ok(index) = u16::try_from(index) else {
        return false;
    };
    let Some(index) = image.map_index(index) else {
        return false;
    };
    if dest.is_null() {
        return false;
    }
    match &image.output {
        DecodedImageOutput::Compact(compact) => {
            let Ok(c) = compact.component(index) else {
                return false;
            };
            if c.width() != plane.width
                || c.height() != plane.height
                || u32::from(c.info().precision) != plane.precision
                || u32::from(c.info().signed) != plane.signed
                || len != c.samples().len()
            {
                return false;
            }
            // The C adapter allocates exactly len samples for this call.
            let out = unsafe { std::slice::from_raw_parts_mut(dest, len) };
            out.copy_from_slice(c.samples());
            true
        }
        DecodedImageOutput::Wide(wide) => {
            let Ok(c) = wide.component(index) else {
                return false;
            };
            if c.width() != plane.width
                || c.height() != plane.height
                || u32::from(c.info().precision) != plane.precision
                || u32::from(c.info().signed) != plane.signed
            {
                return false;
            }
            let sample_count = match c.samples() {
                TypedSamples::Signed(s) => s.len(),
                TypedSamples::Unsigned(s) => s.len(),
            };
            if len != sample_count {
                return false;
            }
            // The C adapter allocates exactly len samples for this call.
            let out = unsafe { std::slice::from_raw_parts_mut(dest, len) };
            match c.samples() {
                TypedSamples::Signed(s) => out
                    .iter_mut()
                    .zip(s)
                    .all(|(dst, &src)| i32::try_from(src).map(|v| *dst = v).is_ok()),
                TypedSamples::Unsigned(s) => out
                    .iter_mut()
                    .zip(s)
                    .all(|(dst, &src)| i32::try_from(src).map(|v| *dst = v).is_ok()),
            }
        }
    }
}

#[unsafe(no_mangle)]
/// # Safety
/// `image` must be a live, exclusively accessed result of `jpeg2000_compat_decode_v3`,
/// and `plane` must be a valid reference. A non-null returned pointer must be
/// released via `jpeg2000_compat_free_plane_v3`.
pub unsafe extern "C" fn jpeg2000_compat_take_plane_v3(
    image: &mut CompatImage,
    index: u32,
    len: usize,
    plane: &Plane,
) -> *mut i32 {
    let Ok(index) = u16::try_from(index) else {
        return std::ptr::null_mut();
    };
    let Some(index) = image.map_index(index) else {
        return std::ptr::null_mut();
    };
    let DecodedImageOutput::Compact(compact) = &mut image.output else {
        return std::ptr::null_mut();
    };
    let Some(c) = compact.component_mut(index) else {
        return std::ptr::null_mut();
    };
    if c.width() != plane.width
        || c.height() != plane.height
        || u32::from(c.info().precision) != plane.precision
        || u32::from(c.info().signed) != plane.signed
        || len == 0
        || len != c.samples().len()
    {
        return std::ptr::null_mut();
    }
    let mut samples = std::mem::ManuallyDrop::new(c.take_samples());
    let slice_len = samples.len();
    let slice_cap = samples.capacity();
    let ptr = samples.as_mut_ptr();
    let mut guard = OWNED_PLANES
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    guard.push((ptr as usize, slice_len, slice_cap));
    LIVE_OWNED_PLANES.fetch_add(1, Ordering::Release);
    ptr
}

#[unsafe(no_mangle)]
/// # Safety
/// `ptr` may be null, a live pointer previously returned by
/// `jpeg2000_compat_take_plane_v3`, or a foreign pointer (in which case this
/// returns `false` without dereferencing it).
pub unsafe extern "C" fn jpeg2000_compat_free_plane_v3(ptr: *mut i32) -> bool {
    if ptr.is_null() || LIVE_OWNED_PLANES.load(Ordering::Acquire) == 0 {
        return false;
    }
    let addr = ptr as usize;
    let entry = {
        let mut guard = OWNED_PLANES
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(pos) = guard.iter().position(|&(p, _, _)| p == addr) {
            let (_, len, cap) = guard.swap_remove(pos);
            LIVE_OWNED_PLANES.fetch_sub(1, Ordering::AcqRel);
            Some((len, cap))
        } else {
            None
        }
    };
    let Some((len, cap)) = entry else {
        return false;
    };
    drop(unsafe { Vec::from_raw_parts(ptr, len, cap) });
    true
}

#[unsafe(no_mangle)]
/// # Safety
/// `image` must be null or an unconsumed result of `jpeg2000_compat_decode_v3`,
/// with no outstanding references.
pub unsafe extern "C" fn jpeg2000_compat_destroy_v3(image: *mut CompatImage) {
    if !image.is_null() {
        drop(unsafe { Box::from_raw(image) });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn size(components: u16) -> codestream::ImageSize {
        let mut data =
            include_bytes!("../../../validation/generated/corpus/raw-minimal.j2k").to_vec();
        // Extend SIZ's component table without changing the packet payload:
        // these tests exercise header inspection, not entropy decode.
        data[40..42].copy_from_slice(&components.to_be_bytes());
        data[4..6].copy_from_slice(&(38 + 3 * components).to_be_bytes());
        data.splice(45..45, (1..components).flat_map(|i| [7, 1 + i as u8, 1]));
        inspect(&data, false, true).unwrap().0
    }

    fn fields(p: Plane) -> [u32; 7] {
        [
            p.width,
            p.height,
            p.precision,
            p.signed,
            p.dx,
            p.dy,
            p.alpha,
        ]
    }

    #[test]
    fn leading_prefix_matches_per_index_projection() {
        for count in [1, 3, 4, 5] {
            let size = size(count);
            let (header, first) = project_header(&size, 17, 0, true).unwrap();
            assert_eq!(header.filled, u32::from(count.min(4)));
            assert_eq!((header.count, header.color), (u32::from(count), 17));
            assert_eq!(fields(first), fields(header.prefix[0]));
            for i in 0..header.count {
                let (single, plane) = project_header(&size, 17, i, false).unwrap();
                assert_eq!(single.filled, 0);
                assert_eq!(plane.dx, i + 1);
                if i < header.filled {
                    assert_eq!(fields(header.prefix[i as usize]), fields(plane));
                }
            }
        }
    }

    #[test]
    fn invalid_index_and_endpoint_overflow_refuse_projection() {
        let mut size = size(1);
        assert!(project_header(&size, 0, 1, true).is_none());
        assert!(project_header(&size, 0, 1 << 16, true).is_none());
        size.x_origin = u32::MAX;
        assert!(project_header(&size, 0, 0, true).is_none());
    }

    #[test]
    fn later_zero_sampling_stops_prefix_without_failing_plane_zero() {
        let size = size(4);
        let project = |index, x1, y1| {
            let mut component = size.component(index).ok()?;
            if index == 2 {
                component.x_subsampling = 0;
            }
            plane_from_component(component, size.x_origin, size.y_origin, x1, y1)
        };
        let (header, first) = project_header_with(&size, 0, 0, true, project).unwrap();
        assert_eq!(header.filled, 2);
        assert_eq!(fields(header.prefix[0]), fields(first));
        assert!(project_header_with(&size, 0, 2, false, project).is_none());
        assert!(project_header_with(&size, 0, 3, false, project).is_some());
    }

    fn jp2_box(box_type: &[u8; 4], payload: &[u8]) -> Vec<u8> {
        let len = (8 + payload.len()) as u32;
        let mut out = Vec::with_capacity(len as usize);
        out.extend_from_slice(&len.to_be_bytes());
        out.extend_from_slice(box_type);
        out.extend_from_slice(payload);
        out
    }

    fn jp2_with_brands(primary: &[u8; 4], compat: &[&[u8; 4]], stream_count: usize) -> Vec<u8> {
        let raw = include_bytes!("../../../validation/generated/corpus/raw-minimal.j2k");
        let mut ftyp = Vec::new();
        ftyp.extend_from_slice(primary);
        ftyp.extend_from_slice(&0u32.to_be_bytes());
        for brand in compat {
            ftyp.extend_from_slice(*brand);
        }
        let mut ihdr = Vec::new();
        ihdr.extend_from_slice(&1u32.to_be_bytes());
        ihdr.extend_from_slice(&1u32.to_be_bytes());
        ihdr.extend_from_slice(&1u16.to_be_bytes());
        ihdr.extend_from_slice(&[7, 7, 0, 0]);
        let colr = [1u8, 0, 0, 0, 0, 0, 17];
        let mut jp2h = Vec::new();
        jp2h.extend_from_slice(&jp2_box(b"ihdr", &ihdr));
        jp2h.extend_from_slice(&jp2_box(b"colr", &colr));

        let mut out = Vec::new();
        out.extend_from_slice(&jp2_box(b"jP  ", &[0x0d, 0x0a, 0x87, 0x0a]));
        out.extend_from_slice(&jp2_box(b"ftyp", &ftyp));
        out.extend_from_slice(&jp2_box(b"jp2h", &jp2h));
        for _ in 0..stream_count {
            out.extend_from_slice(&jp2_box(b"jp2c", raw));
        }
        out
    }

    #[test]
    fn strict_inspect_and_decode_accept_jpx_primary_brand_with_jp2_compat() {
        let data = jp2_with_brands(b"jpx ", &[b"jpx ", b"jp2 ", b"jpxb"], 1);
        let (size, color) = inspect(&data, true, true).expect("strict inspect should accept");
        assert_eq!(
            (size.width, size.height, size.components, color),
            (1, 1, 1, 2)
        );

        let core = jpeg2000_decoder::decode_jp2_selected(
            &data,
            &DecodeOptions::default(),
            &DecodeSelection::default(),
        )
        .expect("core strict decode_jp2_selected should accept");

        for indexed in [false, true] {
            let image = unsafe {
                jpeg2000_compat_decode_v3(data.as_ptr(), data.len(), true, indexed, true, 0)
            };
            assert!(
                !image.is_null(),
                "strict decode should succeed for indexed={indexed}"
            );
            unsafe {
                assert_eq!(
                    jpeg2000_compat_component_count_v3(&*image),
                    core.components().len()
                );
                jpeg2000_compat_destroy_v3(image);
            }
        }
    }

    #[test]
    fn strict_inspect_and_decode_reject_non_jp2_compat_jpx_and_multi_stream() {
        let jpx_minimal = include_bytes!("../../../validation/generated/corpus/jpx-minimal.jpx");
        assert!(inspect(jpx_minimal, true, true).is_none());
        assert!(inspect(jpx_minimal, true, false).is_some());
        for indexed in [false, true] {
            let strict = unsafe {
                jpeg2000_compat_decode_v3(
                    jpx_minimal.as_ptr(),
                    jpx_minimal.len(),
                    true,
                    indexed,
                    true,
                    0,
                )
            };
            assert!(
                strict.is_null(),
                "strict decode must reject jpx-minimal for indexed={indexed}"
            );
        }

        let two_streams = jp2_with_brands(b"jpx ", &[b"jpx ", b"jp2 "], 2);
        assert!(inspect(&two_streams, true, true).is_none());
        for indexed in [false, true] {
            let strict = unsafe {
                jpeg2000_compat_decode_v3(
                    two_streams.as_ptr(),
                    two_streams.len(),
                    true,
                    indexed,
                    true,
                    0,
                )
            };
            assert!(
                strict.is_null(),
                "strict decode must reject multi-stream JPX for indexed={indexed}"
            );
        }
    }

    #[test]
    fn take_plane_hands_off_owned_i32_and_free_plane_is_safe_on_double_and_foreign() {
        let data = jp2_with_brands(b"jp2 ", &[b"jp2 "], 1);
        let core = jpeg2000_decoder::decode_jp2_selected(
            &data,
            &DecodeOptions::default(),
            &DecodeSelection::default(),
        )
        .unwrap();
        let expected: Vec<i32> = match core.components()[0].samples() {
            TypedSamples::Unsigned(s) => s.iter().map(|&v| v as i32).collect(),
            TypedSamples::Signed(s) => s.iter().map(|&v| v as i32).collect(),
        };

        let decoded =
            unsafe { jpeg2000_compat_decode_v3(data.as_ptr(), data.len(), true, false, false, 0) };
        assert!(!decoded.is_null());
        unsafe {
            assert!(
                (*decoded).output.is_compact(),
                "1x1 JP2 should use compact output"
            );
            let mut plane = Plane::default();
            assert!(jpeg2000_compat_plane_v3(&*decoded, 0, &mut plane));
            let len = (plane.width as usize) * (plane.height as usize);
            assert_eq!(len, expected.len());

            // Copy path works before taking.
            let mut copied = vec![0_i32; len];
            assert!(jpeg2000_compat_copy_plane_v3(
                &*decoded,
                0,
                copied.as_mut_ptr(),
                len,
                &plane
            ));
            assert_eq!(copied, expected);

            // Take plane transfers ownership without copying or reallocating.
            let before_ptr = match &(*decoded).output {
                DecodedImageOutput::Compact(c) => c.components()[0].samples().as_ptr(),
                DecodedImageOutput::Wide(_) => unreachable!(),
            };
            let ptr = jpeg2000_compat_take_plane_v3(&mut *decoded, 0, len, &plane);
            assert!(!ptr.is_null());
            assert_eq!(ptr as *const i32, before_ptr);
            assert_eq!(std::slice::from_raw_parts(ptr, len), expected.as_slice());

            // Taking the same plane twice returns null cleanly.
            assert!(jpeg2000_compat_take_plane_v3(&mut *decoded, 0, len, &plane).is_null());

            // Non-owned pointer and null pointer return false without dereferencing.
            assert!(!jpeg2000_compat_free_plane_v3(std::ptr::null_mut()));
            let mut local = [42_i32; 4];
            assert!(!jpeg2000_compat_free_plane_v3(local.as_mut_ptr()));

            // Owned pointer frees cleanly once; double-free returns false.
            assert!(jpeg2000_compat_free_plane_v3(ptr));
            assert!(!jpeg2000_compat_free_plane_v3(ptr));

            jpeg2000_compat_destroy_v3(decoded);
        }
    }

    #[test]
    fn take_plane_returns_null_for_wide_output_and_copy_plane_succeeds() {
        let data = jp2_with_brands(b"jp2 ", &[b"jp2 "], 1);
        let wide = jpeg2000_decoder::decode_jp2_selected(
            &data,
            &DecodeOptions::default(),
            &DecodeSelection::default(),
        )
        .unwrap();
        let expected: Vec<i32> = match wide.components()[0].samples() {
            TypedSamples::Unsigned(s) => s.iter().map(|&v| v as i32).collect(),
            TypedSamples::Signed(s) => s.iter().map(|&v| v as i32).collect(),
        };
        let mut output = CompatImage::new(DecodedImageOutput::Wide(wide), false);
        let mut plane = Plane::default();
        unsafe {
            assert!(jpeg2000_compat_plane_v3(&output, 0, &mut plane));
            let len = (plane.width as usize) * (plane.height as usize);
            assert!(jpeg2000_compat_take_plane_v3(&mut output, 0, len, &plane).is_null());
            let mut buf = vec![0_i32; len];
            assert!(jpeg2000_compat_copy_plane_v3(
                &output,
                0,
                buf.as_mut_ptr(),
                len,
                &plane
            ));
            assert_eq!(buf, expected);
        }
    }

    #[test]
    fn cdef_reorders_reversed_rgb_and_alpha_first_planes() {
        let raw = include_bytes!("../../../validation/generated/corpus/raw-minimal.j2k");
        let mut ihdr = Vec::new();
        ihdr.extend_from_slice(&1u32.to_be_bytes());
        ihdr.extend_from_slice(&1u32.to_be_bytes());
        ihdr.extend_from_slice(&1u16.to_be_bytes());
        ihdr.extend_from_slice(&[7, 7, 0, 0]);
        let colr = [1u8, 0, 0, 0, 0, 0, 16];
        // 256-entry 4-column palette: index 128 -> (alpha=99, B=30, G=20, R=10).
        let mut pclr = Vec::new();
        pclr.extend_from_slice(&256u16.to_be_bytes());
        pclr.extend_from_slice(&[4, 7, 7, 7, 7]);
        for i in 0..256 {
            if i == 128 {
                pclr.extend_from_slice(&[99, 30, 20, 10]);
            } else {
                pclr.extend_from_slice(&[0, 0, 0, 0]);
            }
        }
        let cmap: [u8; 16] = [0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 2, 0, 0, 1, 3];
        // ch0 = Opacity(whole), ch1 = B(3), ch2 = G(2), ch3 = R(1).
        let cdef: [u8; 26] = [
            0, 4, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 0, 2, 0, 0, 0, 2, 0, 3, 0, 0, 0, 1,
        ];
        let mut jp2h = Vec::new();
        jp2h.extend_from_slice(&jp2_box(b"ihdr", &ihdr));
        jp2h.extend_from_slice(&jp2_box(b"colr", &colr));
        jp2h.extend_from_slice(&jp2_box(b"pclr", &pclr));
        jp2h.extend_from_slice(&jp2_box(b"cmap", &cmap));
        jp2h.extend_from_slice(&jp2_box(b"cdef", &cdef));
        let mut data = Vec::new();
        data.extend_from_slice(&jp2_box(b"jP  ", &[0x0d, 0x0a, 0x87, 0x0a]));
        data.extend_from_slice(&jp2_box(b"ftyp", b"jp2 \0\0\0\0jp2 "));
        data.extend_from_slice(&jp2_box(b"jp2h", &jp2h));
        data.extend_from_slice(&jp2_box(b"jp2c", raw));

        for strict in [true, false] {
            let decoded = unsafe {
                jpeg2000_compat_decode_v3(data.as_ptr(), data.len(), true, false, strict, 0)
            };
            assert!(!decoded.is_null());
            unsafe {
                assert_eq!(jpeg2000_compat_component_count_v3(&*decoded), 4);
                let expected = [(10_i32, 0_u32), (20, 0), (30, 0), (99, 1)];
                for (i, &(val, alpha)) in expected.iter().enumerate() {
                    let mut plane = Plane::default();
                    assert!(jpeg2000_compat_plane_v3(&*decoded, i as u32, &mut plane));
                    assert_eq!(plane.alpha, alpha);
                    let mut sample = [0_i32; 1];
                    assert!(jpeg2000_compat_copy_plane_v3(
                        &*decoded,
                        i as u32,
                        sample.as_mut_ptr(),
                        1,
                        &plane
                    ));
                    assert_eq!(sample[0], val);
                    let ptr = jpeg2000_compat_take_plane_v3(&mut *decoded, i as u32, 1, &plane);
                    assert!(!ptr.is_null());
                    assert_eq!(*ptr, val);
                    assert!(jpeg2000_compat_free_plane_v3(ptr));
                }
                jpeg2000_compat_destroy_v3(decoded);
            }
        }
    }
}
