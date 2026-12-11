use super::api::{decode_codestream_selected, decode_jp2_selected, validate_jp2_display_profile};
use super::arithmetic::checked_area_u32;
use super::execution::{
    decode_tile_parts_at, prepare_tile_decode_metadata, validate_part2_execution,
};
use super::pdf_compat::{
    decode_pdf_compatible, effective_input, output_header, pdf_eol_end, prepare_pdf_count_repair,
    prepare_pdf_input, validate_pdf_layout,
};
use super::pdf_present_tile::{automatic_tile, effective_selection, finish_report};
use super::private_legacy::{
    CompactTileScratch, tile_eligible_compact, try_decode_tile_i32, try_decode_tile_i32_into,
};
#[cfg(verus_keep_ghost)]
use super::private_legacy::{
    reconstruct_components_prefix_prepend, tile_packets_imply_trailer_packets,
};
use super::private_legacy_mallat::MallatPlaneI32;
#[cfg(verus_keep_ghost)]
use super::private_legacy_mallat::{mallat_plane_i32_view, mallat_planes_i32_view};
use super::selection::validate_selection;
#[cfg(verus_keep_ghost)]
use super::tile_part_index::optional_index_matches;
use super::tile_part_index::{
    collect_tile_parts_with_index, collect_tile_parts_with_index_into, prepare_tile_part_index,
    tile_index_slots,
};
use super::{codestream, jp2, registered_ceil_div_u32};
use crate::codestream::{CodestreamLayout, ComponentInfo, ImageSize};
use crate::image::{
    CompactComponent, CompactImage, DecodedImageOutput, assembly_component_crop,
    assembly_component_dimensions, assembly_selected_header, charge_assembly_bytes,
    compact_component_from_parts, compact_image_from_components_with_origin,
};
#[cfg(verus_keep_ghost)]
use crate::image::{
    assembly_size_view, channel_definition_view, compact_component_definitions,
    compact_component_output_view, compact_component_samples, compact_component_valid,
    compact_component_view, compact_component_view_known, compact_components_output_view,
    compact_components_valid, compact_components_view, compact_image_component_views,
    compact_image_components, compact_image_definition_views, compact_image_geometry,
    compact_image_valid, compact_image_value_view, compact_samples_nonnegative,
    compact_samples_view, decoded_image_output_outcome,
};
use crate::{DecodeError, DecodeOptions, DecodeSelection, MalformedKind, ResourceLimits};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
struct TileGridCursor {
    width: u32,
    height: u32,
    cur_x: u32,
    cur_y: u32,
    row_h: u32,
}

enum CompactPdfAttempt {
    Compact(CompactImage),
    UntrimmedError(DecodeError),
    Fallback,
}

#[cfg(verus_keep_ghost)]
verus! {

pub(super) open spec fn compact_precision_ok(info: ComponentInfo) -> bool {
    if info.signed {
        1 <= info.precision <= 31
    } else {
        1 <= info.precision <= 30
    }
}

pub(super) open spec fn compact_sample_matches_i64(
    sample: i64,
    fraction_bits: u8,
    info: ComponentInfo,
    out: i32,
) -> bool {
    compact_precision_ok(info)
        && (fraction_bits == 0u8 || fraction_bits == 16u8)
        && if info.signed {
            let min = crate::specs::part1_output_minimum(info.precision, true);
            let max = crate::specs::part1_output_maximum(info.precision, true);
            crate::specs::part1_decoded_signed_value(sample, fraction_bits, min, max)
                == Ok::<i64, DecodeError>(out as i64)
        } else {
            let level_shift = 1i64 << ((info.precision - 1) as u8);
            let unsigned_max = ((1u64 << info.precision) - 1) as u64;
            out >= 0i32
                && crate::specs::part1_decoded_unsigned_value(
                    sample,
                    fraction_bits,
                    level_shift,
                    unsigned_max,
                ) == Ok::<u64, DecodeError>(out as u64)
        }
}

spec fn tile_cursor_valid(c: TileGridCursor) -> bool {
    c.width > 0
        && c.height > 0
        && c.cur_x <= c.width
        && c.cur_y <= c.height
        && (c.cur_x == 0 ==> c.row_h == 0 && c.cur_y == 0)
        && (c.cur_x > 0 ==> c.row_h > 0 && c.cur_y as nat + c.row_h as nat <= c.height as nat)
}

spec fn tile_cursor_visited_cell(c: TileGridCursor, r: int, col: int) -> bool {
    r < c.cur_y as int || (r < c.cur_y as int + c.row_h as int && col < c.cur_x as int)
}

spec fn tile_cursor_complete(c: TileGridCursor) -> bool {
    c.cur_x == c.width && c.cur_y as nat + c.row_h as nat == c.height as nat
}

spec fn tile_cursor_visited_seq(c: TileGridCursor) -> Seq<bool> {
    Seq::new((c.width as nat) * (c.height as nat), |idx: int| {
        let r = idx / (c.width as int);
        let col = idx % (c.width as int);
        tile_cursor_visited_cell(c, r, col)
    })
}

pub open spec fn compact_pdf_typed_image(
    value: Result<crate::specs::Part2PdfTyped, DecodeError>,
) -> Result<crate::specs::Part1DecodedTypedImage, DecodeError> {
    match value {
        Ok((image, _recovery)) => Ok(image),
        Err(error) => Err(error),
    }
}

#[verifier::spinoff_prover]
proof fn lemma_compact_samples_match_typed(
    samples_i64: Seq<i64>,
    samples_i32: Seq<i32>,
    w: u32,
    h: u32,
    fraction_bits: u8,
    info: ComponentInfo,
    max_bytes: u64,
)
    requires
        samples_i64.len() == samples_i32.len(),
        compact_precision_ok(info),
        fraction_bits == 0u8 || fraction_bits == 16u8,
        crate::specs::part1_image_byte_budget(samples_i64.len(), 8, max_bytes) == Ok::<(), DecodeError>(()),
        forall|k: int| 0 <= k < samples_i64.len() ==>
            compact_sample_matches_i64(samples_i64[k], fraction_bits, info, #[trigger] samples_i32[k]),
    ensures
        crate::specs::part1_decoded_component_typed_samples(
            (w, h, info, fraction_bits, samples_i64),
            max_bytes,
        ) == Ok::<crate::specs::Part1TypedSampleSequence, DecodeError>(
            compact_samples_view(samples_i32, info.signed),
        ),
        !info.signed ==> compact_samples_nonnegative(samples_i32),
{
    if info.signed {
        lemma_compact_signed_prefix(samples_i64, samples_i32, fraction_bits, info, samples_i64.len());
        let expected = Seq::new(samples_i32.len(), |i: int| samples_i32[i] as i64);
        assert(expected.take(samples_i32.len() as int) =~= expected);
    } else {
        lemma_compact_unsigned_prefix(samples_i64, samples_i32, fraction_bits, info, samples_i64.len());
        let expected = Seq::new(samples_i32.len(), |i: int| samples_i32[i] as u64);
        assert(expected.take(samples_i32.len() as int) =~= expected);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_compact_signed_prefix(
    samples_i64: Seq<i64>,
    samples_i32: Seq<i32>,
    fraction_bits: u8,
    info: ComponentInfo,
    count: nat,
)
    requires
        count <= samples_i64.len(),
        samples_i64.len() == samples_i32.len(),
        info.signed,
        compact_precision_ok(info),
        fraction_bits == 0u8 || fraction_bits == 16u8,
        forall|k: int| 0 <= k < samples_i64.len() ==>
            compact_sample_matches_i64(samples_i64[k], fraction_bits, info, #[trigger] samples_i32[k]),
    ensures
        crate::specs::part1_decoded_signed_prefix(samples_i64, fraction_bits, info.precision, count)
            == Ok::<Seq<i64>, DecodeError>(
                Seq::new(samples_i32.len(), |i: int| samples_i32[i] as i64).take(count as int),
            ),
    decreases count,
{
    let full = Seq::new(samples_i32.len(), |i: int| samples_i32[i] as i64);
    if count == 0 {
        crate::proofs::production_impl::production_decoded_signed_empty(
            samples_i64, fraction_bits, info.precision,
        );
        assert(full.take(0) =~= Seq::empty());
    } else {
        lemma_compact_signed_prefix(samples_i64, samples_i32, fraction_bits, info, (count - 1) as nat);
        crate::proofs::production_impl::production_decoded_signed_step(
            samples_i64, fraction_bits, info.precision, (count - 1) as nat,
        );
        let idx = (count - 1) as int;
        let _ = samples_i32[idx];
        assert(full.take(idx).push(samples_i32[idx] as i64) =~= full.take(count as int));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_compact_unsigned_prefix(
    samples_i64: Seq<i64>,
    samples_i32: Seq<i32>,
    fraction_bits: u8,
    info: ComponentInfo,
    count: nat,
)
    requires
        count <= samples_i64.len(),
        samples_i64.len() == samples_i32.len(),
        !info.signed,
        compact_precision_ok(info),
        fraction_bits == 0u8 || fraction_bits == 16u8,
        forall|k: int| 0 <= k < samples_i64.len() ==>
            compact_sample_matches_i64(samples_i64[k], fraction_bits, info, #[trigger] samples_i32[k]),
    ensures
        crate::specs::part1_decoded_unsigned_prefix(samples_i64, fraction_bits, info.precision, count)
            == Ok::<Seq<u64>, DecodeError>(
                Seq::new(samples_i32.len(), |i: int| samples_i32[i] as u64).take(count as int),
            ),
    decreases count,
{
    let full = Seq::new(samples_i32.len(), |i: int| samples_i32[i] as u64);
    if count == 0 {
        crate::proofs::production_impl::production_decoded_unsigned_empty(
            samples_i64, fraction_bits, info.precision,
        );
        assert(full.take(0) =~= Seq::empty());
    } else {
        lemma_compact_unsigned_prefix(samples_i64, samples_i32, fraction_bits, info, (count - 1) as nat);
        crate::proofs::production_impl::production_decoded_unsigned_step(
            samples_i64, fraction_bits, info.precision, (count - 1) as nat,
        );
        let idx = (count - 1) as int;
        let _ = samples_i32[idx];
        assert(full.take(idx).push(samples_i32[idx] as u64) =~= full.take(count as int));
    }
}

spec fn part1_decoded_bytes_sum(
    decoded_comps: Seq<crate::specs::Part1DecodedComponentModel>,
    max_bytes: u64,
    count: nat,
) -> Result<u64, DecodeError>
    decreases count,
{
    if count == 0 {
        Ok(0u64)
    } else {
        match part1_decoded_bytes_sum(decoded_comps, max_bytes, (count - 1) as nat) {
            Err(e) => Err(e),
            Ok(prev) => {
                let dc = decoded_comps[count as int - 1];
                let step = crate::specs::part1_accumulate_decoded_bytes(dc.4.len(), prev, max_bytes);
                match step.0 {
                    Err(e) => Err(e),
                    Ok(()) => Ok(step.1),
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_compact_image_matches_decoded_typed(
    decoded_img: crate::specs::Part1DecodedImageModel,
    compact_img: CompactImage,
    max_bytes: u64,
    total_bytes: u64,
)
    requires
        decoded_img.0 == compact_image_geometry(&compact_img).0,
        decoded_img.1 == compact_image_geometry(&compact_img).1,
        decoded_img.2 == compact_image_geometry(&compact_img).2,
        decoded_img.3 == compact_image_geometry(&compact_img).3,
        decoded_img.4.len() == compact_image_components(&compact_img).len(),
        forall|c: int| 0 <= c < decoded_img.4.len() ==> {
            let dc = #[trigger] decoded_img.4[c];
            let cc = #[trigger] compact_image_components(&compact_img)[c];
            let cview = compact_component_view(&cc);
            dc.0 == cview.width
                && dc.1 == cview.height
                && dc.2 == cview.info
                && (dc.3 == 0u8 || dc.3 == 16u8)
                && compact_precision_ok(dc.2)
                && dc.4.len() == compact_component_samples(&cc).len()
                && compact_component_definitions(&cc).len() == 0
                && forall|k: int| 0 <= k < dc.4.len() ==>
                    compact_sample_matches_i64(dc.4[k], dc.3, dc.2, #[trigger] compact_component_samples(&cc)[k])
        },
        part1_decoded_bytes_sum(decoded_img.4, max_bytes, decoded_img.4.len()) == Ok(total_bytes),
    ensures
        crate::specs::part1_decoded_image_typed(decoded_img, max_bytes)
            == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(
                compact_image_value_view(compact_img),
            ),
        compact_image_valid(&compact_img),
{
    lemma_compact_components_typed_from_sum(
        decoded_img.4,
        compact_image_components(&compact_img),
        max_bytes,
        decoded_img.4.len(),
        total_bytes,
    );
    let comps = compact_image_components(&compact_img);
    assert(compact_components_view(comps).take(comps.len() as int) =~= compact_components_view(comps));
    assert(compact_image_definition_views(&compact_img)
        =~= Seq::new(comps.len(), |_i: int| Seq::<(crate::image::ChannelType, crate::image::ChannelAssociation)>::empty())) by {
        assert forall|i: int| 0 <= i < comps.len() implies
            compact_image_definition_views(&compact_img)[i]
                == Seq::<(crate::image::ChannelType, crate::image::ChannelAssociation)>::empty() by {
            let _ = decoded_img.4[i];
            let _ = comps[i];
            assert(compact_component_definitions(&comps[i]).len() == 0);
            assert(crate::image::channel_definition_views(compact_component_definitions(&comps[i])) =~= Seq::empty());
        }
    }
    assert forall|c: int| 0 <= c < comps.len() implies compact_component_valid(&#[trigger] comps[c]) by {
        let _ = decoded_img.4[c];
        let cc = comps[c];
        if !compact_component_view(&cc).info.signed {
            assert forall|k: int| 0 <= k < compact_component_samples(&cc).len() implies
                #[trigger] compact_component_samples(&cc)[k] >= 0i32 by {
                let _ = decoded_img.4[c].4[k];
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_compact_components_typed_from_sum(
    decoded_comps: Seq<crate::specs::Part1DecodedComponentModel>,
    compact_comps: Seq<CompactComponent>,
    max_bytes: u64,
    count: nat,
    bytes: u64,
)
    requires
        count <= decoded_comps.len(),
        decoded_comps.len() == compact_comps.len(),
        forall|c: int| 0 <= c < decoded_comps.len() ==> {
            let dc = #[trigger] decoded_comps[c];
            let cc = #[trigger] compact_comps[c];
            let cview = compact_component_view(&cc);
            dc.0 == cview.width
                && dc.1 == cview.height
                && dc.2 == cview.info
                && (dc.3 == 0u8 || dc.3 == 16u8)
                && compact_precision_ok(dc.2)
                && dc.4.len() == compact_component_samples(&cc).len()
                && compact_component_definitions(&cc).len() == 0
                && forall|k: int| 0 <= k < dc.4.len() ==>
                    compact_sample_matches_i64(dc.4[k], dc.3, dc.2, #[trigger] compact_component_samples(&cc)[k])
        },
        part1_decoded_bytes_sum(decoded_comps, max_bytes, count) == Ok(bytes),
    ensures
        crate::specs::part1_decoded_typed_components(decoded_comps, max_bytes, count)
            == Ok::<(Seq<crate::specs::Part1TypedComponentModel>, u64), DecodeError>(
                (compact_components_view(compact_comps).take(count as int), bytes),
            ),
    decreases count,
{
    let full = compact_components_view(compact_comps);
    if count == 0 {
        crate::proofs::production_impl::production_decoded_typed_components_empty(decoded_comps, max_bytes);
        assert(full.take(0) =~= Seq::empty());
    } else {
        let idx = (count - 1) as int;
        let prev_bytes = part1_decoded_bytes_sum(decoded_comps, max_bytes, idx as nat).get_Ok_0();
        lemma_compact_components_typed_from_sum(decoded_comps, compact_comps, max_bytes, idx as nat, prev_bytes);
        crate::proofs::production_impl::production_decoded_typed_components_step(decoded_comps, max_bytes, idx as nat);
        let dc = decoded_comps[idx];
        let cc = compact_comps[idx];
        compact_component_view_known(&cc);
        let step = crate::specs::part1_accumulate_decoded_bytes(dc.4.len(), prev_bytes, max_bytes);
        assert(step == (Ok::<(), DecodeError>(()), bytes));
        assert((dc.4.len() as nat) * 8 <= u64::MAX && (dc.4.len() as nat) * 8 <= bytes as nat && bytes <= max_bytes);
        assert(crate::specs::part1_image_byte_budget(dc.4.len(), 8, max_bytes) == Ok::<(), DecodeError>(()));
        lemma_compact_samples_match_typed(
            dc.4,
            compact_component_samples(&cc),
            dc.0,
            dc.1,
            dc.3,
            dc.2,
            max_bytes,
        );
        assert(full[idx] == (crate::specs::Part1TypedComponentModel {
            width: dc.0,
            height: dc.1,
            info: dc.2,
            samples: compact_samples_view(compact_component_samples(&cc), dc.2.signed),
        }));
        assert(full.take(idx).push(full[idx]) =~= full.take(count as int));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tile_rct_prefix(
    raw_tiles: Seq<crate::specs::Part1AssemblyTile>,
    len: usize,
    k: nat,
)
    requires
        raw_tiles.len() >= 3,
        crate::specs::part1_prepared_standard_admission(raw_tiles, false) == Ok(len),
        len == raw_tiles[0].6.len(),
        k <= len,
        forall|i: int| 0 <= i < len ==> {
            -2_147_483_648i64 <= #[trigger] raw_tiles[0].6[i] <= 2_147_483_647i64
                && -2_147_483_648i64 <= raw_tiles[1].6[i] <= 2_147_483_647i64
                && -2_147_483_648i64 <= raw_tiles[2].6[i] <= 2_147_483_647i64
        },
    ensures ({
        let res = crate::specs::part1_prepared_standard_prefix(raw_tiles, false, k);
        res.0 == Ok::<(), DecodeError>(())
            && res.1.len() == raw_tiles.len()
            && (forall|c: int| 0 <= c < raw_tiles.len() ==> {
                res.1[c].0 == raw_tiles[c].0
                    && res.1[c].1 == raw_tiles[c].1
                    && res.1[c].2 == raw_tiles[c].2
                    && res.1[c].3 == raw_tiles[c].3
                    && res.1[c].4 == raw_tiles[c].4
                    && res.1[c].5 == raw_tiles[c].5
                    && res.1[c].6.len() == raw_tiles[c].6.len()
                    && (c >= 3 ==> res.1[c] == raw_tiles[c])
            })
            && (forall|i: int| 0 <= i < len ==> {
                if i < k {
                    let y = raw_tiles[0].6[i];
                    let cb = raw_tiles[1].6[i];
                    let cr = raw_tiles[2].6[i];
                    let g = (y - (((cb + cr) as i64) >> 2i64)) as i64;
                    res.1[0].6[i] == (g + cr) as i64
                        && res.1[1].6[i] == g
                        && res.1[2].6[i] == (g + cb) as i64
                        && crate::specs::part1_component_values(y, cb, cr, false)
                            == Ok::<(i64, i64, i64), DecodeError>((res.1[0].6[i], res.1[1].6[i], res.1[2].6[i]))
                } else {
                    res.1[0].6[i] == raw_tiles[0].6[i]
                        && res.1[1].6[i] == raw_tiles[1].6[i]
                        && res.1[2].6[i] == raw_tiles[2].6[i]
                }
            })
    }),
    decreases k,
{
    if k == 0 {
        crate::proofs::production_impl::production_prepared_standard_empty(raw_tiles, false);
    } else {
        lemma_tile_rct_prefix(raw_tiles, len, (k - 1) as nat);
        crate::proofs::production_impl::production_prepared_standard_step(raw_tiles, false, (k - 1) as nat);
        let idx = (k - 1) as int;
        let y = raw_tiles[0].6[idx];
        let cb = raw_tiles[1].6[idx];
        let cr = raw_tiles[2].6[idx];
        let sum = (cb + cr) as i64;
        assert((sum >> 2i64) >= -1_073_741_824i64 && (sum >> 2i64) <= 1_073_741_824i64) by(bit_vector)
            requires -4_294_967_296i64 <= sum <= 4_294_967_294i64;
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tile_ict_prefix(
    raw_tiles: Seq<crate::specs::Part1AssemblyTile>,
    len: usize,
    k: nat,
)
    requires
        raw_tiles.len() >= 3,
        crate::specs::part1_prepared_standard_admission(raw_tiles, true) == Ok(len),
        len == raw_tiles[0].6.len(),
        k <= len,
        forall|i: int| 0 <= i < len ==> {
            -2_147_483_648i64 <= #[trigger] raw_tiles[0].6[i] <= 2_147_483_647i64
                && -2_147_483_648i64 <= raw_tiles[1].6[i] <= 2_147_483_647i64
                && -2_147_483_648i64 <= raw_tiles[2].6[i] <= 2_147_483_647i64
        },
    ensures ({
        let res = crate::specs::part1_prepared_standard_prefix(raw_tiles, true, k);
        res.0 == Ok::<(), DecodeError>(())
            && res.1.len() == raw_tiles.len()
            && (forall|c: int| 0 <= c < raw_tiles.len() ==> {
                res.1[c].0 == raw_tiles[c].0
                    && res.1[c].1 == raw_tiles[c].1
                    && res.1[c].2 == raw_tiles[c].2
                    && res.1[c].3 == raw_tiles[c].3
                    && res.1[c].4 == raw_tiles[c].4
                    && res.1[c].5 == raw_tiles[c].5
                    && res.1[c].6.len() == raw_tiles[c].6.len()
                    && (c >= 3 ==> res.1[c] == raw_tiles[c])
            })
            && (forall|i: int| 0 <= i < len ==> {
                if i < k {
                    let y = raw_tiles[0].6[i];
                    let cb = raw_tiles[1].6[i];
                    let cr = raw_tiles[2].6[i];
                    let r_mul = ((cr * 91_881i64 + 32_768i64) as i64) >> 16i64;
                    let g1_mul = ((cb * 22_553i64 + 32_768i64) as i64) >> 16i64;
                    let g2_mul = ((cr * 46_797i64 + 32_768i64) as i64) >> 16i64;
                    let b_mul = ((cb * 116_130i64 + 32_768i64) as i64) >> 16i64;
                    res.1[0].6[i] == y + r_mul
                        && res.1[1].6[i] == y - g1_mul - g2_mul
                        && res.1[2].6[i] == y + b_mul
                        && crate::specs::part1_component_values(y, cb, cr, true)
                            == Ok::<(i64, i64, i64), DecodeError>((res.1[0].6[i], res.1[1].6[i], res.1[2].6[i]))
                } else {
                    res.1[0].6[i] == raw_tiles[0].6[i]
                        && res.1[1].6[i] == raw_tiles[1].6[i]
                        && res.1[2].6[i] == raw_tiles[2].6[i]
                }
            })
    }),
    decreases k,
{
    if k == 0 {
        crate::proofs::production_impl::production_prepared_standard_empty(raw_tiles, true);
    } else {
        lemma_tile_ict_prefix(raw_tiles, len, (k - 1) as nat);
        crate::proofs::production_impl::production_prepared_standard_step(raw_tiles, true, (k - 1) as nat);
        let idx = (k - 1) as int;
        let y = raw_tiles[0].6[idx];
        let cb = raw_tiles[1].6[idx];
        let cr = raw_tiles[2].6[idx];
        let p_r = (cr * 91_881i64 + 32_768i64) as i64;
        let p_g1 = (cb * 22_553i64 + 32_768i64) as i64;
        let p_g2 = (cr * 46_797i64 + 32_768i64) as i64;
        let p_b = (cb * 116_130i64 + 32_768i64) as i64;
        assert(-10_000_000_000i64 <= (p_r >> 16i64) <= 10_000_000_000i64) by(bit_vector)
            requires -250_000_000_000_000i64 <= p_r <= 250_000_000_000_000i64;
        assert(-10_000_000_000i64 <= (p_g1 >> 16i64) <= 10_000_000_000i64) by(bit_vector)
            requires -250_000_000_000_000i64 <= p_g1 <= 250_000_000_000_000i64;
        assert(-10_000_000_000i64 <= (p_g2 >> 16i64) <= 10_000_000_000i64) by(bit_vector)
            requires -250_000_000_000_000i64 <= p_g2 <= 250_000_000_000_000i64;
        assert(-10_000_000_000i64 <= (p_b >> 16i64) <= 10_000_000_000i64) by(bit_vector)
            requires -300_000_000_000_000i64 <= p_b <= 300_000_000_000_000i64;
    }
}

#[verifier::spinoff_prover]
proof fn lemma_assembly_row_step(
    plane: crate::specs::Part1AssemblyPlane,
    tile: crate::specs::Part1AssemblyTile,
    x_start: u32,
    y: u32,
    crop_x0: u32,
    crop_y0: u32,
    width_count: nat,
)
    requires
        plane.0 > 0 && plane.1 > 0,
        plane.3.len() == (plane.0 as nat) * (plane.1 as nat),
        plane.3.len() <= usize::MAX,
        plane.4.len() == plane.3.len(),
        tile.3 > 0 && tile.4 > 0,
        tile.6.len() == (tile.3 as nat) * (tile.4 as nat),
        tile.6.len() <= usize::MAX,
        x_start >= crop_x0 && y >= crop_y0,
        x_start >= tile.1 && y >= tile.2,
        x_start as nat + width_count <= u32::MAX as nat,
        (x_start - crop_x0) as nat + width_count <= plane.0 as nat,
        (y - crop_y0) < plane.1,
        (x_start - tile.1) as nat + width_count <= tile.3 as nat,
        (y - tile.2) < tile.4,
        forall|dst_idx: int|
            ((y - crop_y0) as int) * (plane.0 as int) + (x_start - crop_x0) as int <= dst_idx
                && dst_idx < ((y - crop_y0) as int) * (plane.0 as int) + (x_start - crop_x0) as int + width_count as int ==>
                !#[trigger] plane.4[dst_idx],
    ensures ({
        let res = crate::specs::part1_assembly_row_prefix(
            plane, tile, x_start, y, Some((crop_x0, crop_y0)), width_count,
        );
        let dst_row = ((y - crop_y0) as int) * (plane.0 as int) + (x_start - crop_x0) as int;
        let src_row = ((y - tile.2) as int) * (tile.3 as int) + (x_start - tile.1) as int;
        res.0 == Ok::<(), DecodeError>(())
            && res.1.0 == plane.0 && res.1.1 == plane.1 && res.1.2 == plane.2
            && res.1.3 =~= Seq::new(plane.3.len(), |i: int|
                if dst_row <= i < dst_row + width_count {
                    tile.6[src_row + (i - dst_row)]
                } else {
                    plane.3[i]
                })
            && res.1.4 =~= Seq::new(plane.4.len(), |i: int|
                if dst_row <= i < dst_row + width_count { true } else { plane.4[i] })
    }),
    decreases width_count,
{
    if width_count == 0 {
        let res = crate::specs::part1_assembly_row_prefix(
            plane, tile, x_start, y, Some((crop_x0, crop_y0)), 0,
        );
        assert(res.1.3 =~= plane.3);
        assert(res.1.4 =~= plane.4);
    } else {
        let prev_k = (width_count - 1) as nat;
        lemma_assembly_row_step(plane, tile, x_start, y, crop_x0, crop_y0, prev_k);
        let x_cur = (x_start as nat + prev_k) as u32;
        let dy = (y - crop_y0) as u32;
        let sy = (y - tile.2) as u32;
        let dx = (x_cur - crop_x0) as u32;
        let sx = (x_cur - tile.1) as u32;
        assert(((dy as int) * (plane.0 as int) + (dx as int)) < plane.3.len() as int) by(nonlinear_arith)
            requires dy < plane.1, dx < plane.0, plane.3.len() == (plane.0 as nat) * (plane.1 as nat);
        assert(((sy as int) * (tile.3 as int) + (sx as int)) < tile.6.len() as int) by(nonlinear_arith)
            requires sy < tile.4, sx < tile.3, tile.6.len() == (tile.3 as nat) * (tile.4 as nat);
        assert(crate::specs::part1_transform_offset(dy, plane.0, dx)
            == Ok::<usize, DecodeError>(((dy as int) * (plane.0 as int) + (dx as int)) as usize));
        assert(crate::specs::part1_transform_offset(sy, tile.3, sx)
            == Ok::<usize, DecodeError>(((sy as int) * (tile.3 as int) + (sx as int)) as usize));
        let res = crate::specs::part1_assembly_row_prefix(
            plane, tile, x_start, y, Some((crop_x0, crop_y0)), width_count,
        );
        let dst_row = ((y - crop_y0) as int) * (plane.0 as int) + (x_start - crop_x0) as int;
        let src_row = ((y - tile.2) as int) * (tile.3 as int) + (x_start - tile.1) as int;
        assert(res.1.3 =~= Seq::new(plane.3.len(), |i: int|
            if dst_row <= i < dst_row + width_count {
                tile.6[src_row + (i - dst_row)]
            } else {
                plane.3[i]
            }));
        assert(res.1.4 =~= Seq::new(plane.4.len(), |i: int|
            if dst_row <= i < dst_row + width_count { true } else { plane.4[i] }));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_assembly_rect_step(
    plane: crate::specs::Part1AssemblyPlane,
    tile: crate::specs::Part1AssemblyTile,
    ix0: u32,
    iy0: u32,
    ix1: u32,
    iy1: u32,
    crop_x0: u32,
    crop_y0: u32,
    rows_done: nat,
)
    requires
        plane.0 > 0 && plane.1 > 0,
        plane.3.len() == (plane.0 as nat) * (plane.1 as nat),
        plane.3.len() <= usize::MAX,
        plane.4.len() == plane.3.len(),
        tile.3 > 0 && tile.4 > 0,
        tile.6.len() == (tile.3 as nat) * (tile.4 as nat),
        tile.6.len() <= usize::MAX,
        ix0 < ix1 && iy0 < iy1,
        rows_done <= (iy1 - iy0) as nat,
        ix0 >= crop_x0 && iy0 >= crop_y0,
        ix0 >= tile.1 && iy0 >= tile.2,
        (ix1 - crop_x0) <= plane.0 && (iy1 - crop_y0) <= plane.1,
        (ix1 - tile.1) <= tile.3 && (iy1 - tile.2) <= tile.4,
        forall|idx: int| 0 <= idx < plane.4.len() ==> ({
            let r = idx / (plane.0 as int);
            let col = idx % (plane.0 as int);
            ((iy0 - crop_y0) as int <= r && r < (iy1 - crop_y0) as int
                && (ix0 - crop_x0) as int <= col && col < (ix1 - crop_x0) as int) ==>
                !#[trigger] plane.4[idx]
        }),
    ensures ({
        let res = crate::specs::part1_assembly_rectangle_prefix(
            plane, tile, (ix0, iy0, ix1, iy1), Some((crop_x0, crop_y0)), rows_done,
        );
        let dx = (ix0 - crop_x0) as int;
        let dy = (iy0 - crop_y0) as int;
        let dw = (ix1 - ix0) as int;
        let sx = (ix0 - tile.1) as int;
        let sy = (iy0 - tile.2) as int;
        res.0 == Ok::<(), DecodeError>(())
            && res.1.0 == plane.0 && res.1.1 == plane.1 && res.1.2 == plane.2
            && res.1.3.len() == plane.3.len()
            && res.1.4.len() == plane.4.len()
            && (forall|idx: int| 0 <= idx < plane.3.len() ==> {
                let r = idx / (plane.0 as int);
                let col = idx % (plane.0 as int);
                let inside = dy <= r && r < dy + rows_done as int && dx <= col && col < dx + dw;
                if inside {
                    let sr = sy + (r - dy);
                    let sc = sx + (col - dx);
                    #[trigger] res.1.3[idx] == tile.6[sr * (tile.3 as int) + sc] && res.1.4[idx]
                } else {
                    #[trigger] res.1.3[idx] == plane.3[idx] && res.1.4[idx] == plane.4[idx]
                }
            })
    }),
    decreases rows_done,
{
    if rows_done == 0 {
        let _ = crate::specs::part1_assembly_rectangle_prefix(
            plane, tile, (ix0, iy0, ix1, iy1), Some((crop_x0, crop_y0)), 0,
        );
    } else {
        let prev_rows = (rows_done - 1) as nat;
        lemma_assembly_rect_step(plane, tile, ix0, iy0, ix1, iy1, crop_x0, crop_y0, prev_rows);
        let prev = crate::specs::part1_assembly_rectangle_prefix(
            plane, tile, (ix0, iy0, ix1, iy1), Some((crop_x0, crop_y0)), prev_rows,
        );
        let y_cur = (iy0 as nat + prev_rows) as u32;
        let dw = (ix1 - ix0) as nat;
        let dst_row_start = ((y_cur - crop_y0) as int) * (plane.0 as int) + (ix0 - crop_x0) as int;
        assert forall|dst_idx: int| dst_row_start <= dst_idx && dst_idx < dst_row_start + dw as int implies
            !#[trigger] prev.1.4[dst_idx] by {
            let j = dst_idx - dst_row_start;
            assert(0 <= dst_idx < plane.3.len() as int) by(nonlinear_arith)
                requires 0 <= (y_cur - crop_y0) < plane.1, 0 <= (ix0 - crop_x0) + j < plane.0,
                    plane.3.len() == (plane.0 as nat) * (plane.1 as nat),
                    dst_idx == ((y_cur - crop_y0) as int) * (plane.0 as int) + ((ix0 - crop_x0) as int + j);
            crate::specs::rowwise_index((y_cur - crop_y0) as int, (ix0 - crop_x0) as int + j, plane.0 as int);
            let _ = prev.1.3[dst_idx];
            let _ = plane.4[dst_idx];
        }
        lemma_assembly_row_step(prev.1, tile, ix0, y_cur, crop_x0, crop_y0, dw);
        let row_res = crate::specs::part1_assembly_row_prefix(
            prev.1, tile, ix0, y_cur, Some((crop_x0, crop_y0)), dw,
        );
        let res = crate::specs::part1_assembly_rectangle_prefix(
            plane, tile, (ix0, iy0, ix1, iy1), Some((crop_x0, crop_y0)), rows_done,
        );
        assert(res == row_res);
        let dx = (ix0 - crop_x0) as int;
        let dy = (iy0 - crop_y0) as int;
        let dw_i = (ix1 - ix0) as int;
        let sx = (ix0 - tile.1) as int;
        let sy = (iy0 - tile.2) as int;
        let dst_row = ((y_cur - crop_y0) as int) * (plane.0 as int) + dx;
        let src_row = ((y_cur - tile.2) as int) * (tile.3 as int) + sx;
        assert forall|idx: int| 0 <= idx < plane.3.len() implies {
            let r = idx / (plane.0 as int);
            let col = idx % (plane.0 as int);
            let inside = dy <= r && r < dy + rows_done as int && dx <= col && col < dx + dw_i;
            if inside {
                let sr = sy + (r - dy);
                let sc = sx + (col - dx);
                #[trigger] res.1.3[idx] == tile.6[sr * (tile.3 as int) + sc] && res.1.4[idx]
            } else {
                #[trigger] res.1.3[idx] == plane.3[idx] && res.1.4[idx] == plane.4[idx]
            }
        } by {
            crate::specs::rowwise_coordinates(idx, plane.0 as int, plane.1 as int);
            let r = idx / (plane.0 as int);
            let col = idx % (plane.0 as int);
            assert(r * (plane.0 as int) + col == idx);
            if r == (y_cur - crop_y0) as int && dx <= col && col < dx + dw_i {
                assert(dst_row <= idx && idx < dst_row + dw_i);
                assert(idx - dst_row == col - dx);
                assert(src_row + (idx - dst_row) == (sy + (r - dy)) * (tile.3 as int) + (sx + (col - dx)));
            } else {
                let _ = prev.1.3[idx];
                assert(!(dst_row <= idx && idx < dst_row + dw_i)) by(nonlinear_arith)
                    requires r * (plane.0 as int) + col == idx,
                        0 <= col < plane.0 as int,
                        dst_row == ((y_cur - crop_y0) as int) * (plane.0 as int) + dx,
                        0 <= dx && dx + dw_i <= plane.0 as int,
                        !(r == (y_cur - crop_y0) as int && dx <= col && col < dx + dw_i);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_assembly_tiles_append_batch(
    init_plane: crate::specs::Part1AssemblyPlane,
    prev_tiles: Seq<crate::specs::Part1AssemblyTile>,
    batch: Seq<crate::specs::Part1AssemblyTile>,
    mid_plane: crate::specs::Part1AssemblyPlane,
    after_plane: crate::specs::Part1AssemblyPlane,
    component: u16,
    crop: Option<(u32, u32, u32, u32)>,
    k: nat,
)
    requires
        k <= batch.len(),
        batch.len() <= u16::MAX as nat + 1,
        (component as int) < batch.len(),
        forall|j: int| 0 <= j < batch.len() ==> batch[j].0 == j as u16,
        crate::specs::part1_assembly_tiles_prefix(init_plane, prev_tiles, component, crop, prev_tiles.len())
            == (Ok::<(), DecodeError>(()), mid_plane),
        crate::specs::part1_assembly_tile_step(mid_plane, batch[component as int], component, crop)
            == (Ok::<(), DecodeError>(()), after_plane),
    ensures
        crate::specs::part1_assembly_tiles_prefix(
            init_plane,
            prev_tiles + batch,
            component,
            crop,
            prev_tiles.len() + k,
        ) == (Ok::<(), DecodeError>(()), if k <= component as nat { mid_plane } else { after_plane }),
    decreases k,
{
    let combined = prev_tiles + batch;
    if k == 0 {
        lemma_assembly_tiles_prefix_ext(init_plane, prev_tiles, combined, component, crop, prev_tiles.len());
    } else {
        let prev_k = (k - 1) as nat;
        lemma_assembly_tiles_append_batch(init_plane, prev_tiles, batch, mid_plane, after_plane, component, crop, prev_k);
        crate::proofs::production_impl::production_assembly_tiles_step(
            init_plane, combined, component, crop, prev_tiles.len() + prev_k,
        );
        assert(combined[(prev_tiles.len() + prev_k) as int] == batch[prev_k as int]);
        reveal(crate::specs::part1_assembly_tile_step);
        if prev_k < component as nat {
            assert(batch[prev_k as int].0 == prev_k as u16 && prev_k as u16 != component);
            assert(crate::specs::part1_assembly_tile_step(mid_plane, batch[prev_k as int], component, crop)
                == (Ok::<(), DecodeError>(()), mid_plane));
        } else if prev_k == component as nat {
            assert(batch[prev_k as int] == batch[component as int]);
        } else {
            assert(batch[prev_k as int].0 == prev_k as u16 && prev_k as u16 != component);
            assert(crate::specs::part1_assembly_tile_step(after_plane, batch[prev_k as int], component, crop)
                == (Ok::<(), DecodeError>(()), after_plane));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_assembly_tiles_prefix_ext(
    init_plane: crate::specs::Part1AssemblyPlane,
    a: Seq<crate::specs::Part1AssemblyTile>,
    b: Seq<crate::specs::Part1AssemblyTile>,
    component: u16,
    crop: Option<(u32, u32, u32, u32)>,
    count: nat,
)
    requires
        count <= a.len() && count <= b.len(),
        forall|i: int| 0 <= i < count ==> a[i] == b[i],
    ensures
        crate::specs::part1_assembly_tiles_prefix(init_plane, a, component, crop, count)
            == crate::specs::part1_assembly_tiles_prefix(init_plane, b, component, crop, count),
    decreases count,
{
    if count == 0 {
        crate::proofs::production_impl::production_assembly_tiles_empty(init_plane, a, component, crop);
        crate::proofs::production_impl::production_assembly_tiles_empty(init_plane, b, component, crop);
    } else {
        lemma_assembly_tiles_prefix_ext(init_plane, a, b, component, crop, (count - 1) as nat);
        crate::proofs::production_impl::production_assembly_tiles_step(init_plane, a, component, crop, (count - 1) as nat);
        crate::proofs::production_impl::production_assembly_tiles_step(init_plane, b, component, crop, (count - 1) as nat);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_no_nlt_tile_regions(
    layout: &CodestreamLayout<'_>,
    component: u16,
    extent: (u32, u32, u32, u32),
    scale: u32,
    tile_count: u64,
    tile: nat,
)
    requires
        tile <= tile_count,
        tile_count <= u16::MAX as u64 + 1,
        codestream::owned_extensions_view(&layout.info.part2_extensions).nonlinear.len() == 0,
        forall|p: int| 0 <= p < layout.tile_parts.len() ==>
            codestream::tile_parts_owned_view(layout.tile_parts@)[p].part2_extensions.nonlinear.len() == 0,
    ensures
        crate::specs::part2_nonlinear_tile_regions(
            layout, component, extent, scale, tile_count, tile, Seq::empty(),
        ) == Ok::<Seq<crate::specs::Part2NonlinearRegion>, DecodeError>(Seq::empty()),
    decreases tile_count - tile,
{
    reveal_with_fuel(crate::specs::part2_nonlinear_tile_regions, 1);
    if tile < tile_count {
        codestream::decoder_layout_input_fields(layout);
        lemma_no_nlt_tile_extensions(
            codestream::owned_extensions_view(&layout.info.part2_extensions),
            codestream::tile_parts_owned_view(layout.tile_parts@),
            tile as u16,
            layout.tile_parts@.len(),
        );
        let ext = crate::specs::part2_nonlinear_tile_extensions(
            codestream::owned_extensions_view(&layout.info.part2_extensions),
            codestream::tile_parts_owned_view(layout.tile_parts@),
            tile as u16,
            layout.tile_parts@.len(),
        );
        assert(ext.nonlinear.len() == 0);
        assert(crate::specs::part2_nonlinear_transform_for(ext.nonlinear, component, ext.nonlinear_local_count).is_none());
        lemma_no_nlt_tile_regions(layout, component, extent, scale, tile_count, tile + 1);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_no_nlt_tile_extensions(
    main_ext: crate::specs::Part2OwnedExtensions,
    parts: Seq<crate::specs::Part2OwnedTilePart>,
    tile: u16,
    count: nat,
)
    requires
        count <= parts.len(),
        main_ext.nonlinear.len() == 0,
        forall|p: int| 0 <= p < parts.len() ==> parts[p].part2_extensions.nonlinear.len() == 0,
    ensures
        crate::specs::part2_nonlinear_tile_extensions(main_ext, parts, tile, count).nonlinear.len() == 0,
    decreases count,
{
    if count > 0 {
        lemma_no_nlt_tile_extensions(main_ext, parts, tile, (count - 1) as nat);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_no_nlt_component_regions(
    layout: &CodestreamLayout<'_>,
    image_view: crate::specs::Part1DecodedTypedImage,
    scale: u32,
    component: nat,
)
    requires
        component <= layout.info.image_size.components as nat,
        codestream::owned_extensions_view(&layout.info.part2_extensions).nonlinear.len() == 0,
        forall|p: int| 0 <= p < layout.tile_parts.len() ==>
            codestream::tile_parts_owned_view(layout.tile_parts@)[p].part2_extensions.nonlinear.len() == 0,
        forall|c: int| 0 <= c < layout.info.image_size.components as int ==> {
            let ext = #[trigger] crate::specs::part2_nonlinear_component_extent(
                &layout.info.image_size, image_view, c as u16,
            );
            ext.is_ok() && ext.get_Ok_0().1 <= u16::MAX as u64 + 1
        },
    ensures
        crate::specs::part2_nonlinear_component_regions(
            layout, image_view, scale, component, Seq::empty(),
        ) == Ok::<Seq<crate::specs::Part2NonlinearRegion>, DecodeError>(Seq::empty()),
    decreases layout.info.image_size.components as nat - component,
{
    reveal_with_fuel(crate::specs::part2_nonlinear_component_regions, 1);
    codestream::decoder_layout_input_fields(layout);
    if component < layout.info.image_size.components as nat {
        let ext = crate::specs::part2_nonlinear_component_extent(
            &layout.info.image_size, image_view, component as u16,
        );
        let (bounds, tile_count) = ext.get_Ok_0();
        lemma_no_nlt_tile_regions(layout, component as u16, bounds, scale, tile_count, 0);
        lemma_no_nlt_component_regions(layout, image_view, scale, component + 1);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_validate_typed_output_components(
    components: Seq<crate::specs::Part1TypedComponentModel>,
    index: nat,
)
    requires
        index <= components.len(),
        forall|c: int| 0 <= c < components.len() ==> {
            let comp = #[trigger] components[c];
            let len = match comp.samples {
                crate::specs::Part1TypedSampleSequence::Signed(s) => s.len(),
                crate::specs::Part1TypedSampleSequence::Unsigned(s) => s.len(),
            };
            crate::specs::part1_component_output_shape_valid(comp.width, comp.height, len as usize)
        },
    ensures
        crate::specs::part1_validate_typed_output_components(components, index)
            == Ok::<(), DecodeError>(()),
    decreases components.len() - index,
{
    reveal_with_fuel(crate::specs::part1_validate_typed_output_components, 1);
    if index < components.len() {
        let _ = components[index as int];
        lemma_validate_typed_output_components(components, index + 1);
    }
}

} // verus!

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == compact_precision_ok(info),
))]
fn compact_precision_supported(info: ComponentInfo) -> bool {
    if info.signed {
        info.precision >= 1 && info.precision <= 31
    } else {
        info.precision >= 1 && info.precision <= 30
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        compact_precision_ok(info),
        fraction_bits == 0u8 || fraction_bits == 16u8,
        -100_000_000_000_000i64 <= sample <= 100_000_000_000_000i64,
    ensures
        compact_sample_matches_i64(sample, fraction_bits, info, result),
))]
fn finalize_sample_from_i64(sample: i64, fraction_bits: u8, info: ComponentInfo) -> i32 {
    let rounded = if fraction_bits == 0 {
        sample
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = (sample + 32_768i64) as i64;
            assert((1i64 << 15u32) == 32_768i64) by(bit_vector);
            assert((s >> 16u32) == (s >> 16i64)) by(bit_vector);
            assert(-10_000_000_000i64 <= (s >> 16i64) <= 10_000_000_000i64) by(bit_vector)
                requires -200_000_000_000_000i64 <= s <= 200_000_000_000_000i64;
        }
        (sample + 32_768) >> 16
    };
    let shift = u32::from(info.precision - 1);
    if info.signed {
        let half = 1_i64 << shift;
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = info.precision;
            assert(1i64 <= half && half <= 1_073_741_824i64) by(bit_vector)
                requires 1u8 <= p <= 31u8, shift == (p - 1) as u32, half == (1i64 << shift);
            assert(half == (1i64 << ((p - 1) as u8))) by(bit_vector)
                requires 1u8 <= p <= 31u8, shift == (p - 1) as u32, half == (1i64 << shift);
        }
        let min_v = -half;
        let max_v = half - 1;
        let clamped = if rounded < min_v {
            min_v
        } else if rounded > max_v {
            max_v
        } else {
            rounded
        };
        clamped as i32
    } else {
        let level_shift = 1_i64 << shift;
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = info.precision;
            assert(1u64 <= (1u64 << (p as u32)) && (1u64 << (p as u32)) <= 1_073_741_824u64) by(bit_vector)
                requires 1u8 <= p <= 30u8;
        }
        let unsigned_max = (1_u64 << u32::from(info.precision)) - 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = info.precision;
            assert(1i64 <= level_shift && level_shift <= 536_870_912i64) by(bit_vector)
                requires 1u8 <= p <= 30u8, shift == (p - 1) as u32, level_shift == (1i64 << shift);
            assert(level_shift == (1i64 << ((p - 1) as u8))) by(bit_vector)
                requires 1u8 <= p <= 30u8, shift == (p - 1) as u32, level_shift == (1i64 << shift);
            assert(1u64 <= unsigned_max && unsigned_max <= 1_073_741_823u64) by(bit_vector)
                requires 1u8 <= p <= 30u8, unsigned_max == ((1u64 << (p as u32)) - 1u64);
            assert(unsigned_max == ((1u64 << p) - 1u64)) by(bit_vector)
                requires 1u8 <= p <= 30u8, unsigned_max == ((1u64 << (p as u32)) - 1u64);
        }
        let max_i64 = unsigned_max as i64;
        let shifted = rounded + level_shift;
        if shifted <= 0 {
            0_i32
        } else if shifted > max_i64 {
            max_i64 as i32
        } else {
            shifted as i32
        }
    }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires lo <= hi,
    ensures
        lo <= result <= hi,
        v < lo ==> result == lo,
        v > hi ==> result == hi,
        lo <= v <= hi ==> result == v,
))]
fn clamp_i32(v: i32, lo: i32, hi: i32) -> i32 {
    let v = if v < lo { lo } else { v };
    if v > hi { hi } else { v }
}

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        v > i32::MAX - 32_768i32 ==> result == i32::MAX,
        v <= i32::MAX - 32_768i32 ==> result as int == v as int + 32_768,
))]
fn sat_add_32768_i32(v: i32) -> i32 {
    if v > i32::MAX - 32_768 {
        i32::MAX
    } else {
        v + 32_768
    }
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn lemma_sat_add_32768_shr16(v: i32, sat: i32)
    requires
        v > i32::MAX - 32_768i32 ==> sat == i32::MAX,
        v <= i32::MAX - 32_768i32 ==> sat as int == v as int + 32_768,
    ensures
        -32_768i32 <= (sat >> 16u32) <= 32_767i32,
        v <= i32::MAX - 32_768i32 ==>
            ((sat >> 16u32) as i64) == (((v as i64 + 32_768i64) as i64) >> 16i64),
        v > i32::MAX - 32_768i32 ==>
            (sat >> 16u32) == 32_767i32
            && (((v as i64 + 32_768i64) as i64) >> 16i64) == 32_768i64,
{
    assert(-32_768i32 <= (sat >> 16u32) && (sat >> 16u32) <= 32_767i32) by(bit_vector);
    if v <= i32::MAX - 32_768i32 {
        let s64: i64 = (v as i64 + 32_768i64) as i64;
        assert(((sat >> 16u32) as i64) == (s64 >> 16i64)) by(bit_vector)
            requires
                v <= 2_147_450_879i32,
                sat == (v + 32_768i32) as i32,
                s64 == (v as i64 + 32_768i64) as i64;
    } else {
        let s64: i64 = (v as i64 + 32_768i64) as i64;
        assert((sat >> 16u32) == 32_767i32 && (s64 >> 16i64) == 32_768i64) by(bit_vector)
            requires
                v > 2_147_450_879i32,
                sat == 2_147_483_647i32,
                s64 == (v as i64 + 32_768i64) as i64;
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        compact_precision_ok(info),
        fraction_bits == 0u8 || fraction_bits == 16u8,
    ensures
        final(samples).len() == old(samples).len(),
        forall|k: int| 0 <= k < old(samples).len() ==>
            compact_sample_matches_i64(old(samples)@[k] as i64, fraction_bits, info, #[trigger] final(samples)@[k]),
))]
fn finalize_plane_in_place_i32(samples: &mut [i32], fraction_bits: u8, info: ComponentInfo) {
    let len = samples.len();
    let shift = u32::from(info.precision - 1);
    if !info.signed {
        let level_shift = 1_i64 << shift;
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = info.precision;
            assert(1u64 <= (1u64 << (p as u32)) && (1u64 << (p as u32)) <= 1_073_741_824u64) by(bit_vector)
                requires 1u8 <= p <= 30u8;
        }
        let unsigned_max = (1_u64 << u32::from(info.precision)) - 1;
        let max_i64 = unsigned_max as i64;
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = info.precision;
            assert(1i64 <= level_shift && level_shift <= 536_870_912i64) by(bit_vector)
                requires 1u8 <= p <= 30u8, shift == (p - 1) as u32, level_shift == (1i64 << shift);
            assert(level_shift == (1i64 << ((p - 1) as u8))) by(bit_vector)
                requires 1u8 <= p <= 30u8, shift == (p - 1) as u32, level_shift == (1i64 << shift);
            assert(1u64 <= unsigned_max && unsigned_max <= 1_073_741_823u64) by(bit_vector)
                requires 1u8 <= p <= 30u8, unsigned_max == ((1u64 << (p as u32)) - 1u64);
            assert(unsigned_max == ((1u64 << p) - 1u64)) by(bit_vector)
                requires 1u8 <= p <= 30u8, unsigned_max == ((1u64 << (p as u32)) - 1u64);
        }
        let level_shift_i32 = level_shift as i32;
        let max_i32 = max_i64 as i32;
        if fraction_bits == 0 {
            let lo = -level_shift_i32;
            let hi = max_i32 - level_shift_i32;
            let mut i = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= len,
                    len == samples.len(),
                    len == old(samples).len(),
                    !info.signed && compact_precision_ok(info) && fraction_bits == 0u8,
                    level_shift == (1i64 << ((info.precision - 1) as u8)),
                    1i64 <= level_shift <= 536_870_912i64,
                    unsigned_max == ((1u64 << info.precision) - 1u64),
                    1u64 <= unsigned_max <= 1_073_741_823u64,
                    max_i64 == unsigned_max as i64,
                    level_shift_i32 as i64 == level_shift,
                    max_i32 as i64 == max_i64,
                    lo == -level_shift_i32,
                    hi == max_i32 - level_shift_i32,
                    lo <= hi,
                    forall|k: int| 0 <= k < i ==>
                        compact_sample_matches_i64(old(samples)@[k] as i64, 0u8, info, #[trigger] samples@[k]),
                    forall|k: int| i <= k < len ==> samples@[k] == old(samples)@[k],
                decreases len - i,
            ))]
            while i < len {
                samples[i] = clamp_i32(samples[i], lo, hi) + level_shift_i32;
                i += 1;
            }
        } else if info.precision <= 15 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = info.precision;
                assert((1i64 << 15u32) == 32_768i64) by(bit_vector);
                assert(1i64 <= level_shift && level_shift <= 16_384i64) by(bit_vector)
                    requires 1u8 <= p <= 15u8, shift == (p - 1) as u32, level_shift == (1i64 << shift);
                assert(1u64 <= unsigned_max && unsigned_max <= 32_767u64) by(bit_vector)
                    requires 1u8 <= p <= 15u8, unsigned_max == ((1u64 << (p as u32)) - 1u64);
            }
            let mut i = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= len,
                    len == samples.len(),
                    len == old(samples).len(),
                    !info.signed && compact_precision_ok(info) && fraction_bits == 16u8,
                    (1i64 << 15u32) == 32_768i64,
                    level_shift == (1i64 << ((info.precision - 1) as u8)),
                    1i64 <= level_shift <= 16_384i64,
                    unsigned_max == ((1u64 << info.precision) - 1u64),
                    1u64 <= unsigned_max <= 32_767u64,
                    max_i64 == unsigned_max as i64,
                    level_shift_i32 as i64 == level_shift,
                    max_i32 as i64 == max_i64,
                    forall|k: int| 0 <= k < i ==>
                        compact_sample_matches_i64(old(samples)@[k] as i64, 16u8, info, #[trigger] samples@[k]),
                    forall|k: int| i <= k < len ==> samples@[k] == old(samples)@[k],
                decreases len - i,
            ))]
            while i < len {
                let v = samples[i];
                let s = sat_add_32768_i32(v);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_sat_add_32768_shr16(v, s);
                }
                let shifted = (s >> 16) + level_shift_i32;
                samples[i] = clamp_i32(shifted, 0, max_i32);
                i += 1;
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((1i64 << 15u32) == 32_768i64) by(bit_vector);
            }
            let mut i = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= len,
                    len == samples.len(),
                    len == old(samples).len(),
                    !info.signed && compact_precision_ok(info) && fraction_bits == 16u8,
                    (1i64 << 15u32) == 32_768i64,
                    level_shift == (1i64 << ((info.precision - 1) as u8)),
                    1i64 <= level_shift <= 536_870_912i64,
                    unsigned_max == ((1u64 << info.precision) - 1u64),
                    1u64 <= unsigned_max <= 1_073_741_823u64,
                    max_i64 == unsigned_max as i64,
                    forall|k: int| 0 <= k < i ==>
                        compact_sample_matches_i64(old(samples)@[k] as i64, 16u8, info, #[trigger] samples@[k]),
                    forall|k: int| i <= k < len ==> samples@[k] == old(samples)@[k],
                decreases len - i,
            ))]
            while i < len {
                let s = i64::from(samples[i]) + 32_768;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((s >> 16u32) == (s >> 16i64)) by(bit_vector);
                    assert(-100_000i64 <= (s >> 16i64) <= 100_000i64) by(bit_vector)
                        requires -3_000_000_000i64 <= s <= 3_000_000_000i64;
                }
                let shifted = (s >> 16) + level_shift;
                samples[i] = if shifted <= 0 {
                    0_i32
                } else if shifted > max_i64 {
                    max_i64 as i32
                } else {
                    shifted as i32
                };
                i += 1;
            }
        }
    } else {
        let half = 1_i64 << shift;
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = info.precision;
            assert(1i64 <= half && half <= 1_073_741_824i64) by(bit_vector)
                requires 1u8 <= p <= 31u8, shift == (p - 1) as u32, half == (1i64 << shift);
            assert(half == (1i64 << ((p - 1) as u8))) by(bit_vector)
                requires 1u8 <= p <= 31u8, shift == (p - 1) as u32, half == (1i64 << shift);
        }
        let min_v = -half;
        let max_v = half - 1;
        let min_i32 = min_v as i32;
        let max_i32 = max_v as i32;
        if fraction_bits == 0 {
            let mut i = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= len,
                    len == samples.len(),
                    len == old(samples).len(),
                    info.signed && compact_precision_ok(info) && fraction_bits == 0u8,
                    min_v == crate::specs::part1_output_minimum(info.precision, true),
                    max_v == crate::specs::part1_output_maximum(info.precision, true),
                    min_v <= max_v,
                    min_i32 as i64 == min_v && max_i32 as i64 == max_v,
                    forall|k: int| 0 <= k < i ==>
                        compact_sample_matches_i64(old(samples)@[k] as i64, 0u8, info, #[trigger] samples@[k]),
                    forall|k: int| i <= k < len ==> samples@[k] == old(samples)@[k],
                decreases len - i,
            ))]
            while i < len {
                let v = samples[i];
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost orig_v = old(samples)@[i as int]; }
                samples[i] = clamp_i32(v, min_i32, max_i32);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(v == orig_v);
                    assert(compact_sample_matches_i64(orig_v as i64, 0u8, info, samples@[i as int]));
                }
                i += 1;
            }
        } else if info.precision <= 15 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = info.precision;
                assert((1i64 << 15u32) == 32_768i64) by(bit_vector);
                assert(1i64 <= half && half <= 16_384i64) by(bit_vector)
                    requires 1u8 <= p <= 15u8, shift == (p - 1) as u32, half == (1i64 << shift);
            }
            let mut i = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= len,
                    len == samples.len(),
                    len == old(samples).len(),
                    info.signed && compact_precision_ok(info) && fraction_bits == 16u8,
                    (1i64 << 15u32) == 32_768i64,
                    min_v == crate::specs::part1_output_minimum(info.precision, true),
                    max_v == crate::specs::part1_output_maximum(info.precision, true),
                    min_v <= max_v,
                    -16_384i64 <= min_v && max_v <= 16_383i64,
                    min_i32 as i64 == min_v && max_i32 as i64 == max_v,
                    forall|k: int| 0 <= k < i ==>
                        compact_sample_matches_i64(old(samples)@[k] as i64, 16u8, info, #[trigger] samples@[k]),
                    forall|k: int| i <= k < len ==> samples@[k] == old(samples)@[k],
                decreases len - i,
            ))]
            while i < len {
                let v = samples[i];
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost orig_v = old(samples)@[i as int]; }
                let s = sat_add_32768_i32(v);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(v == orig_v);
                    lemma_sat_add_32768_shr16(v, s);
                }
                samples[i] = clamp_i32(s >> 16, min_i32, max_i32);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(compact_sample_matches_i64(orig_v as i64, 16u8, info, samples@[i as int]));
                }
                i += 1;
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((1i64 << 15u32) == 32_768i64) by(bit_vector);
            }
            let mut i = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= len,
                    len == samples.len(),
                    len == old(samples).len(),
                    info.signed && compact_precision_ok(info) && fraction_bits == 16u8,
                    (1i64 << 15u32) == 32_768i64,
                    min_v == crate::specs::part1_output_minimum(info.precision, true),
                    max_v == crate::specs::part1_output_maximum(info.precision, true),
                    min_v <= max_v,
                    -1_073_741_824i64 <= min_v && max_v <= 1_073_741_823i64,
                    forall|k: int| 0 <= k < i ==>
                        compact_sample_matches_i64(old(samples)@[k] as i64, 16u8, info, #[trigger] samples@[k]),
                    forall|k: int| i <= k < len ==> samples@[k] == old(samples)@[k],
                decreases len - i,
            ))]
            while i < len {
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost orig_v = old(samples)@[i as int]; }
                let s = i64::from(samples[i]) + 32_768;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(samples@[i as int] == orig_v);
                    assert((s >> 16u32) == (s >> 16i64)) by(bit_vector);
                    assert(-100_000i64 <= (s >> 16i64) <= 100_000i64) by(bit_vector)
                        requires -3_000_000_000i64 <= s <= 3_000_000_000i64;
                }
                let rounded = s >> 16;
                let out_v = if rounded < min_v {
                    min_v as i32
                } else if rounded > max_v {
                    max_v as i32
                } else {
                    rounded as i32
                };
                samples[i] = out_v;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(compact_sample_matches_i64(orig_v as i64, 16u8, info, samples@[i as int]));
                }
                i += 1;
            }
        }
    }
}

const ICT_CR_TO_R_Q16: i32 = 91_881;
const ICT_CB_TO_G_Q16: i32 = 22_553;
const ICT_CR_TO_G_Q16: i32 = 46_797;
const ICT_CB_TO_B_Q16: i32 = 116_130;
const U8_Q16_BIAS: i64 = 8_421_376;
const U8_Q16_BIAS_I32: i32 = 8_421_376;
const CT_I32_CHUNK_LEN: usize = 256;
const CT_I32_RANGE_BIAS: i32 = 268_435_456;
const CT_I32_RANGE_LIMIT: u32 = 536_870_912;

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn lemma_u32_bitor_lt_limit(a: u32, b: u32)
    ensures
        (a | b) < 536_870_912u32 ==> a < 536_870_912u32 && b < 536_870_912u32,
{
    assert((a | b) < 536_870_912u32 ==> a < 536_870_912u32 && b < 536_870_912u32) by(bit_vector);
}

#[verifier::spinoff_prover]
proof fn lemma_i32_bias_in_ct_range(x: i32, biased: u32)
    requires
        biased == ((#[verifier::truncate] (x as u32)).wrapping_add(268_435_456u32)),
        biased < 536_870_912u32,
    ensures
        -268_435_456i32 <= x && x <= 268_435_455i32,
{
    let xu: u32 = #[verifier::truncate] (x as u32);
    assert(x >= 0i32 ==> xu as int == x as int) by(bit_vector)
        requires xu == x as u32;
    assert(x < 0i32 ==> xu as int == x as int + 4_294_967_296int) by(bit_vector)
        requires xu == x as u32;
}

#[verifier::spinoff_prover]
proof fn lemma_i32_shr2_eq_i64(sum: i32)
    requires
        -536_870_912i32 <= sum && sum <= 536_870_910i32,
    ensures
        ((sum >> 2u32) as i64) == ((sum as i64) >> 2i64),
        -134_217_728i32 <= (sum >> 2u32) && (sum >> 2u32) <= 134_217_727i32,
{
    assert(((sum >> 2u32) as i64) == ((sum as i64) >> 2i64)) by(bit_vector);
    assert(-134_217_728i32 <= (sum >> 2u32) && (sum >> 2u32) <= 134_217_727i32) by(bit_vector)
        requires -536_870_912i32 <= sum && sum <= 536_870_910i32;
}

#[verifier::spinoff_prover]
proof fn lemma_ict_mul_q16_in_i32(c: i32, coeff: i64)
    requires
        -268_435_456i32 <= c && c <= 268_435_455i32,
        0i64 <= coeff && coeff <= 116_130i64,
    ensures
        (((c as i64 * coeff + 32_768i64) as i64) >> 16u32)
            == (((c as i64 * coeff + 32_768i64) as i64) >> 16i64),
        -500_000_000i64 <= (((c as i64 * coeff + 32_768i64) as i64) >> 16i64)
            && (((c as i64 * coeff + 32_768i64) as i64) >> 16i64) <= 500_000_000i64,
{
    let p: i64 = (c as i64 * coeff + 32_768i64) as i64;
    assert(-32_000_000_000_000i64 <= p && p <= 32_000_000_000_000i64) by(nonlinear_arith)
        requires
            -268_435_456i32 <= c <= 268_435_455i32,
            0i64 <= coeff <= 116_130i64,
            p == (c as i64 * coeff + 32_768i64) as i64;
    assert((p >> 16u32) == (p >> 16i64)) by(bit_vector);
    assert(-500_000_000i64 <= (p >> 16i64) && (p >> 16i64) <= 500_000_000i64) by(bit_vector)
        requires -32_000_000_000_000i64 <= p && p <= 32_000_000_000_000i64;
}

#[verifier::spinoff_prover]
proof fn lemma_i32_shr16_eq_i64(v: i32)
    ensures
        ((v >> 16u32) as i64) == ((v as i64) >> 16u32),
{
    assert(((v >> 16u32) as i64) == ((v as i64) >> 16u32)) by(bit_vector);
}

} // verus!

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        off <= chunk_end,
        chunk_end <= r.len() && chunk_end <= g.len() && chunk_end <= b.len(),
    ensures
        result ==> forall|k: int| off <= k < chunk_end ==>
            -268_435_456i32 <= #[trigger] r@[k] <= 268_435_455i32
                && -268_435_456i32 <= g@[k] <= 268_435_455i32
                && -268_435_456i32 <= b@[k] <= 268_435_455i32,
))]
fn ct_chunk_in_i32_range(r: &[i32], g: &[i32], b: &[i32], off: usize, chunk_end: usize) -> bool {
    let mut oob = 0_u32;
    let mut j = off;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            off <= j <= chunk_end,
            chunk_end <= r.len() && chunk_end <= g.len() && chunk_end <= b.len(),
            oob < 536_870_912u32 ==> forall|k: int| off <= k < j ==>
                -268_435_456i32 <= #[trigger] r@[k] <= 268_435_455i32
                    && -268_435_456i32 <= g@[k] <= 268_435_455i32
                    && -268_435_456i32 <= b@[k] <= 268_435_455i32,
        decreases chunk_end - j,
    ))]
    while j < chunk_end {
        let ur = (r[j] as u32).wrapping_add(CT_I32_RANGE_BIAS as u32);
        let ug = (g[j] as u32).wrapping_add(CT_I32_RANGE_BIAS as u32);
        let ub = (b[j] as u32).wrapping_add(CT_I32_RANGE_BIAS as u32);
        let next_oob = oob | ur | ug | ub;
        #[cfg(verus_keep_ghost)]
        proof! {
            if next_oob < 536_870_912u32 {
                lemma_u32_bitor_lt_limit(oob | ur | ug, ub);
                lemma_u32_bitor_lt_limit(oob | ur, ug);
                lemma_u32_bitor_lt_limit(oob, ur);
                lemma_i32_bias_in_ct_range(r@[j as int], ur);
                lemma_i32_bias_in_ct_range(g@[j as int], ug);
                lemma_i32_bias_in_ct_range(b@[j as int], ub);
            }
        }
        oob = next_oob;
        j += 1;
    }
    oob < CT_I32_RANGE_LIMIT
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn compact_u8_sample_matches_i64(
    sample: i64,
    fraction_bits: u8,
    out: i32,
) -> bool {
    (fraction_bits == 0u8 || fraction_bits == 16u8)
        && out >= 0i32
        && crate::specs::part1_decoded_unsigned_value(
            sample,
            fraction_bits,
            128i64,
            255u64,
        ) == Ok::<u64, DecodeError>(out as u64)
}

#[verifier::spinoff_prover]
proof fn lemma_u8_sample_matches_info(
    sample: i64,
    fraction_bits: u8,
    info: ComponentInfo,
    out: i32,
)
    requires
        !info.signed,
        info.precision == 8u8,
        compact_u8_sample_matches_i64(sample, fraction_bits, out),
    ensures
        compact_sample_matches_i64(sample, fraction_bits, info, out),
{
    assert((1i64 << 7u8) == 128i64) by(bit_vector);
    assert(((1u64 << 8u8) - 1u64) == 255u64) by(bit_vector);
}

#[verifier::spinoff_prover]
proof fn lemma_u8_q16_bias_shift(raw: i64, biased: i64)
    requires
        -50_000_000_000i64 <= raw <= 50_000_000_000i64,
        biased == (raw + 8_421_376i64) as i64,
    ensures
        (biased >> 16u32) == (((raw + 32_768i64) as i64) >> 16i64) + 128i64,
        -1_000_000i64 <= (((raw + 32_768i64) as i64) >> 16i64) <= 1_000_000i64,
{
    assert((biased >> 16u32) == (((raw + 32_768i64) as i64) >> 16i64) + 128i64) by(bit_vector)
        requires -50_000_000_000i64 <= raw <= 50_000_000_000i64,
            biased == (raw + 8_421_376i64) as i64;
    assert(-1_000_000i64 <= (((raw + 32_768i64) as i64) >> 16i64) <= 1_000_000i64) by(bit_vector)
        requires -50_000_000_000i64 <= raw <= 50_000_000_000i64;
}

} // verus!

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        0i32 <= result <= 255i32,
        v <= 0i64 ==> result == 0i32,
        v >= 255i64 ==> result == 255i32,
        0i64 <= v <= 255i64 ==> result as i64 == v,
))]
fn clamp_u8_i64(v: i64) -> i32 {
    if v <= 0 {
        0_i32
    } else if v >= 255 {
        255_i32
    } else {
        v as i32
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(r).len() == old(g).len() && old(r).len() == old(b).len(),
    ensures
        final(r).len() == old(r).len(),
        final(g).len() == old(g).len(),
        final(b).len() == old(b).len(),
        !irreversible ==> forall|k: int| 0 <= k < old(r).len() ==> {
            let y = #[trigger] old(r)@[k] as i64;
            let cb = old(g)@[k] as i64;
            let cr = old(b)@[k] as i64;
            let grn = (y - (((cb + cr) as i64) >> 2i64)) as i64;
            let red = (grn + cr) as i64;
            let blu = (grn + cb) as i64;
            compact_u8_sample_matches_i64(red, 0u8, final(r)@[k])
                && compact_u8_sample_matches_i64(grn, 0u8, final(g)@[k])
                && compact_u8_sample_matches_i64(blu, 0u8, final(b)@[k])
        },
        irreversible ==> forall|k: int| 0 <= k < old(r).len() ==> {
            let y = #[trigger] old(r)@[k] as i64;
            let cb = old(g)@[k] as i64;
            let cr = old(b)@[k] as i64;
            let r_mul = ((cr * 91_881i64 + 32_768i64) as i64) >> 16i64;
            let g1_mul = ((cb * 22_553i64 + 32_768i64) as i64) >> 16i64;
            let g2_mul = ((cr * 46_797i64 + 32_768i64) as i64) >> 16i64;
            let b_mul = ((cb * 116_130i64 + 32_768i64) as i64) >> 16i64;
            let red = (y + r_mul) as i64;
            let grn = (y - g1_mul - g2_mul) as i64;
            let blu = (y + b_mul) as i64;
            compact_u8_sample_matches_i64(red, 16u8, final(r)@[k])
                && compact_u8_sample_matches_i64(grn, 16u8, final(g)@[k])
                && compact_u8_sample_matches_i64(blu, 16u8, final(b)@[k])
        },
))]
fn apply_i32_standard_ct_and_finalize_u8(
    r: &mut [i32],
    g: &mut [i32],
    b: &mut [i32],
    irreversible: bool,
) {
    let len = r.len();
    if g.len() != len || b.len() != len {
        return;
    }
    if !irreversible {
        let mut off = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                off <= len,
                !irreversible,
                len == r.len() && len == g.len() && len == b.len(),
                len == old(r).len() && len == old(g).len() && len == old(b).len(),
                forall|k: int| 0 <= k < off ==> {
                    let y = #[trigger] old(r)@[k] as i64;
                    let cb = old(g)@[k] as i64;
                    let cr = old(b)@[k] as i64;
                    let grn = (y - (((cb + cr) as i64) >> 2i64)) as i64;
                    let red = (grn + cr) as i64;
                    let blu = (grn + cb) as i64;
                    compact_u8_sample_matches_i64(red, 0u8, r@[k])
                        && compact_u8_sample_matches_i64(grn, 0u8, g@[k])
                        && compact_u8_sample_matches_i64(blu, 0u8, b@[k])
                },
                forall|k: int| off <= k < len ==>
                    r@[k] == old(r)@[k] && g@[k] == old(g)@[k] && b@[k] == old(b)@[k],
            decreases len - off,
        ))]
        while off < len {
            let remaining = len - off;
            let chunk_end = if remaining > CT_I32_CHUNK_LEN {
                off + CT_I32_CHUNK_LEN
            } else {
                len
            };
            if ct_chunk_in_i32_range(r, g, b, off, chunk_end) {
                let mut j = off;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        off <= j <= chunk_end,
                        chunk_end <= len,
                        !irreversible,
                        len == r.len() && len == g.len() && len == b.len(),
                        len == old(r).len() && len == old(g).len() && len == old(b).len(),
                        forall|k: int| 0 <= k < j ==> {
                            let y = #[trigger] old(r)@[k] as i64;
                            let cb = old(g)@[k] as i64;
                            let cr = old(b)@[k] as i64;
                            let grn = (y - (((cb + cr) as i64) >> 2i64)) as i64;
                            let red = (grn + cr) as i64;
                            let blu = (grn + cb) as i64;
                            compact_u8_sample_matches_i64(red, 0u8, r@[k])
                                && compact_u8_sample_matches_i64(grn, 0u8, g@[k])
                                && compact_u8_sample_matches_i64(blu, 0u8, b@[k])
                        },
                        forall|k: int| j <= k < len ==>
                            r@[k] == old(r)@[k] && g@[k] == old(g)@[k] && b@[k] == old(b)@[k],
                        forall|k: int| j <= k < chunk_end ==>
                            -268_435_456i32 <= #[trigger] r@[k] <= 268_435_455i32
                                && -268_435_456i32 <= g@[k] <= 268_435_455i32
                                && -268_435_456i32 <= b@[k] <= 268_435_455i32,
                    decreases chunk_end - j,
                ))]
                while j < chunk_end {
                    let y = r[j];
                    let cb = g[j];
                    let cr = b[j];
                    let sum = cb + cr;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_i32_shr2_eq_i64(sum);
                    }
                    let green_biased = y - (sum >> 2) + 128;
                    let red_biased = green_biased + cr;
                    let blue_biased = green_biased + cb;
                    r[j] = clamp_i32(red_biased, 0, 255);
                    g[j] = clamp_i32(green_biased, 0, 255);
                    b[j] = clamp_i32(blue_biased, 0, 255);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let _ = old(r)@[j as int];
                    }
                    j += 1;
                }
            } else {
                let mut j = off;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        off <= j <= chunk_end,
                        chunk_end <= len,
                        !irreversible,
                        len == r.len() && len == g.len() && len == b.len(),
                        len == old(r).len() && len == old(g).len() && len == old(b).len(),
                        forall|k: int| 0 <= k < j ==> {
                            let y = #[trigger] old(r)@[k] as i64;
                            let cb = old(g)@[k] as i64;
                            let cr = old(b)@[k] as i64;
                            let grn = (y - (((cb + cr) as i64) >> 2i64)) as i64;
                            let red = (grn + cr) as i64;
                            let blu = (grn + cb) as i64;
                            compact_u8_sample_matches_i64(red, 0u8, r@[k])
                                && compact_u8_sample_matches_i64(grn, 0u8, g@[k])
                                && compact_u8_sample_matches_i64(blu, 0u8, b@[k])
                        },
                        forall|k: int| j <= k < len ==>
                            r@[k] == old(r)@[k] && g@[k] == old(g)@[k] && b@[k] == old(b)@[k],
                    decreases chunk_end - j,
                ))]
                while j < chunk_end {
                    let y = i64::from(r[j]);
                    let cb = i64::from(g[j]);
                    let cr = i64::from(b[j]);
                    let sum = cb + cr;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert((sum >> 2u32) == (sum >> 2i64)) by(bit_vector);
                        assert(-1_073_741_824i64 <= (sum >> 2i64) <= 1_073_741_824i64) by(bit_vector)
                            requires -4_294_967_296i64 <= sum <= 4_294_967_294i64;
                    }
                    let green_biased = y - (sum >> 2) + 128;
                    let red_biased = green_biased + cr;
                    let blue_biased = green_biased + cb;
                    r[j] = clamp_u8_i64(red_biased);
                    g[j] = clamp_u8_i64(green_biased);
                    b[j] = clamp_u8_i64(blue_biased);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let _ = old(r)@[j as int];
                    }
                    j += 1;
                }
            }
            off = chunk_end;
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((1i64 << 15u32) == 32_768i64) by(bit_vector);
        }
        let mut off = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                off <= len,
                irreversible,
                (1i64 << 15u32) == 32_768i64,
                len == r.len() && len == g.len() && len == b.len(),
                len == old(r).len() && len == old(g).len() && len == old(b).len(),
                forall|k: int| 0 <= k < off ==> {
                    let y = #[trigger] old(r)@[k] as i64;
                    let cb = old(g)@[k] as i64;
                    let cr = old(b)@[k] as i64;
                    let r_mul = ((cr * 91_881i64 + 32_768i64) as i64) >> 16i64;
                    let g1_mul = ((cb * 22_553i64 + 32_768i64) as i64) >> 16i64;
                    let g2_mul = ((cr * 46_797i64 + 32_768i64) as i64) >> 16i64;
                    let b_mul = ((cb * 116_130i64 + 32_768i64) as i64) >> 16i64;
                    let red = (y + r_mul) as i64;
                    let grn = (y - g1_mul - g2_mul) as i64;
                    let blu = (y + b_mul) as i64;
                    compact_u8_sample_matches_i64(red, 16u8, r@[k])
                        && compact_u8_sample_matches_i64(grn, 16u8, g@[k])
                        && compact_u8_sample_matches_i64(blu, 16u8, b@[k])
                },
                forall|k: int| off <= k < len ==>
                    r@[k] == old(r)@[k] && g@[k] == old(g)@[k] && b@[k] == old(b)@[k],
            decreases len - off,
        ))]
        while off < len {
            let remaining = len - off;
            let chunk_end = if remaining > CT_I32_CHUNK_LEN {
                off + CT_I32_CHUNK_LEN
            } else {
                len
            };
            if ct_chunk_in_i32_range(r, g, b, off, chunk_end) {
                let mut j = off;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        off <= j <= chunk_end,
                        chunk_end <= len,
                        irreversible,
                        (1i64 << 15u32) == 32_768i64,
                        len == r.len() && len == g.len() && len == b.len(),
                        len == old(r).len() && len == old(g).len() && len == old(b).len(),
                        forall|k: int| 0 <= k < j ==> {
                            let y = #[trigger] old(r)@[k] as i64;
                            let cb = old(g)@[k] as i64;
                            let cr = old(b)@[k] as i64;
                            let r_mul = ((cr * 91_881i64 + 32_768i64) as i64) >> 16i64;
                            let g1_mul = ((cb * 22_553i64 + 32_768i64) as i64) >> 16i64;
                            let g2_mul = ((cr * 46_797i64 + 32_768i64) as i64) >> 16i64;
                            let b_mul = ((cb * 116_130i64 + 32_768i64) as i64) >> 16i64;
                            let red = (y + r_mul) as i64;
                            let grn = (y - g1_mul - g2_mul) as i64;
                            let blu = (y + b_mul) as i64;
                            compact_u8_sample_matches_i64(red, 16u8, r@[k])
                                && compact_u8_sample_matches_i64(grn, 16u8, g@[k])
                                && compact_u8_sample_matches_i64(blu, 16u8, b@[k])
                        },
                        forall|k: int| j <= k < len ==>
                            r@[k] == old(r)@[k] && g@[k] == old(g)@[k] && b@[k] == old(b)@[k],
                        forall|k: int| j <= k < chunk_end ==>
                            -268_435_456i32 <= #[trigger] r@[k] <= 268_435_455i32
                                && -268_435_456i32 <= g@[k] <= 268_435_455i32
                                && -268_435_456i32 <= b@[k] <= 268_435_455i32,
                    decreases chunk_end - j,
                ))]
                while j < chunk_end {
                    let y = r[j];
                    let cb = g[j];
                    let cr = b[j];
                    let p_r = i64::from(cr) * i64::from(ICT_CR_TO_R_Q16) + 32_768;
                    let p_g1 = i64::from(cb) * i64::from(ICT_CB_TO_G_Q16) + 32_768;
                    let p_g2 = i64::from(cr) * i64::from(ICT_CR_TO_G_Q16) + 32_768;
                    let p_b = i64::from(cb) * i64::from(ICT_CB_TO_B_Q16) + 32_768;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_ict_mul_q16_in_i32(cr, 91_881i64);
                        lemma_ict_mul_q16_in_i32(cb, 22_553i64);
                        lemma_ict_mul_q16_in_i32(cr, 46_797i64);
                        lemma_ict_mul_q16_in_i32(cb, 116_130i64);
                    }
                    let r_mul = (p_r >> 16) as i32;
                    let g1_mul = (p_g1 >> 16) as i32;
                    let g2_mul = (p_g2 >> 16) as i32;
                    let b_mul = (p_b >> 16) as i32;
                    let y_b = y + U8_Q16_BIAS_I32;
                    let red_sum = y_b + r_mul;
                    let grn_sum = y_b - g1_mul - g2_mul;
                    let blu_sum = y_b + b_mul;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_i32_shr16_eq_i64(red_sum);
                        lemma_i32_shr16_eq_i64(grn_sum);
                        lemma_i32_shr16_eq_i64(blu_sum);
                        lemma_u8_q16_bias_shift((y as i64 + (p_r >> 16i64)) as i64, red_sum as i64);
                        lemma_u8_q16_bias_shift(
                            (y as i64 - (p_g1 >> 16i64) - (p_g2 >> 16i64)) as i64,
                            grn_sum as i64,
                        );
                        lemma_u8_q16_bias_shift((y as i64 + (p_b >> 16i64)) as i64, blu_sum as i64);
                    }
                    r[j] = clamp_i32(red_sum >> 16, 0, 255);
                    g[j] = clamp_i32(grn_sum >> 16, 0, 255);
                    b[j] = clamp_i32(blu_sum >> 16, 0, 255);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let _ = old(r)@[j as int];
                    }
                    j += 1;
                }
            } else {
                let mut j = off;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        off <= j <= chunk_end,
                        chunk_end <= len,
                        irreversible,
                        (1i64 << 15u32) == 32_768i64,
                        len == r.len() && len == g.len() && len == b.len(),
                        len == old(r).len() && len == old(g).len() && len == old(b).len(),
                        forall|k: int| 0 <= k < j ==> {
                            let y = #[trigger] old(r)@[k] as i64;
                            let cb = old(g)@[k] as i64;
                            let cr = old(b)@[k] as i64;
                            let r_mul = ((cr * 91_881i64 + 32_768i64) as i64) >> 16i64;
                            let g1_mul = ((cb * 22_553i64 + 32_768i64) as i64) >> 16i64;
                            let g2_mul = ((cr * 46_797i64 + 32_768i64) as i64) >> 16i64;
                            let b_mul = ((cb * 116_130i64 + 32_768i64) as i64) >> 16i64;
                            let red = (y + r_mul) as i64;
                            let grn = (y - g1_mul - g2_mul) as i64;
                            let blu = (y + b_mul) as i64;
                            compact_u8_sample_matches_i64(red, 16u8, r@[k])
                                && compact_u8_sample_matches_i64(grn, 16u8, g@[k])
                                && compact_u8_sample_matches_i64(blu, 16u8, b@[k])
                        },
                        forall|k: int| j <= k < len ==>
                            r@[k] == old(r)@[k] && g@[k] == old(g)@[k] && b@[k] == old(b)@[k],
                    decreases chunk_end - j,
                ))]
                while j < chunk_end {
                    let y = r[j];
                    let cb = g[j];
                    let cr = b[j];
                    let p_r = i64::from(cr) * i64::from(ICT_CR_TO_R_Q16) + 32_768;
                    let p_g1 = i64::from(cb) * i64::from(ICT_CB_TO_G_Q16) + 32_768;
                    let p_g2 = i64::from(cr) * i64::from(ICT_CR_TO_G_Q16) + 32_768;
                    let p_b = i64::from(cb) * i64::from(ICT_CB_TO_B_Q16) + 32_768;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert((p_r >> 16u32) == (p_r >> 16i64)) by(bit_vector);
                        assert((p_g1 >> 16u32) == (p_g1 >> 16i64)) by(bit_vector);
                        assert((p_g2 >> 16u32) == (p_g2 >> 16i64)) by(bit_vector);
                        assert((p_b >> 16u32) == (p_b >> 16i64)) by(bit_vector);
                        assert(-10_000_000_000i64 <= (p_r >> 16i64) <= 10_000_000_000i64) by(bit_vector)
                            requires -250_000_000_000_000i64 <= p_r <= 250_000_000_000_000i64;
                        assert(-10_000_000_000i64 <= (p_g1 >> 16i64) <= 10_000_000_000i64) by(bit_vector)
                            requires -250_000_000_000_000i64 <= p_g1 <= 250_000_000_000_000i64;
                        assert(-10_000_000_000i64 <= (p_g2 >> 16i64) <= 10_000_000_000i64) by(bit_vector)
                            requires -250_000_000_000_000i64 <= p_g2 <= 250_000_000_000_000i64;
                        assert(-10_000_000_000i64 <= (p_b >> 16i64) <= 10_000_000_000i64) by(bit_vector)
                            requires -300_000_000_000_000i64 <= p_b <= 300_000_000_000_000i64;
                    }
                    let y_biased = i64::from(y) + U8_Q16_BIAS;
                    let red_sum = y_biased + (p_r >> 16);
                    let grn_sum = y_biased - (p_g1 >> 16) - (p_g2 >> 16);
                    let blu_sum = y_biased + (p_b >> 16);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_u8_q16_bias_shift((y as i64 + (p_r >> 16i64)) as i64, red_sum);
                        lemma_u8_q16_bias_shift(
                            (y as i64 - (p_g1 >> 16i64) - (p_g2 >> 16i64)) as i64,
                            grn_sum,
                        );
                        lemma_u8_q16_bias_shift((y as i64 + (p_b >> 16i64)) as i64, blu_sum);
                    }
                    r[j] = clamp_u8_i64(red_sum >> 16);
                    g[j] = clamp_u8_i64(grn_sum >> 16);
                    b[j] = clamp_u8_i64(blu_sum >> 16);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let _ = old(r)@[j as int];
                    }
                    j += 1;
                }
            }
            off = chunk_end;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(r).len() == old(g).len() && old(r).len() == old(b).len(),
        compact_precision_ok(infos[0]),
        compact_precision_ok(infos[1]),
        compact_precision_ok(infos[2]),
    ensures
        final(r).len() == old(r).len(),
        final(g).len() == old(g).len(),
        final(b).len() == old(b).len(),
        forall|k: int| 0 <= k < old(r).len() ==> {
            let y = #[trigger] old(r)@[k] as i64;
            let cb = old(g)@[k] as i64;
            let cr = old(b)@[k] as i64;
            let grn = (y - (((cb + cr) as i64) >> 2i64)) as i64;
            let red = (grn + cr) as i64;
            let blu = (grn + cb) as i64;
            compact_sample_matches_i64(red, 0u8, infos[0], final(r)@[k])
                && compact_sample_matches_i64(grn, 0u8, infos[1], final(g)@[k])
                && compact_sample_matches_i64(blu, 0u8, infos[2], final(b)@[k])
        },
))]
fn finalize_rct_in_place_i32(
    r: &mut [i32],
    g: &mut [i32],
    b: &mut [i32],
    infos: [ComponentInfo; 3],
) {
    let len = r.len();
    if g.len() != len || b.len() != len {
        return;
    }
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= len,
            len == r.len() && len == g.len() && len == b.len(),
            len == old(r).len() && len == old(g).len() && len == old(b).len(),
            compact_precision_ok(infos[0]) && compact_precision_ok(infos[1]) && compact_precision_ok(infos[2]),
            forall|k: int| 0 <= k < i ==> {
                let y = #[trigger] old(r)@[k] as i64;
                let cb = old(g)@[k] as i64;
                let cr = old(b)@[k] as i64;
                let grn = (y - (((cb + cr) as i64) >> 2i64)) as i64;
                let red = (grn + cr) as i64;
                let blu = (grn + cb) as i64;
                compact_sample_matches_i64(red, 0u8, infos[0], r@[k])
                    && compact_sample_matches_i64(grn, 0u8, infos[1], g@[k])
                    && compact_sample_matches_i64(blu, 0u8, infos[2], b@[k])
            },
            forall|k: int| i <= k < len ==>
                r@[k] == old(r)@[k] && g@[k] == old(g)@[k] && b@[k] == old(b)@[k],
        decreases len - i,
    ))]
    while i < len {
        let y = i64::from(r[i]);
        let cb = i64::from(g[i]);
        let cr = i64::from(b[i]);
        let sum = cb + cr;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((sum >> 2u32) == (sum >> 2i64)) by(bit_vector);
            assert(-1_073_741_824i64 <= (sum >> 2i64) <= 1_073_741_824i64) by(bit_vector)
                requires -4_294_967_296i64 <= sum <= 4_294_967_294i64;
        }
        let green = y - (sum >> 2);
        let red = green + cr;
        let blue = green + cb;
        let out_r = finalize_sample_from_i64(red, 0, infos[0]);
        let out_g = finalize_sample_from_i64(green, 0, infos[1]);
        let out_b = finalize_sample_from_i64(blue, 0, infos[2]);
        r[i] = out_r;
        g[i] = out_g;
        b[i] = out_b;
        #[cfg(verus_keep_ghost)]
        proof! {
            let _ = old(r)@[i as int];
        }
        i += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(r).len() == old(g).len() && old(r).len() == old(b).len(),
        compact_precision_ok(infos[0]),
        compact_precision_ok(infos[1]),
        compact_precision_ok(infos[2]),
    ensures
        final(r).len() == old(r).len(),
        final(g).len() == old(g).len(),
        final(b).len() == old(b).len(),
        forall|k: int| 0 <= k < old(r).len() ==> {
            let y = #[trigger] old(r)@[k] as i64;
            let cb = old(g)@[k] as i64;
            let cr = old(b)@[k] as i64;
            let r_mul = ((cr * 91_881i64 + 32_768i64) as i64) >> 16i64;
            let g1_mul = ((cb * 22_553i64 + 32_768i64) as i64) >> 16i64;
            let g2_mul = ((cr * 46_797i64 + 32_768i64) as i64) >> 16i64;
            let b_mul = ((cb * 116_130i64 + 32_768i64) as i64) >> 16i64;
            let red = (y + r_mul) as i64;
            let grn = (y - g1_mul - g2_mul) as i64;
            let blu = (y + b_mul) as i64;
            compact_sample_matches_i64(red, 16u8, infos[0], final(r)@[k])
                && compact_sample_matches_i64(grn, 16u8, infos[1], final(g)@[k])
                && compact_sample_matches_i64(blu, 16u8, infos[2], final(b)@[k])
        },
))]
fn finalize_ict_in_place_i32(
    r: &mut [i32],
    g: &mut [i32],
    b: &mut [i32],
    infos: [ComponentInfo; 3],
) {
    let len = r.len();
    if g.len() != len || b.len() != len {
        return;
    }
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= len,
            len == r.len() && len == g.len() && len == b.len(),
            len == old(r).len() && len == old(g).len() && len == old(b).len(),
            compact_precision_ok(infos[0]) && compact_precision_ok(infos[1]) && compact_precision_ok(infos[2]),
            forall|k: int| 0 <= k < i ==> {
                let y = #[trigger] old(r)@[k] as i64;
                let cb = old(g)@[k] as i64;
                let cr = old(b)@[k] as i64;
                let r_mul = ((cr * 91_881i64 + 32_768i64) as i64) >> 16i64;
                let g1_mul = ((cb * 22_553i64 + 32_768i64) as i64) >> 16i64;
                let g2_mul = ((cr * 46_797i64 + 32_768i64) as i64) >> 16i64;
                let b_mul = ((cb * 116_130i64 + 32_768i64) as i64) >> 16i64;
                let red = (y + r_mul) as i64;
                let grn = (y - g1_mul - g2_mul) as i64;
                let blu = (y + b_mul) as i64;
                compact_sample_matches_i64(red, 16u8, infos[0], r@[k])
                    && compact_sample_matches_i64(grn, 16u8, infos[1], g@[k])
                    && compact_sample_matches_i64(blu, 16u8, infos[2], b@[k])
            },
            forall|k: int| i <= k < len ==>
                r@[k] == old(r)@[k] && g@[k] == old(g)@[k] && b@[k] == old(b)@[k],
        decreases len - i,
    ))]
    while i < len {
        let y = i64::from(r[i]);
        let cb = g[i];
        let cr = b[i];
        let p_r = i64::from(cr) * i64::from(ICT_CR_TO_R_Q16) + 32_768;
        let p_g1 = i64::from(cb) * i64::from(ICT_CB_TO_G_Q16) + 32_768;
        let p_g2 = i64::from(cr) * i64::from(ICT_CR_TO_G_Q16) + 32_768;
        let p_b = i64::from(cb) * i64::from(ICT_CB_TO_B_Q16) + 32_768;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((p_r >> 16u32) == (p_r >> 16i64)) by(bit_vector);
            assert((p_g1 >> 16u32) == (p_g1 >> 16i64)) by(bit_vector);
            assert((p_g2 >> 16u32) == (p_g2 >> 16i64)) by(bit_vector);
            assert((p_b >> 16u32) == (p_b >> 16i64)) by(bit_vector);
            assert(-10_000_000_000i64 <= (p_r >> 16i64) <= 10_000_000_000i64) by(bit_vector)
                requires -250_000_000_000_000i64 <= p_r <= 250_000_000_000_000i64;
            assert(-10_000_000_000i64 <= (p_g1 >> 16i64) <= 10_000_000_000i64) by(bit_vector)
                requires -250_000_000_000_000i64 <= p_g1 <= 250_000_000_000_000i64;
            assert(-10_000_000_000i64 <= (p_g2 >> 16i64) <= 10_000_000_000i64) by(bit_vector)
                requires -250_000_000_000_000i64 <= p_g2 <= 250_000_000_000_000i64;
            assert(-10_000_000_000i64 <= (p_b >> 16i64) <= 10_000_000_000i64) by(bit_vector)
                requires -300_000_000_000_000i64 <= p_b <= 300_000_000_000_000i64;
        }
        let red = y + (p_r >> 16);
        let green = y - (p_g1 >> 16) - (p_g2 >> 16);
        let blue = y + (p_b >> 16);
        let out_r = finalize_sample_from_i64(red, 16, infos[0]);
        let out_g = finalize_sample_from_i64(green, 16, infos[1]);
        let out_b = finalize_sample_from_i64(blue, 16, infos[2]);
        r[i] = out_r;
        g[i] = out_g;
        b[i] = out_b;
        #[cfg(verus_keep_ghost)]
        proof! {
            let _ = old(r)@[i as int];
        }
        i += 1;
    }
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn finalized_tile_plane_ok(
    size: &ImageSize,
    post_tiles: Seq<crate::specs::Part1AssemblyTile>,
    c: int,
    fp: MallatPlaneI32,
) -> bool {
    let pt = post_tiles[c];
    let info = crate::specs::part1_image_size_component(
        codestream::image_size_component_count(size),
        codestream::image_size_component_infos(size),
        c as u16,
    ).get_Ok_0();
    fp.component == pt.0
        && fp.x == pt.1 && fp.y == pt.2
        && fp.width == pt.3 && fp.height == pt.4
        && fp.fraction_bits == pt.5
        && (fp.fraction_bits == 0u8 || fp.fraction_bits == 16u8)
        && fp.samples.len() == pt.6.len()
        && fp.samples.len() == (fp.width as nat) * (fp.height as nat)
        && forall|k: int| 0 <= k < pt.6.len() ==>
            compact_sample_matches_i64(pt.6[k], pt.5, info, #[trigger] fp.samples@[k])
}

}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        old(planes).len() == size.components,
        forall|c: int| 0 <= c < old(planes).len() ==> {
            let p = #[trigger] old(planes)@[c];
            p.component == c as u16
                && (p.fraction_bits == 0u8 || p.fraction_bits == 16u8)
                && p.samples.len() == (p.width as nat) * (p.height as nat)
        },
        forall|c: int| 0 <= c < size.components ==> {
            let info_res = #[trigger] crate::specs::part1_image_size_component(
                codestream::image_size_component_count(size),
                codestream::image_size_component_infos(size),
                c as u16,
            );
            info_res.is_ok() && compact_precision_ok(info_res.get_Ok_0())
        },
    ensures
        result ==> ({
            let raw = mallat_planes_i32_view(old(planes)@);
            let ct = crate::specs::part1_prepared_standard_transform(raw, standard);
            ct.0 == Ok::<(), DecodeError>(())
                && final(planes).len() == old(planes).len()
                && ct.1.len() == final(planes).len()
                && forall|c: int| 0 <= c < final(planes).len() ==>
                    ct.1[c].0 == old(planes)@[c].component
                        && finalized_tile_plane_ok(size, ct.1, c, #[trigger] final(planes)@[c])
        }),
))]
fn finalize_tile_planes_in_place(
    planes: &mut [MallatPlaneI32],
    size: &ImageSize,
    standard: (bool, bool),
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost orig_raw = mallat_planes_i32_view(planes@);
    }
    let start_c = if standard.0 {
        if planes.len() < 3 {
            return false;
        }
        let irreversible = standard.1;
        let expected_fb = if irreversible { 16_u8 } else { 0_u8 };
        if (planes[0].x, planes[0].y, planes[0].width, planes[0].height)
            != (planes[1].x, planes[1].y, planes[1].width, planes[1].height)
            || (planes[0].x, planes[0].y, planes[0].width, planes[0].height)
                != (planes[2].x, planes[2].y, planes[2].width, planes[2].height)
            || planes[0].samples.len() != planes[1].samples.len()
            || planes[0].samples.len() != planes[2].samples.len()
            || planes[0].fraction_bits != expected_fb
            || planes[1].fraction_bits != expected_fb
            || planes[2].fraction_bits != expected_fb
        {
            return false;
        }
        let Ok(info0) = codestream::image_component_info(size, 0) else {
            return false;
        };
        let Ok(info1) = codestream::image_component_info(size, 1) else {
            return false;
        };
        let Ok(info2) = codestream::image_component_info(size, 2) else {
            return false;
        };
        let mut r_vec = Vec::new();
        let mut g_vec = Vec::new();
        let mut b_vec = Vec::new();
        core::mem::swap(&mut planes[0].samples, &mut r_vec);
        core::mem::swap(&mut planes[1].samples, &mut g_vec);
        core::mem::swap(&mut planes[2].samples, &mut b_vec);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost orig_r = r_vec@;
        }
        let all_u8 = !info0.signed
            && info0.precision == 8
            && !info1.signed
            && info1.precision == 8
            && !info2.signed
            && info2.precision == 8;
        if all_u8 {
            apply_i32_standard_ct_and_finalize_u8(&mut r_vec, &mut g_vec, &mut b_vec, irreversible);
        } else if irreversible {
            finalize_ict_in_place_i32(&mut r_vec, &mut g_vec, &mut b_vec, [info0, info1, info2]);
        } else {
            finalize_rct_in_place_i32(&mut r_vec, &mut g_vec, &mut b_vec, [info0, info1, info2]);
        }
        core::mem::swap(&mut planes[0].samples, &mut r_vec);
        core::mem::swap(&mut planes[1].samples, &mut g_vec);
        core::mem::swap(&mut planes[2].samples, &mut b_vec);
        #[cfg(verus_keep_ghost)]
        proof! {
            if irreversible {
                lemma_tile_ict_prefix(orig_raw, planes[0].samples.len(), planes[0].samples.len() as nat);
            } else {
                lemma_tile_rct_prefix(orig_raw, planes[0].samples.len(), planes[0].samples.len() as nat);
            }
            let ct = crate::specs::part1_prepared_standard_transform(orig_raw, standard);
            assert forall|ci: int| 0 <= ci < 3 implies {
                let fp = #[trigger] planes@[ci];
                let pt = ct.1[ci];
                let info = crate::specs::part1_image_size_component(
                    codestream::image_size_component_count(size),
                    codestream::image_size_component_infos(size),
                    ci as u16,
                ).get_Ok_0();
                fp.component == pt.0
                    && pt.0 == old(planes)@[ci].component
                    && fp.x == pt.1 && fp.y == pt.2
                    && fp.width == pt.3 && fp.height == pt.4
                    && fp.fraction_bits == pt.5
                    && (fp.fraction_bits == 0u8 || fp.fraction_bits == 16u8)
                    && fp.samples.len() == pt.6.len()
                    && fp.samples.len() == (fp.width as nat) * (fp.height as nat)
                    && forall|k: int| 0 <= k < pt.6.len() ==>
                        compact_sample_matches_i64(pt.6[k], pt.5, info, #[trigger] fp.samples@[k])
            } by {
                let _ = old(planes)@[ci];
                let info_ci = crate::specs::part1_image_size_component(
                    codestream::image_size_component_count(size),
                    codestream::image_size_component_infos(size),
                    ci as u16,
                ).get_Ok_0();
                assert forall|k: int| 0 <= k < ct.1[ci].6.len() implies
                    compact_sample_matches_i64(
                        ct.1[ci].6[k],
                        ct.1[ci].5,
                        info_ci,
                        #[trigger] planes@[ci].samples@[k],
                    ) by {
                    let _ = orig_r[k];
                    let _ = orig_raw[0].6[k];
                    if all_u8 {
                        lemma_u8_sample_matches_info(
                            ct.1[ci].6[k],
                            ct.1[ci].5,
                            info_ci,
                            planes@[ci].samples@[k],
                        );
                    }
                }
            }
        }
        3_usize
    } else {
        0_usize
    };
    let mut c = start_c;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start_c <= c <= planes.len(),
            planes.len() == old(planes).len(),
            planes.len() == size.components,
            orig_raw == mallat_planes_i32_view(old(planes)@),
            crate::specs::part1_prepared_standard_transform(orig_raw, standard).0 == Ok::<(), DecodeError>(()),
            crate::specs::part1_prepared_standard_transform(orig_raw, standard).1.len() == planes.len(),
            forall|ci: int| 0 <= ci < size.components ==> {
                let info_res = #[trigger] crate::specs::part1_image_size_component(
                    codestream::image_size_component_count(size),
                    codestream::image_size_component_infos(size),
                    ci as u16,
                );
                info_res.is_ok() && compact_precision_ok(info_res.get_Ok_0())
            },
            forall|ci: int| 0 <= ci < c ==> {
                let fp = #[trigger] planes@[ci];
                let pt = crate::specs::part1_prepared_standard_transform(orig_raw, standard).1[ci];
                let info = crate::specs::part1_image_size_component(
                    codestream::image_size_component_count(size),
                    codestream::image_size_component_infos(size),
                    ci as u16,
                ).get_Ok_0();
                fp.component == pt.0
                    && pt.0 == old(planes)@[ci].component
                    && fp.x == pt.1 && fp.y == pt.2
                    && fp.width == pt.3 && fp.height == pt.4
                    && fp.fraction_bits == pt.5
                    && (fp.fraction_bits == 0u8 || fp.fraction_bits == 16u8)
                    && fp.samples.len() == pt.6.len()
                    && fp.samples.len() == (fp.width as nat) * (fp.height as nat)
                    && forall|k: int| 0 <= k < pt.6.len() ==>
                        compact_sample_matches_i64(pt.6[k], pt.5, info, #[trigger] fp.samples@[k])
            },
            forall|ci: int| start_c <= ci < planes.len() ==>
                #[trigger] crate::specs::part1_prepared_standard_transform(orig_raw, standard).1[ci] == orig_raw[ci],
            forall|ci: int| c <= ci < planes.len() ==> #[trigger] planes@[ci] == old(planes)@[ci],
            forall|ci: int| 0 <= ci < old(planes).len() ==> {
                let op = #[trigger] old(planes)@[ci];
                (op.fraction_bits == 0u8 || op.fraction_bits == 16u8)
                    && op.samples.len() == (op.width as nat) * (op.height as nat)
            },
        decreases planes.len() - c,
    ))]
    while c < planes.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev_planes = planes@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(planes@[c as int] == old(planes)@[c as int]);
            let _ = old(planes)@[c as int];
            let _ = crate::specs::part1_image_size_component(
                codestream::image_size_component_count(size),
                codestream::image_size_component_infos(size),
                c as u16,
            );
        }
        let Ok(info) = codestream::image_component_info(size, c as u16) else {
            return false;
        };
        let fb = planes[c].fraction_bits;
        let mut s_vec = Vec::new();
        core::mem::swap(&mut planes[c].samples, &mut s_vec);
        finalize_plane_in_place_i32(&mut s_vec, fb, info);
        core::mem::swap(&mut planes[c].samples, &mut s_vec);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|ci: int| 0 <= ci < c as int + 1 implies {
                let fp = #[trigger] planes@[ci];
                let pt = crate::specs::part1_prepared_standard_transform(orig_raw, standard).1[ci];
                let info_ci = crate::specs::part1_image_size_component(
                    codestream::image_size_component_count(size),
                    codestream::image_size_component_infos(size),
                    ci as u16,
                ).get_Ok_0();
                fp.component == pt.0
                    && pt.0 == old(planes)@[ci].component
                    && fp.x == pt.1 && fp.y == pt.2
                    && fp.width == pt.3 && fp.height == pt.4
                    && fp.fraction_bits == pt.5
                    && (fp.fraction_bits == 0u8 || fp.fraction_bits == 16u8)
                    && fp.samples.len() == pt.6.len()
                    && fp.samples.len() == (fp.width as nat) * (fp.height as nat)
                    && forall|k: int| 0 <= k < pt.6.len() ==>
                        compact_sample_matches_i64(pt.6[k], pt.5, info_ci, #[trigger] fp.samples@[k])
            } by {
                if ci < c as int {
                    let _ = prev_planes[ci];
                } else {
                    let _ = old(planes)@[c as int];
                    assert forall|k: int| 0 <= k < planes@[c as int].samples.len() implies
                        compact_sample_matches_i64(
                            crate::specs::part1_prepared_standard_transform(orig_raw, standard).1[c as int].6[k],
                            fb,
                            info,
                            #[trigger] planes@[c as int].samples@[k],
                        ) by {
                        assert(crate::specs::part1_prepared_standard_transform(orig_raw, standard).1[c as int] == orig_raw[c as int]);
                    }
                }
            }
        }
        c += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn lemma_decode_tile_prepend_and_trailer(
    size: &ImageSize,
    tile: u16,
    parts: Seq<crate::specs::Part2OwnedTilePart>,
    caps: Option<(u32, Seq<u16>)>,
    discard: u8,
    limits: &ResourceLimits,
    initial_prepared: Seq<crate::specs::Part1AssemblyTile>,
    initial: (u64, u64, u64),
    mct_work: u64,
    tile_res: crate::specs::Part2DecodedLayoutTile,
)
    requires
        crate::specs::part2_decode_tile_parts_owned(
            size, tile, parts, caps, Some(discard), limits, Seq::empty(), initial, mct_work,
        ) == Ok::<crate::specs::Part2DecodedLayoutTile, DecodeError>(tile_res),
    ensures
        crate::specs::part2_decode_tile_parts_owned(
            size, tile, parts, caps, Some(discard), limits, initial_prepared, initial, mct_work,
        ) == Ok::<crate::specs::Part2DecodedLayoutTile, DecodeError>(
            crate::specs::Part2DecodedLayoutTile {
                prepared: initial_prepared + tile_res.prepared,
                counters: tile_res.counters,
                mct_work: tile_res.mct_work,
            },
        ),
        crate::specs::part2_trailer_tile_value(
            size, tile, parts, caps, discard, limits, initial_prepared, initial, mct_work, 0u8,
        ) == Ok::<(crate::specs::Part2DecodedLayoutTile, u8), DecodeError>((
            crate::specs::Part2DecodedLayoutTile {
                prepared: initial_prepared + tile_res.prepared,
                counters: tile_res.counters,
                mct_work: tile_res.mct_work,
            },
            0u8,
        )),
{
    let metadata = crate::specs::part2_tile_decode_metadata_owned(
        parts, codestream::image_size_component_count(size), Some(discard),
    ).get_Ok_0();
    let plan = crate::specs::part2_progression_tile_plan_owned(
        size,
        metadata.first.coding_style,
        &metadata.first.component_coding_styles,
        metadata.first.component_quantizations,
        &metadata.first.roi_shifts,
        (tile, discard),
        (
            crate::specs::part2_profile_multiple_sets(caps),
            crate::specs::part2_profile_magnitude_bound(caps),
            crate::specs::part2_profile_force_ht(caps),
            true,
        ),
        limits,
    ).get_Ok_0();
    let pkt = crate::specs::part1_progression_tile_decode_owned(
        parts, plan.grid, plan.precincts, Some(metadata.resolution_counts), limits,
    );
    let decoded_pkt = pkt.0.get_Ok_0();
    let after_precincts = pkt.1;
    tile_packets_imply_trailer_packets(
        parts, plan.grid, plan.precincts, Some(metadata.resolution_counts), limits,
        decoded_pkt, after_precincts, 0u8,
    );
    let planes = crate::specs::part2_precinct_decoder_planes(after_precincts);
    let kernels = crate::specs::part2_owned_kernel_registry(metadata.first.part2_extensions);
    let recon_empty = crate::specs::part2_reconstruct_planned_tile(
        Seq::empty(), plan.components, planes, metadata.first.component_coding_styles,
        kernels, codestream::image_size_component_count(size), codestream::image_size_component_infos(size),
        metadata.first.multiple_component_transform, metadata.standard, mct_work,
        crate::limits::resource_work_limit(limits), crate::limits::resource_decoded_bytes_limit(limits),
    );
    assert(recon_empty.0.is_ok());
    let empty_prefix = crate::specs::part2_reconstruct_components_prefix(
        Seq::empty(), plan.components, planes, metadata.first.component_coding_styles,
        kernels, crate::limits::resource_decoded_bytes_limit(limits), plan.components.len(),
    );
    assert(empty_prefix.0.is_ok());
    let () = empty_prefix.0.get_Ok_0();
    assert(empty_prefix == (Ok::<(), DecodeError>(()), empty_prefix.1));
    reconstruct_components_prefix_prepend(
        initial_prepared, plan.components, planes, metadata.first.component_coding_styles,
        kernels, crate::limits::resource_decoded_bytes_limit(limits), plan.components.len(),
        empty_prefix.1,
    );
    assert((initial_prepared + empty_prefix.1).skip(initial_prepared.len() as int) =~= empty_prefix.1);
    assert(empty_prefix.1.skip(0) =~= empty_prefix.1);
    let finished = crate::specs::part2_finish_prepared_tile(
        empty_prefix.1,
        codestream::image_size_component_count(size),
        codestream::image_size_component_infos(size),
        metadata.first.multiple_component_transform,
        metadata.standard,
        mct_work,
        crate::limits::resource_work_limit(limits),
        crate::limits::resource_decoded_bytes_limit(limits),
    );
    assert(Seq::<crate::specs::Part1AssemblyTile>::empty() + finished.1 =~= finished.1);
}

}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        forall|c: int| 0 <= c < size.components ==> {
            let info_res = #[trigger] crate::specs::part1_image_size_component(
                codestream::image_size_component_count(size),
                codestream::image_size_component_infos(size),
                c as u16,
            );
            info_res.is_ok() && compact_precision_ok(info_res.get_Ok_0())
        },
    ensures match result {
        None => true,
        Some(planes) => {
            let post_tiles = super::prepared_components_view(prepared@);
            planes.len() == size.components as usize
                && post_tiles.len() == planes.len()
                && (forall|c: int| 0 <= c < planes.len() ==> #[trigger] post_tiles[c].0 == c as u16)
                && (forall|c: int| 0 <= c < planes.len() ==>
                    finalized_tile_plane_ok(size, post_tiles, c, #[trigger] planes@[c]))
        },
    },
))]
fn finalize_prepared_tile_to_i32(
    prepared: &[super::PreparedTileComponent],
    size: &ImageSize,
) -> Option<Vec<MallatPlaneI32>> {
    let comp_count = usize::from(size.components);
    if prepared.len() != comp_count {
        return None;
    }
    let mut out: Vec<MallatPlaneI32> = crate::allocation::empty_with_capacity(comp_count).ok()?;
    let mut c = 0_usize;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost post = super::prepared_components_view(prepared@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= comp_count,
            comp_count == size.components as usize && comp_count == prepared.len(),
            post == super::prepared_components_view(prepared@),
            out.len() == c,
            forall|ci: int| 0 <= ci < size.components ==> {
                let info_res = #[trigger] crate::specs::part1_image_size_component(
                    codestream::image_size_component_count(size),
                    codestream::image_size_component_infos(size),
                    ci as u16,
                );
                info_res.is_ok() && compact_precision_ok(info_res.get_Ok_0())
            },
            forall|ci: int| 0 <= ci < c ==> #[trigger] post[ci].0 == ci as u16,
            forall|ci: int| 0 <= ci < c ==>
                finalized_tile_plane_ok(size, post, ci, #[trigger] out@[ci]),
        decreases comp_count - c,
    ))]
    while c < comp_count {
        #[cfg(verus_keep_ghost)]
        proof! {
            let _ = crate::specs::part1_image_size_component(
                codestream::image_size_component_count(size),
                codestream::image_size_component_infos(size),
                c as u16,
            );
        }
        let tile = prepared[c].as_tile_component();
        if usize::from(tile.component) != c {
            return None;
        }
        if tile.fraction_bits != 0 && tile.fraction_bits != 16 {
            return None;
        }
        let area = checked_area_u32(tile.width, tile.height).ok()?;
        if tile.samples.len() != area {
            return None;
        }
        let info = codestream::image_component_info(size, c as u16).ok()?;
        let mut samples: Vec<i32> = crate::allocation::empty_with_capacity(area).ok()?;
        let mut i = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= area,
                area == tile.samples.len(),
                samples.len() == i,
                compact_precision_ok(info),
                tile.fraction_bits == 0u8 || tile.fraction_bits == 16u8,
                forall|k: int| 0 <= k < i ==>
                    compact_sample_matches_i64(tile.samples@[k], tile.fraction_bits, info, #[trigger] samples@[k]),
            decreases area - i,
        ))]
        while i < area {
            let s = tile.samples[i];
            if !(-100_000_000_000_000_i64..=100_000_000_000_000_i64).contains(&s) {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost prev_samples = samples@; }
            let v = finalize_sample_from_i64(s, tile.fraction_bits, info);
            samples.push(v);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: int| 0 <= k < i as int + 1 implies
                    compact_sample_matches_i64(tile.samples@[k], tile.fraction_bits, info, #[trigger] samples@[k]) by {
                    if k < i as int {
                        let _ = prev_samples[k];
                    }
                }
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_out = out@;
            let ghost final_samples = samples@;
        }
        out.push(MallatPlaneI32 {
            component: tile.component,
            x: tile.x,
            y: tile.y,
            width: tile.width,
            height: tile.height,
            fraction_bits: tile.fraction_bits,
            samples,
        });
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(crate::specs::part1_prepared_as_tile(super::prepared_component_view(prepared@[c as int]))
                == super::prepared_component_view(prepared@[c as int]));
            assert(post[c as int] == crate::image::assembly_tile_view(tile));
            assert(out@[c as int].samples@ == final_samples);
            assert(info == crate::specs::part1_image_size_component(
                codestream::image_size_component_count(size),
                codestream::image_size_component_infos(size),
                c as u16,
            ).get_Ok_0());
            assert(finalized_tile_plane_ok(size, post, c as int, out@[c as int])) by {
                assert forall|k: int| 0 <= k < post[c as int].6.len() implies
                    compact_sample_matches_i64(post[c as int].6[k], post[c as int].5, info, #[trigger] out@[c as int].samples@[k]) by {
                    assert(out@[c as int].samples@[k] == final_samples[k]);
                }
            }
            assert forall|ci: int| 0 <= ci < c as int + 1 implies
                finalized_tile_plane_ok(size, post, ci, #[trigger] out@[ci]) by {
                if ci < c as int {
                    assert(out@[ci] == prev_out[ci]);
                    let _ = prev_out[ci];
                }
            }
        }
        c += 1;
    }
    Some(out)
}

#[cfg_attr(verus_keep_ghost, verus_spec())]
fn recycle_tile_planes(tile_scratch: &mut CompactTileScratch<'_>, mut planes: Vec<MallatPlaneI32>) {
    let n = planes.len();
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == planes.len(),
        decreases n - i,
    ))]
    while i < n {
        let mut buf = Vec::new();
        core::mem::swap(&mut planes[i].samples, &mut buf);
        if i < tile_scratch.tile_planes.len() {
            tile_scratch.tile_planes[i] = buf;
        } else if crate::allocation::reserve_additional(&mut tile_scratch.tile_planes, 1).is_ok() {
            tile_scratch.tile_planes.push(buf);
        }
        i += 1;
    }
}

type CompactTileOutput = (Vec<MallatPlaneI32>, (u64, u64, u64), u64);

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        codestream::image_size_component_count(size) == size.components,
        forall|c: int| 0 <= c < size.components ==> {
            let info_res = #[trigger] crate::specs::part1_image_size_component(
                codestream::image_size_component_count(size),
                codestream::image_size_component_infos(size),
                c as u16,
            );
            info_res.is_ok() && compact_precision_ok(info_res.get_Ok_0())
        },
    ensures match result {
        None => true,
        Some((planes, next_counters, next_work)) => {
            let tile_res = crate::specs::part2_decode_tile_parts_owned(
                size,
                tile_index,
                codestream::tile_parts_owned_view(tile_parts@),
                codestream::codestream_profile_capabilities(profile),
                Some(discard_levels),
                limits,
                Seq::empty(),
                counters,
                mct_work,
            );
            tile_res.is_ok()
                && tile_res.get_Ok_0().counters == next_counters
                && tile_res.get_Ok_0().mct_work == next_work
                && planes.len() == size.components as usize
                && tile_res.get_Ok_0().prepared.len() == planes.len()
                && (forall|c: int| 0 <= c < planes.len() ==> #[trigger] tile_res.get_Ok_0().prepared[c].0 == c as u16)
                && (forall|c: int| 0 <= c < planes.len() ==>
                    finalized_tile_plane_ok(size, tile_res.get_Ok_0().prepared, c, #[trigger] planes@[c]))
        },
    },
))]
fn try_decode_one_tile_compact<'data>(
    size: &ImageSize,
    tile_index: u16,
    tile_parts: &[codestream::TilePartPayload<'data>],
    profile: &codestream::CodestreamProfile,
    discard_levels: u8,
    tile_scratch: &mut CompactTileScratch<'data>,
    limits: &ResourceLimits,
    counters: (u64, u64, u64),
    mct_work: u64,
) -> Option<CompactTileOutput> {
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    if crate::deadline::checkpoint().is_err() {
        return None;
    }
    // Fast path: direct Mallat i32 reconstruction + in-place RCT/ICT & DC-shift finalization.
    if tile_eligible_compact(size, tile_index, tile_parts, profile) {
        let metadata_res =
            prepare_tile_decode_metadata(tile_parts, size.components, Some(discard_levels));
        #[cfg(verus_keep_ghost)]
        proof! {
            if metadata_res.is_ok() {
                assert(super::tile_decode_metadata_outcome(metadata_res)
                    != Err::<crate::specs::Part2TileDecodeMetadata, DecodeError>(DecodeError::AllocationFailed));
            }
        }
        #[allow(
            clippy::collapsible_if,
            reason = "MSRV 1.88 and Verus require separate if-let bindings."
        )]
        if let Ok(metadata) = metadata_res {
            if let Some(mut decoded_tile) = try_decode_tile_i32_into(
                size,
                tile_index,
                tile_parts,
                profile,
                Some(discard_levels),
                &metadata,
                tile_scratch,
                limits,
                counters,
            ) {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost raw_planes = decoded_tile.planes@;
                    let ghost raw_tiles = mallat_planes_i32_view(decoded_tile.planes@);
                }
                if finalize_tile_planes_in_place(
                    &mut decoded_tile.planes,
                    size,
                    decoded_tile.standard,
                ) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let post = crate::specs::part1_prepared_standard_transform(raw_tiles, decoded_tile.standard).1;
                        let at_res = crate::specs::part2_decode_tile_parts_at(
                            size, tile_index, tile_parts@, codestream::codestream_profile_capabilities(profile),
                            Some(discard_levels), limits, Seq::empty(), counters, mct_work,
                        );
                        let owned_res = crate::specs::part2_decode_tile_parts_owned(
                            size, tile_index, codestream::tile_parts_owned_view(tile_parts@),
                            codestream::codestream_profile_capabilities(profile),
                            Some(discard_levels), limits, Seq::empty(), counters, mct_work,
                        );
                        assert(at_res == owned_res);
                        assert(Seq::<crate::specs::Part1AssemblyTile>::empty() + post =~= post);
                        assert(owned_res == Ok::<crate::specs::Part2DecodedLayoutTile, DecodeError>(
                            crate::specs::Part2DecodedLayoutTile {
                                prepared: post,
                                counters: decoded_tile.counters,
                                mct_work,
                            },
                        ));
                        assert forall|c: int| 0 <= c < decoded_tile.planes.len() implies
                            #[trigger] owned_res.get_Ok_0().prepared[c].0 == c as u16 by {
                            let _ = raw_planes[c];
                            let _ = decoded_tile.planes@[c];
                        }
                        assert forall|c: int| 0 <= c < decoded_tile.planes.len() implies
                            finalized_tile_plane_ok(size, owned_res.get_Ok_0().prepared, c, #[trigger] decoded_tile.planes@[c]) by {
                            let _ = decoded_tile.planes@[c];
                        }
                    }
                    return Some((decoded_tile.planes, decoded_tile.counters, mct_work));
                }
            }
        }
    }
    // Per-tile fallback: decode this single tile via baseline and finalize into i32.
    let decoded_res = decode_tile_parts_at(
        size,
        tile_index,
        tile_parts,
        profile,
        Some(discard_levels),
        limits,
        Vec::new(),
        counters,
        mct_work,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        if decoded_res.is_ok() {
            assert(super::decoded_layout_tile_outcome(decoded_res)
                != Err::<crate::specs::Part2DecodedLayoutTile, DecodeError>(DecodeError::AllocationFailed));
            reveal(super::decoded_layout_tile_view);
            assert(super::prepared_components_view(Seq::<super::PreparedTileComponent>::empty()) =~= Seq::empty());
        }
    }
    let decoded = decoded_res.ok()?;
    let planes = finalize_prepared_tile_to_i32(&decoded.prepared, size)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::decoded_layout_tile_view);
        let tile_res = crate::specs::part2_decode_tile_parts_owned(
            size,
            tile_index,
            codestream::tile_parts_owned_view(tile_parts@),
            codestream::codestream_profile_capabilities(profile),
            Some(discard_levels),
            limits,
            Seq::empty(),
            counters,
            mct_work,
        );
        assert(tile_res == Ok::<crate::specs::Part2DecodedLayoutTile, DecodeError>(
            crate::specs::Part2DecodedLayoutTile {
                prepared: super::prepared_components_view(decoded.prepared@),
                counters: decoded.counters,
                mct_work: decoded.mct_work,
            },
        ));
        assert forall|c: int| 0 <= c < planes.len() implies
            #[trigger] tile_res.get_Ok_0().prepared[c].0 == c as u16 by {}
        assert forall|c: int| 0 <= c < planes.len() implies
            finalized_tile_plane_ok(size, tile_res.get_Ok_0().prepared, c, #[trigger] planes@[c]) by {
            let _ = planes@[c];
        }
    }
    Some((planes, decoded.counters, decoded.mct_work))
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        tile_cursor_valid(*old(cursor)),
        dw > 0 && dh > 0,
        dx as nat + dw as nat <= old(cursor).width as nat,
        dy as nat + dh as nat <= old(cursor).height as nat,
    ensures
        !result ==> *final(cursor) == *old(cursor),
        result ==> ({
            let c0 = *old(cursor);
            let c1 = *final(cursor);
            c1.width == c0.width && c1.height == c0.height
                && tile_cursor_valid(c1)
                && (forall|r: int, col: int| dy as int <= r && r < dy as int + dh as int
                    && dx as int <= col && col < dx as int + dw as int ==>
                    !#[trigger] tile_cursor_visited_cell(c0, r, col))
                && (forall|r: int, col: int| 0 <= r < c0.height && 0 <= col < c0.width ==> {
                    let inside = dy as int <= r && r < dy as int + dh as int
                        && dx as int <= col && col < dx as int + dw as int;
                    #[trigger] tile_cursor_visited_cell(c1, r, col)
                        == (inside || tile_cursor_visited_cell(c0, r, col))
                })
        }),
))]
fn advance_tile_cursor(cursor: &mut TileGridCursor, dx: u32, dy: u32, dw: u32, dh: u32) -> bool {
    if cursor.cur_x == 0 && cursor.cur_y == 0 && cursor.row_h == 0 {
        if dx != 0 || dy != 0 {
            return false;
        }
        cursor.cur_x = dw;
        cursor.row_h = dh;
        return true;
    }
    if dx == cursor.cur_x && dy == cursor.cur_y && dh == cursor.row_h {
        cursor.cur_x = dx + dw;
        return true;
    }
    if cursor.cur_x == cursor.width && dx == 0 && dy == cursor.cur_y + cursor.row_h {
        cursor.cur_y = dy;
        cursor.cur_x = dw;
        cursor.row_h = dh;
        return true;
    }
    false
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn lemma_scatter_matches_assembly_step(
    old_plane: crate::specs::Part1AssemblyPlane,
    ghost_tile: crate::specs::Part1AssemblyTile,
    old_cursor: TileGridCursor,
    new_cursor: TileGridCursor,
    old_dst: Seq<i32>,
    new_dst: Seq<i32>,
    old_fb: Option<u8>,
    new_fb: Option<u8>,
    crop: [u32; 4],
    component: u16,
    info: ComponentInfo,
    src_x: u32,
    src_y: u32,
    src_w: u32,
    src_h: u32,
    src_fb: u8,
    src_samples: Seq<i32>,
)
    requires
        tile_cursor_valid(old_cursor),
        tile_cursor_valid(new_cursor),
        new_cursor.width == old_cursor.width && new_cursor.height == old_cursor.height,
        old_dst.len() == (old_cursor.width as nat) * (old_cursor.height as nat),
        old_dst.len() <= usize::MAX,
        new_dst.len() == old_dst.len(),
        crop[0] <= crop[2] && crop[1] <= crop[3],
        crop[2] - crop[0] == old_cursor.width && crop[3] - crop[1] == old_cursor.height,
        compact_precision_ok(info),
        src_fb == 0u8 || src_fb == 16u8,
        src_samples.len() == (src_w as nat) * (src_h as nat),
        src_samples.len() <= usize::MAX,
        old_plane.0 == old_cursor.width && old_plane.1 == old_cursor.height,
        old_plane.2 == old_fb,
        old_plane.3.len() == old_dst.len(),
        old_plane.4 == tile_cursor_visited_seq(old_cursor),
        forall|idx: int| 0 <= idx < old_dst.len() && #[trigger] old_plane.4[idx] ==>
            old_plane.2.is_some()
                && compact_sample_matches_i64(old_plane.3[idx], old_plane.2.get_Some_0(), info, old_dst[idx]),
        ghost_tile.0 == component && ghost_tile.1 == src_x && ghost_tile.2 == src_y
            && ghost_tile.3 == src_w && ghost_tile.4 == src_h
            && ghost_tile.5 == src_fb && ghost_tile.6.len() == src_samples.len(),
        forall|k: int| 0 <= k < src_samples.len() ==>
            compact_sample_matches_i64(ghost_tile.6[k], src_fb, info, #[trigger] src_samples[k]),
        old_fb.is_none() || old_fb == Some(src_fb),
        new_fb == Some(src_fb),
        src_x as nat + src_w as nat <= u32::MAX as nat,
        src_y as nat + src_h as nat <= u32::MAX as nat,
        ({
            let ix0 = if src_x >= crop[0] { src_x } else { crop[0] };
            let iy0 = if src_y >= crop[1] { src_y } else { crop[1] };
            let sx1 = (src_x + src_w) as u32;
            let sy1 = (src_y + src_h) as u32;
            let ix1 = if sx1 <= crop[2] { sx1 } else { crop[2] };
            let iy1 = if sy1 <= crop[3] { sy1 } else { crop[3] };
            if ix0 >= ix1 || iy0 >= iy1 {
                new_cursor == old_cursor && new_dst == old_dst
            } else {
                let dx = (ix0 - crop[0]) as int;
                let dy = (iy0 - crop[1]) as int;
                let dw = (ix1 - ix0) as int;
                let dh = (iy1 - iy0) as int;
                let sx = (ix0 - src_x) as int;
                let sy = (iy0 - src_y) as int;
                (forall|r: int, col: int| dy <= r && r < dy + dh && dx <= col && col < dx + dw ==>
                    !#[trigger] tile_cursor_visited_cell(old_cursor, r, col))
                && (forall|r: int, col: int| 0 <= r < old_cursor.height && 0 <= col < old_cursor.width ==> {
                    let inside = dy <= r && r < dy + dh && dx <= col && col < dx + dw;
                    #[trigger] tile_cursor_visited_cell(new_cursor, r, col)
                        == (inside || tile_cursor_visited_cell(old_cursor, r, col))
                })
                && (forall|idx: int| 0 <= idx < new_dst.len() ==> {
                    let r = idx / (old_cursor.width as int);
                    let col = idx % (old_cursor.width as int);
                    let inside = dy <= r && r < dy + dh && dx <= col && col < dx + dw;
                    if inside {
                        #[trigger] new_dst[idx] == src_samples[(sy + (r - dy)) * (src_w as int) + (sx + (col - dx))]
                    } else {
                        new_dst[idx] == old_dst[idx]
                    }
                })
            }
        }),
    ensures ({
        let step = crate::specs::part1_assembly_tile_step(
            old_plane,
            ghost_tile,
            component,
            Some((crop[0], crop[1], crop[2], crop[3])),
        );
        step.0 == Ok::<(), DecodeError>(())
            && step.1.0 == new_cursor.width && step.1.1 == new_cursor.height
            && step.1.2 == new_fb
            && step.1.3.len() == new_dst.len()
            && step.1.4 == tile_cursor_visited_seq(new_cursor)
            && forall|idx: int| 0 <= idx < new_dst.len() && step.1.4[idx] ==>
                compact_sample_matches_i64(step.1.3[idx], src_fb, info, #[trigger] new_dst[idx])
    }),
{
    reveal(crate::specs::part1_assembly_tile_step);
    let updated_plane = (old_plane.0, old_plane.1, Some(src_fb), old_plane.3, old_plane.4);
    let ix0 = if src_x >= crop[0] { src_x } else { crop[0] };
    let iy0 = if src_y >= crop[1] { src_y } else { crop[1] };
    let sx1 = (src_x + src_w) as u32;
    let sy1 = (src_y + src_h) as u32;
    let ix1 = if sx1 <= crop[2] { sx1 } else { crop[2] };
    let iy1 = if sy1 <= crop[3] { sy1 } else { crop[3] };
    if ix0 >= ix1 || iy0 >= iy1 {
        let step = crate::specs::part1_assembly_tile_step(
            old_plane, ghost_tile, component, Some((crop[0], crop[1], crop[2], crop[3])),
        );
        assert(step.0 == Ok::<(), DecodeError>(()));
        assert(step.1 == updated_plane);
    } else {
        let dx = (ix0 - crop[0]) as int;
        let dy = (iy0 - crop[1]) as int;
        let dw = (ix1 - ix0) as int;
        let dh = (iy1 - iy0) as int;
        let sx = (ix0 - src_x) as int;
        let sy = (iy0 - src_y) as int;
        assert(src_w > 0 && src_h > 0);
        assert forall|idx: int| 0 <= idx < updated_plane.4.len() implies ({
            let r = idx / (old_cursor.width as int);
            let col = idx % (old_cursor.width as int);
            ((iy0 - crop[1]) as int <= r && r < (iy1 - crop[1]) as int
                && (ix0 - crop[0]) as int <= col && col < (ix1 - crop[0]) as int) ==>
                !#[trigger] updated_plane.4[idx]
        }) by {
            crate::specs::rowwise_coordinates(idx, old_cursor.width as int, old_cursor.height as int);
            let r = idx / (old_cursor.width as int);
            let col = idx % (old_cursor.width as int);
            if dy <= r && r < dy + dh && dx <= col && col < dx + dw {
                assert(!tile_cursor_visited_cell(old_cursor, r, col));
            }
        }
        lemma_assembly_rect_step(
            updated_plane, ghost_tile, ix0, iy0, ix1, iy1, crop[0], crop[1], dh as nat,
        );
        let step = crate::specs::part1_assembly_tile_step(
            old_plane, ghost_tile, component, Some((crop[0], crop[1], crop[2], crop[3])),
        );
        assert(step.1.4 =~= tile_cursor_visited_seq(new_cursor)) by {
            assert forall|idx: int| 0 <= idx < new_dst.len() implies
                step.1.4[idx] == tile_cursor_visited_seq(new_cursor)[idx] by {
                crate::specs::rowwise_coordinates(idx, old_cursor.width as int, old_cursor.height as int);
                let _ = step.1.3[idx];
                let r = idx / (old_cursor.width as int);
                let col = idx % (old_cursor.width as int);
                assert(tile_cursor_visited_cell(new_cursor, r, col)
                    == ((dy <= r && r < dy + dh && dx <= col && col < dx + dw)
                        || tile_cursor_visited_cell(old_cursor, r, col)));
            }
        }
        assert forall|idx: int| 0 <= idx < new_dst.len() && step.1.4[idx] implies
            compact_sample_matches_i64(step.1.3[idx], src_fb, info, #[trigger] new_dst[idx]) by {
            crate::specs::rowwise_coordinates(idx, old_cursor.width as int, old_cursor.height as int);
            let r = idx / (old_cursor.width as int);
            let col = idx % (old_cursor.width as int);
            let inside = dy <= r && r < dy + dh && dx <= col && col < dx + dw;
            if inside {
                let k = (sy + (r - dy)) * (src_w as int) + (sx + (col - dx));
                assert(0 <= k < src_samples.len() as int) by(nonlinear_arith)
                    requires 0 <= sy + (r - dy) < src_h, 0 <= sx + (col - dx) < src_w,
                        src_samples.len() == (src_w as nat) * (src_h as nat),
                        k == (sy + (r - dy)) * (src_w as int) + (sx + (col - dx));
                let _ = src_samples[k];
            } else {
                assert(old_plane.4[idx]);
                let _ = old_dst[idx];
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_single_tile_full_cover_assembly(
    size: crate::specs::Part1AssemblySize,
    tiles: Seq<crate::specs::Part1AssemblyTile>,
    header: (u32, u32, u32, u32, u32),
    region: [u32; 4],
    discard: u8,
    max_bytes: u64,
    dims_seq: Seq<(ComponentInfo, u32, u32, u32, u32, u32, u32)>,
    crops_seq: Seq<(u32, u32, u32, u32)>,
    total_bytes: u64,
)
    requires
        crate::specs::part1_assembly_selected_header(region, discard) == Ok(header),
        tiles.len() == size.4 as nat,
        dims_seq.len() == size.4 as nat,
        crops_seq.len() == size.4 as nat,
        forall|c: int| 0 <= c < size.4 as int ==> {
            let d = #[trigger] dims_seq[c];
            let crop = crops_seq[c];
            let t = tiles[c];
            crate::specs::part1_assembly_component_dimensions(size, c as u16, (0u32, 0u32), Some((region, header.0)))
                == Ok::<(ComponentInfo, u32, u32, u32, u32, u32, u32), DecodeError>(d)
                && crate::specs::part1_assembly_component_crop(size, d, true)
                    == Ok::<Option<(u32, u32, u32, u32)>, DecodeError>(Some(crop))
                && d.1 > 0 && d.2 > 0
                && crop.2 == crop.0 + d.1 && crop.3 == crop.1 + d.2
                && t.0 == c as u16 && t.1 == crop.0 && t.2 == crop.1
                && t.3 == d.1 && t.4 == d.2
                && t.6.len() == (d.1 as nat) * (d.2 as nat)
                && t.6.len() <= usize::MAX
        },
        part1_decoded_bytes_sum(
            Seq::new(tiles.len(), |c: int| (dims_seq[c].1, dims_seq[c].2, dims_seq[c].0, tiles[c].5, tiles[c].6)),
            max_bytes,
            tiles.len(),
        ) == Ok(total_bytes),
    ensures
        crate::specs::part1_assemble_selected_image(size, tiles, region, discard, max_bytes)
            == Ok::<crate::specs::Part1DecodedImageModel, DecodeError>((
                header.3,
                header.4,
                header.1,
                header.2,
                Seq::new(tiles.len(), |c: int| (dims_seq[c].1, dims_seq[c].2, dims_seq[c].0, tiles[c].5, tiles[c].6)),
            )),
{
    let decoded_comps = Seq::new(tiles.len(), |c: int| (dims_seq[c].1, dims_seq[c].2, dims_seq[c].0, tiles[c].5, tiles[c].6));
    let original = (header.3, header.4, header.1, header.2, Seq::<crate::specs::Part1DecodedComponentModel>::empty());
    lemma_single_tile_assembly_prefix(
        original, size, tiles, header, region, max_bytes, dims_seq, crops_seq, decoded_comps, tiles.len(), total_bytes,
    );
    assert(decoded_comps.take(tiles.len() as int) =~= decoded_comps);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_single_tile_assembly_prefix(
    original: crate::specs::Part1DecodedImageModel,
    size: crate::specs::Part1AssemblySize,
    tiles: Seq<crate::specs::Part1AssemblyTile>,
    header: (u32, u32, u32, u32, u32),
    region: [u32; 4],
    max_bytes: u64,
    dims_seq: Seq<(ComponentInfo, u32, u32, u32, u32, u32, u32)>,
    crops_seq: Seq<(u32, u32, u32, u32)>,
    decoded_comps: Seq<crate::specs::Part1DecodedComponentModel>,
    count: nat,
    bytes: u64,
)
    requires
        count <= size.4 as nat,
        original == (header.3, header.4, header.1, header.2, Seq::<crate::specs::Part1DecodedComponentModel>::empty()),
        tiles.len() == size.4 as nat,
        dims_seq.len() == size.4 as nat,
        crops_seq.len() == size.4 as nat,
        decoded_comps == Seq::new(tiles.len(), |c: int| (dims_seq[c].1, dims_seq[c].2, dims_seq[c].0, tiles[c].5, tiles[c].6)),
        forall|c: int| 0 <= c < size.4 as int ==> {
            let d = #[trigger] dims_seq[c];
            let crop = crops_seq[c];
            let t = tiles[c];
            crate::specs::part1_assembly_component_dimensions(size, c as u16, (0u32, 0u32), Some((region, header.0)))
                == Ok::<(ComponentInfo, u32, u32, u32, u32, u32, u32), DecodeError>(d)
                && crate::specs::part1_assembly_component_crop(size, d, true)
                    == Ok::<Option<(u32, u32, u32, u32)>, DecodeError>(Some(crop))
                && d.1 > 0 && d.2 > 0
                && crop.2 == crop.0 + d.1 && crop.3 == crop.1 + d.2
                && t.0 == c as u16 && t.1 == crop.0 && t.2 == crop.1
                && t.3 == d.1 && t.4 == d.2
                && t.6.len() == (d.1 as nat) * (d.2 as nat)
                && t.6.len() <= usize::MAX
        },
        part1_decoded_bytes_sum(decoded_comps, max_bytes, count) == Ok(bytes),
    ensures
        crate::specs::part1_assembly_components_prefix(
            original, 0, size, tiles, (0u32, 0u32), Some((region, header.0)), max_bytes, count,
        ) == (Ok::<(), DecodeError>(()), (header.3, header.4, header.1, header.2, decoded_comps.take(count as int)), bytes),
    decreases count,
{
    if count == 0 {
        crate::proofs::production_impl::production_assembly_components_empty(
            original, 0, size, tiles, (0u32, 0u32), Some((region, header.0)), max_bytes,
        );
        assert(decoded_comps.take(0) =~= Seq::empty());
    } else {
        let idx = (count - 1) as int;
        let prev_bytes = part1_decoded_bytes_sum(decoded_comps, max_bytes, idx as nat).get_Ok_0();
        lemma_single_tile_assembly_prefix(
            original, size, tiles, header, region, max_bytes, dims_seq, crops_seq, decoded_comps, idx as nat, prev_bytes,
        );
        crate::proofs::production_impl::production_assembly_components_step(
            original, 0, size, tiles, (0u32, 0u32), Some((region, header.0)), max_bytes, idx as nat,
        );
        let d = dims_seq[idx];
        let crop = crops_seq[idx];
        let t = tiles[idx];
        let area = (d.1 as nat) * (d.2 as nat);
        let init_plane: crate::specs::Part1AssemblyPlane = (
            d.1, d.2, None,
            Seq::new(area, |_i: int| 0i64),
            Seq::new(area, |_i: int| false),
        );
        let mid_plane: crate::specs::Part1AssemblyPlane = (
            d.1, d.2, Some(t.5),
            t.6,
            Seq::new(area, |_i: int| true),
        );
        lemma_assembly_rect_step(
            (d.1, d.2, Some(t.5), init_plane.3, init_plane.4),
            t, crop.0, crop.1, crop.2, crop.3, crop.0, crop.1, d.2 as nat,
        );
        let step = crate::specs::part1_assembly_tile_step(init_plane, t, idx as u16, Some(crop));
        reveal(crate::specs::part1_assembly_tile_step);
        assert(step.0 == Ok::<(), DecodeError>(()));
        assert(step.1.3 =~= t.6) by {
            assert forall|i: int| 0 <= i < area as int implies step.1.3[i] == t.6[i] by {
                crate::specs::rowwise_coordinates(i, d.1 as int, d.2 as int);
                let r = i / (d.1 as int);
                let col = i % (d.1 as int);
                assert(r * (d.1 as int) + col == i);
                let _ = step.1.3[i];
            }
        }
        assert(step.1.4 =~= mid_plane.4) by {
            assert forall|i: int| 0 <= i < area as int implies step.1.4[i] by {
                crate::specs::rowwise_coordinates(i, d.1 as int, d.2 as int);
                let _ = step.1.3[i];
            }
        }
        assert(step.1 == mid_plane);
        crate::proofs::production_impl::production_assembly_tiles_empty(
            init_plane, Seq::empty(), idx as u16, Some(crop),
        );
        assert forall|j: int| 0 <= j < tiles.len() implies tiles[j].0 == j as u16 by {
            let _ = dims_seq[j];
        }
        lemma_assembly_tiles_append_batch(
            init_plane, Seq::empty(), tiles, init_plane, mid_plane, idx as u16, Some(crop), tiles.len(),
        );
        assert(Seq::<crate::specs::Part1AssemblyTile>::empty() + tiles =~= tiles);
        assert(crate::specs::part1_collect_assembly_tiles(init_plane, tiles, idx as u16, Some(crop))
            == (Ok::<(), DecodeError>(()), mid_plane));
        assert(decoded_comps.take(idx).push(decoded_comps[idx]) =~= decoded_comps.take(count as int));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_multi_tile_assembly_prefix(
    original: crate::specs::Part1DecodedImageModel,
    size: crate::specs::Part1AssemblySize,
    all_tiles: Seq<crate::specs::Part1AssemblyTile>,
    header: (u32, u32, u32, u32, u32),
    region: [u32; 4],
    max_bytes: u64,
    dims_seq: Seq<(ComponentInfo, u32, u32, u32, u32, u32, u32)>,
    crops_seq: Seq<(u32, u32, u32, u32)>,
    final_planes: Seq<crate::specs::Part1AssemblyPlane>,
    decoded_comps: Seq<crate::specs::Part1DecodedComponentModel>,
    count: nat,
    bytes: u64,
)
    requires
        count <= size.4 as nat,
        original == (header.3, header.4, header.1, header.2, Seq::<crate::specs::Part1DecodedComponentModel>::empty()),
        dims_seq.len() == size.4 as nat,
        crops_seq.len() == size.4 as nat,
        final_planes.len() == size.4 as nat,
        decoded_comps == Seq::new(size.4 as nat, |c: int| (dims_seq[c].1, dims_seq[c].2, dims_seq[c].0, final_planes[c].2.get_Some_0(), final_planes[c].3)),
        forall|c: int| 0 <= c < size.4 as int ==> {
            let d = #[trigger] dims_seq[c];
            let crop = crops_seq[c];
            let area = (d.1 as nat) * (d.2 as nat);
            let init_plane: crate::specs::Part1AssemblyPlane = (
                d.1, d.2, None,
                Seq::new(area, |_i: int| 0i64),
                Seq::new(area, |_i: int| false),
            );
            crate::specs::part1_assembly_component_dimensions(size, c as u16, (0u32, 0u32), Some((region, header.0)))
                == Ok::<(ComponentInfo, u32, u32, u32, u32, u32, u32), DecodeError>(d)
                && crate::specs::part1_assembly_component_crop(size, d, true)
                    == Ok::<Option<(u32, u32, u32, u32)>, DecodeError>(Some(crop))
                && d.1 > 0 && d.2 > 0 && area <= usize::MAX
                && final_planes[c].2.is_some()
                && final_planes[c].3.len() == area
                && final_planes[c].4.len() == area
                && (forall|i: int| 0 <= i < area as int ==> final_planes[c].4[i])
                && crate::specs::part1_assembly_tiles_prefix(init_plane, all_tiles, c as u16, Some(crop), all_tiles.len())
                    == (Ok::<(), DecodeError>(()), final_planes[c])
        },
        part1_decoded_bytes_sum(decoded_comps, max_bytes, count) == Ok(bytes),
    ensures
        crate::specs::part1_assembly_components_prefix(
            original, 0, size, all_tiles, (0u32, 0u32), Some((region, header.0)), max_bytes, count,
        ) == (Ok::<(), DecodeError>(()), (header.3, header.4, header.1, header.2, decoded_comps.take(count as int)), bytes),
    decreases count,
{
    if count == 0 {
        crate::proofs::production_impl::production_assembly_components_empty(
            original, 0, size, all_tiles, (0u32, 0u32), Some((region, header.0)), max_bytes,
        );
        assert(decoded_comps.take(0) =~= Seq::empty());
    } else {
        let idx = (count - 1) as int;
        let prev_bytes = part1_decoded_bytes_sum(decoded_comps, max_bytes, idx as nat).get_Ok_0();
        lemma_multi_tile_assembly_prefix(
            original, size, all_tiles, header, region, max_bytes, dims_seq, crops_seq, final_planes, decoded_comps, idx as nat, prev_bytes,
        );
        crate::proofs::production_impl::production_assembly_components_step(
            original, 0, size, all_tiles, (0u32, 0u32), Some((region, header.0)), max_bytes, idx as nat,
        );
        assert(decoded_comps.take(idx).push(decoded_comps[idx]) =~= decoded_comps.take(count as int));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_multi_tile_assembly_full(
    size: crate::specs::Part1AssemblySize,
    all_tiles: Seq<crate::specs::Part1AssemblyTile>,
    header: (u32, u32, u32, u32, u32),
    region: [u32; 4],
    discard: u8,
    max_bytes: u64,
    dims_seq: Seq<(ComponentInfo, u32, u32, u32, u32, u32, u32)>,
    crops_seq: Seq<(u32, u32, u32, u32)>,
    final_planes: Seq<crate::specs::Part1AssemblyPlane>,
    total_bytes: u64,
)
    requires
        crate::specs::part1_assembly_selected_header(region, discard) == Ok(header),
        dims_seq.len() == size.4 as nat,
        crops_seq.len() == size.4 as nat,
        final_planes.len() == size.4 as nat,
        forall|c: int| 0 <= c < size.4 as int ==> {
            let d = #[trigger] dims_seq[c];
            let crop = crops_seq[c];
            let area = (d.1 as nat) * (d.2 as nat);
            let init_plane: crate::specs::Part1AssemblyPlane = (
                d.1, d.2, None,
                Seq::new(area, |_i: int| 0i64),
                Seq::new(area, |_i: int| false),
            );
            crate::specs::part1_assembly_component_dimensions(size, c as u16, (0u32, 0u32), Some((region, header.0)))
                == Ok::<(ComponentInfo, u32, u32, u32, u32, u32, u32), DecodeError>(d)
                && crate::specs::part1_assembly_component_crop(size, d, true)
                    == Ok::<Option<(u32, u32, u32, u32)>, DecodeError>(Some(crop))
                && d.1 > 0 && d.2 > 0 && area <= usize::MAX
                && final_planes[c].2.is_some()
                && final_planes[c].3.len() == area
                && final_planes[c].4.len() == area
                && (forall|i: int| 0 <= i < area as int ==> final_planes[c].4[i])
                && crate::specs::part1_assembly_tiles_prefix(init_plane, all_tiles, c as u16, Some(crop), all_tiles.len())
                    == (Ok::<(), DecodeError>(()), final_planes[c])
        },
        part1_decoded_bytes_sum(
            Seq::new(size.4 as nat, |c: int| (dims_seq[c].1, dims_seq[c].2, dims_seq[c].0, final_planes[c].2.get_Some_0(), final_planes[c].3)),
            max_bytes,
            size.4 as nat,
        ) == Ok(total_bytes),
    ensures
        crate::specs::part1_assemble_selected_image(size, all_tiles, region, discard, max_bytes)
            == Ok::<crate::specs::Part1DecodedImageModel, DecodeError>((
                header.3,
                header.4,
                header.1,
                header.2,
                Seq::new(size.4 as nat, |c: int| (dims_seq[c].1, dims_seq[c].2, dims_seq[c].0, final_planes[c].2.get_Some_0(), final_planes[c].3)),
            )),
{
    let decoded_comps = Seq::new(size.4 as nat, |c: int| (dims_seq[c].1, dims_seq[c].2, dims_seq[c].0, final_planes[c].2.get_Some_0(), final_planes[c].3));
    let original = (header.3, header.4, header.1, header.2, Seq::<crate::specs::Part1DecodedComponentModel>::empty());
    lemma_multi_tile_assembly_prefix(
        original, size, all_tiles, header, region, max_bytes, dims_seq, crops_seq, final_planes, decoded_comps, size.4 as nat, total_bytes,
    );
    assert(decoded_comps.take(size.4 as int) =~= decoded_comps);
}

spec fn palette_lut_entry_ok(
    palette: crate::specs::Part2PaletteModel,
    column: u8,
    e: int,
    v: i32,
) -> bool {
    let desc = palette.1[column as int];
    let val_res = crate::specs::part2_palette_value(palette, e as u16, column);
    val_res.is_ok()
        && (v as i64) == val_res.get_Ok_0()
        && if desc.signed {
            let min_v = crate::specs::part1_output_minimum(desc.precision, true);
            let max_v = crate::specs::part1_output_maximum(desc.precision, true);
            min_v <= val_res.get_Ok_0() && val_res.get_Ok_0() <= max_v
        } else {
            let max_v = ((1u64 << desc.precision) - 1) as u64;
            0 <= val_res.get_Ok_0() && (val_res.get_Ok_0() as u64) <= max_v && v >= 0i32
        }
}

#[verifier::spinoff_prover]
proof fn lemma_palette_compact_samples(
    source_samples: Seq<i32>,
    source_signed: bool,
    palette: crate::specs::Part2PaletteModel,
    column: u8,
    lut: Seq<i32>,
    out_samples: Seq<i32>,
    count: nat,
)
    requires
        count <= source_samples.len(),
        source_samples.len() <= usize::MAX,
        out_samples.len() == source_samples.len(),
        !source_signed ==> compact_samples_nonnegative(source_samples),
        (column as int) < palette.1.len(),
        lut.len() == palette.0 as nat,
        ({
            let desc = palette.1[column as int];
            compact_precision_ok(ComponentInfo {
                precision: desc.precision,
                signed: desc.signed,
                x_subsampling: 1,
                y_subsampling: 1,
                x_registration: 0,
                y_registration: 0,
            })
        }),
        forall|e: int| 0 <= e < palette.0 as int ==>
            palette_lut_entry_ok(palette, column, e, #[trigger] lut[e]),
        forall|i: int| 0 <= i < count ==> {
            0 <= #[trigger] source_samples[i] && (source_samples[i] as int) < palette.0 as int
                && out_samples[i] == lut[source_samples[i] as int]
        },
    ensures
        crate::specs::part2_palette_samples(
            compact_samples_view(source_samples, source_signed),
            palette,
            column,
            count,
        ) == Ok::<crate::specs::Part1TypedSampleSequence, DecodeError>(
            compact_samples_view(out_samples.take(count as int), palette.1[column as int].signed),
        ),
    decreases count,
{
    let src_view = compact_samples_view(source_samples, source_signed);
    let desc = palette.1[column as int];
    if count == 0 {
        crate::proofs::production_impl::production_palette_samples_empty(src_view, palette, column);
        assert(out_samples.take(0) =~= Seq::empty());
        if desc.signed {
            assert(Seq::new(0, |i: int| out_samples.take(0)[i] as i64) =~= Seq::empty());
        } else {
            assert(Seq::new(0, |i: int| out_samples.take(0)[i] as u64) =~= Seq::empty());
        }
    } else {
        let idx = (count - 1) as int;
        lemma_palette_compact_samples(source_samples, source_signed, palette, column, lut, out_samples, idx as nat);
        crate::proofs::production_impl::production_palette_samples_step(src_view, palette, column, idx as nat);
        let e = source_samples[idx] as int;
        let _ = lut[e];
        assert(crate::specs::part2_palette_source_index(src_view, idx as usize) == Ok::<u16, DecodeError>(e as u16)) by {
            match src_view {
                crate::specs::Part1TypedSampleSequence::Signed(s) => {
                    assert(s[idx] == source_samples[idx] as i64);
                }
                crate::specs::Part1TypedSampleSequence::Unsigned(u) => {
                    assert(u[idx] == source_samples[idx] as u64);
                }
            }
        }
        assert(crate::specs::part2_palette_modulus(desc.precision) == Ok::<u64, DecodeError>(1u64 << desc.precision));
        if desc.signed {
            let half = (1u64 << desc.precision) / 2;
            let p = desc.precision;
            assert(half as i64 == (1i64 << ((p - 1) as u8))) by(bit_vector)
                requires 1u8 <= p <= 31u8, half == (1u64 << p) / 2u64;
            let prev_seq = Seq::new(idx as nat, |i: int| out_samples.take(idx)[i] as i64);
            let next_seq = Seq::new(count, |i: int| out_samples.take(count as int)[i] as i64);
            assert(prev_seq.push(out_samples[idx] as i64) =~= next_seq);
        } else {
            let p = desc.precision;
            let max_u64: u64 = ((1u64 << p) - 1u64) as u64;
            assert(max_u64 < 274_877_906_944u64 && max_u64 as i64 == ((1i64 << p) - 1)) by(bit_vector)
                requires 1u8 <= p <= 30u8, max_u64 == ((1u64 << p) - 1u64) as u64;
            let prev_seq = Seq::new(idx as nat, |i: int| out_samples.take(idx)[i] as u64);
            let next_seq = Seq::new(count, |i: int| out_samples.take(count as int)[i] as u64);
            assert(prev_seq.push(out_samples[idx] as u64) =~= next_seq);
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        tile_cursor_valid(*old(cursor)),
        old(dst).len() == (old(cursor).width as nat) * (old(cursor).height as nat),
        crop[0] <= crop[2] && crop[1] <= crop[3],
        crop[2] - crop[0] == old(cursor).width && crop[3] - crop[1] == old(cursor).height,
        src.samples.len() == (src.width as nat) * (src.height as nat),
    ensures
        final(dst).len() == old(dst).len(),
        result ==> ({
            let c0 = *old(cursor);
            let c1 = *final(cursor);
            c1.width == c0.width && c1.height == c0.height
                && tile_cursor_valid(c1)
                && (*old(fraction_bits) == None || *old(fraction_bits) == Some(src.fraction_bits))
                && *final(fraction_bits) == Some(src.fraction_bits)
                && src.x as nat + src.width as nat <= u32::MAX as nat
                && src.y as nat + src.height as nat <= u32::MAX as nat
                && ({
                    let ix0 = if src.x >= crop[0] { src.x } else { crop[0] };
                    let iy0 = if src.y >= crop[1] { src.y } else { crop[1] };
                    let sx1 = (src.x + src.width) as u32;
                    let sy1 = (src.y + src.height) as u32;
                    let ix1 = if sx1 <= crop[2] { sx1 } else { crop[2] };
                    let iy1 = if sy1 <= crop[3] { sy1 } else { crop[3] };
                    if ix0 >= ix1 || iy0 >= iy1 {
                        c1 == c0 && final(dst)@ == old(dst)@
                    } else {
                        let dx = (ix0 - crop[0]) as int;
                        let dy = (iy0 - crop[1]) as int;
                        let dw = (ix1 - ix0) as int;
                        let dh = (iy1 - iy0) as int;
                        let sx = (ix0 - src.x) as int;
                        let sy = (iy0 - src.y) as int;
                        (forall|r: int, col: int| dy <= r && r < dy + dh && dx <= col && col < dx + dw ==>
                            !#[trigger] tile_cursor_visited_cell(c0, r, col))
                        && (forall|r: int, col: int| 0 <= r < c0.height && 0 <= col < c0.width ==> {
                            let inside = dy <= r && r < dy + dh && dx <= col && col < dx + dw;
                            #[trigger] tile_cursor_visited_cell(c1, r, col)
                                == (inside || tile_cursor_visited_cell(c0, r, col))
                        })
                        && (forall|idx: int| 0 <= idx < final(dst).len() ==> {
                            let r = idx / (c0.width as int);
                            let col = idx % (c0.width as int);
                            let inside = dy <= r && r < dy + dh && dx <= col && col < dx + dw;
                            if inside {
                                #[trigger] final(dst)@[idx] == src.samples@[(sy + (r - dy)) * (src.width as int) + (sx + (col - dx))]
                            } else {
                                final(dst)@[idx] == old(dst)@[idx]
                            }
                        })
                    }
                })
        }),
))]
fn scatter_tile_plane_i32(
    dst: &mut [i32],
    cursor: &mut TileGridCursor,
    fraction_bits: &mut Option<u8>,
    crop: [u32; 4],
    src: &MallatPlaneI32,
) -> bool {
    #[allow(
        clippy::collapsible_if,
        reason = "MSRV 1.88 and Verus require separate if-let bindings."
    )]
    if let Some(fb) = *fraction_bits {
        if fb != src.fraction_bits {
            return false;
        }
    }
    let Some(src_x1) = src.x.checked_add(src.width) else {
        return false;
    };
    let Some(src_y1) = src.y.checked_add(src.height) else {
        return false;
    };
    let ix0 = src.x.max(crop[0]);
    let iy0 = src.y.max(crop[1]);
    let ix1 = src_x1.min(crop[2]);
    let iy1 = src_y1.min(crop[3]);
    if ix0 >= ix1 || iy0 >= iy1 {
        *fraction_bits = Some(src.fraction_bits);
        return true;
    }
    let dx = ix0 - crop[0];
    let dy = iy0 - crop[1];
    let dw = ix1 - ix0;
    let dh = iy1 - iy0;
    if !advance_tile_cursor(cursor, dx, dy, dw, dh) {
        return false;
    }
    *fraction_bits = Some(src.fraction_bits);
    let dst_stride = cursor.width as usize;
    let src_stride = src.width as usize;
    let dw_usize = dw as usize;
    let dh_usize = dh as usize;
    let dx_usize = dx as usize;
    let dy_usize = dy as usize;
    let sx_usize = (ix0 - src.x) as usize;
    let sy_usize = (iy0 - src.y) as usize;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost orig_dst = dst@;
    }
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= dh_usize,
            dst.len() == old(dst).len(),
            orig_dst == old(dst)@,
            dst.len() == (cursor.width as nat) * (cursor.height as nat),
            cursor.width > 0 && cursor.height > 0,
            src.samples.len() == (src.width as nat) * (src.height as nat),
            dst_stride == cursor.width as usize && src_stride == src.width as usize,
            dx_usize == dx as usize && dy_usize == dy as usize,
            dw_usize == dw as usize && dh_usize == dh as usize,
            sx_usize == (ix0 - src.x) as usize && sy_usize == (iy0 - src.y) as usize,
            dx as nat + dw as nat <= cursor.width as nat && dy as nat + dh as nat <= cursor.height as nat,
            sx_usize + dw_usize <= src_stride && sy_usize + dh_usize <= src.height as usize,
            forall|idx: int| 0 <= idx < dst.len() ==> {
                let row = idx / (dst_stride as int);
                let col = idx % (dst_stride as int);
                let inside = dy_usize as int <= row && row < dy_usize as int + r as int
                    && dx_usize as int <= col && col < dx_usize as int + dw_usize as int;
                if inside {
                    #[trigger] dst@[idx] == src.samples@[(sy_usize as int + (row - dy_usize as int)) * (src_stride as int) + (sx_usize as int + (col - dx_usize as int))]
                } else {
                    dst@[idx] == orig_dst[idx]
                }
            },
        decreases dh_usize - r,
    ))]
    while r < dh_usize {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((dy_usize + r) * dst_stride + dx_usize + dw_usize <= dst.len()) by(nonlinear_arith)
                requires dy_usize + r < cursor.height as usize,
                    dx_usize + dw_usize <= dst_stride,
                    dst.len() == dst_stride * (cursor.height as usize);
            assert((sy_usize + r) * src_stride + sx_usize + dw_usize <= src.samples.len()) by(nonlinear_arith)
                requires sy_usize + r < src.height as usize,
                    sx_usize + dw_usize <= src_stride,
                    src.samples.len() == src_stride * (src.height as usize);
        }
        let dst_row = (dy_usize + r) * dst_stride + dx_usize;
        let src_row = (sy_usize + r) * src_stride + sx_usize;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost row_before = dst@;
        }
        let mut c = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= dw_usize,
                dst.len() == row_before.len(),
                dst_row + dw_usize <= dst.len(),
                src_row + dw_usize <= src.samples.len(),
                forall|j: int| 0 <= j < c ==> #[trigger] dst@[dst_row as int + j] == src.samples@[src_row as int + j],
                forall|idx: int| 0 <= idx < dst.len() && !(dst_row as int <= idx && idx < dst_row as int + c as int) ==>
                    #[trigger] dst@[idx] == row_before[idx],
            decreases dw_usize - c,
        ))]
        while c < dw_usize {
            dst[dst_row + c] = src.samples[src_row + c];
            c += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|idx: int| 0 <= idx < dst.len() implies {
                let row = idx / (dst_stride as int);
                let col = idx % (dst_stride as int);
                let inside = dy_usize as int <= row && row < dy_usize as int + (r as int + 1)
                    && dx_usize as int <= col && col < dx_usize as int + dw_usize as int;
                if inside {
                    #[trigger] dst@[idx] == src.samples@[(sy_usize as int + (row - dy_usize as int)) * (src_stride as int) + (sx_usize as int + (col - dx_usize as int))]
                } else {
                    dst@[idx] == orig_dst[idx]
                }
            } by {
                assert((dst_stride as int) * (cursor.height as int) == dst.len() as int);
                crate::specs::rowwise_coordinates(idx, dst_stride as int, cursor.height as int);
                let row = idx / (dst_stride as int);
                let col = idx % (dst_stride as int);
                assert(row * (dst_stride as int) + col == idx);
                if row == (dy_usize + r) as int && dx_usize as int <= col && col < dx_usize as int + dw_usize as int {
                    let j = col - dx_usize as int;
                    assert(dst_row as int + j == idx);
                    assert(dst@[dst_row as int + j] == src.samples@[src_row as int + j]);
                } else {
                    assert(!(dst_row as int <= idx && idx < dst_row as int + dw_usize as int)) by(nonlinear_arith)
                        requires row * (dst_stride as int) + col == idx,
                            0 <= col < dst_stride as int,
                            dst_row == (dy_usize + r) * dst_stride + dx_usize,
                            dx_usize + dw_usize <= dst_stride,
                            !(row == (dy_usize + r) as int && dx_usize as int <= col && col < dx_usize as int + dw_usize as int);
                    assert(dst@[idx] == row_before[idx]);
                }
            }
        }
        r += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures result ==> (
        discard_levels < 32
            && crate::specs::part2_collect_nonlinear_regions(
                layout,
                compact_image_value_view(*image),
                discard_levels,
            ) == Ok::<Seq<crate::specs::Part2NonlinearRegion>, DecodeError>(Seq::empty())
    ),
))]
fn check_no_nlt_and_extents(
    layout: &CodestreamLayout<'_>,
    image: &CompactImage,
    discard_levels: u8,
) -> bool {
    if discard_levels >= 32 {
        return false;
    }
    if !layout
        .info
        .part2_extensions
        .nonlinear_transforms()
        .is_empty()
    {
        return false;
    }
    let mut part = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            part <= layout.tile_parts.len(),
            forall|p: int| 0 <= p < part ==>
                codestream::tile_parts_owned_view(layout.tile_parts@)[p].part2_extensions.nonlinear.len() == 0,
        decreases layout.tile_parts.len() - part,
    ))]
    while part < layout.tile_parts.len() {
        #[cfg(verus_keep_ghost)]
        proof! { reveal(codestream::tile_part_owned_view); }
        if !layout.tile_parts[part]
            .part2_extensions
            .nonlinear_transforms()
            .is_empty()
        {
            return false;
        }
        part += 1;
    }
    let size = &layout.info.image_size;
    let Ok(tile_count) = size.tile_count() else {
        return false;
    };
    if tile_count > u64::from(u16::MAX) + 1 {
        return false;
    }
    let mut comp = 0_u16;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            comp <= size.components,
            tile_count <= u16::MAX as u64 + 1,
            crate::specs::part2_selection_tile_count(codestream::selection_geometry_view(size))
                == Ok::<u64, DecodeError>(tile_count),
            forall|c: int| 0 <= c < comp as int ==> {
                let ext = #[trigger] crate::specs::part2_nonlinear_component_extent(
                    size, compact_image_value_view(*image), c as u16,
                );
                ext.is_ok() && ext.get_Ok_0().1 <= u16::MAX as u64 + 1
            },
        decreases size.components - comp,
    ))]
    while comp < size.components {
        let Ok(info) = size.component(comp) else {
            return false;
        };
        let Ok(output) = image.component(comp) else {
            return false;
        };
        let Ok(x0) = registered_ceil_div_u32(
            image.x_origin(),
            u32::from(info.x_subsampling),
            info.x_registration,
        ) else {
            return false;
        };
        let Ok(y0) = registered_ceil_div_u32(
            image.y_origin(),
            u32::from(info.y_subsampling),
            info.y_registration,
        ) else {
            return false;
        };
        if x0.checked_add(output.width()).is_none() || y0.checked_add(output.height()).is_none() {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let comps = compact_image_components(image);
            assert(compact_image_component_views(image)[comp as int] == compact_component_view(&comps[comp as int]));
        }
        comp += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let scale = 1u32 << (discard_levels as u32);
        lemma_no_nlt_component_regions(layout, compact_image_value_view(*image), scale, 0);
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures result ==> (
        crate::specs::part1_validate_typed_output_shape(
            input_bytes,
            layout.tile_parts.len(),
            layout.info.image_size.components,
            compact_image_value_view(*image),
        ) == Ok::<(), DecodeError>(())
    ),
))]
fn validate_compact_output_shape(
    input_bytes: usize,
    layout: &CodestreamLayout<'_>,
    image: &CompactImage,
) -> bool {
    if !crate::refinement::decode_output_shape_valid(
        input_bytes,
        layout.tile_parts.len(),
        layout.info.image_size.components,
        image.components().len(),
        image.width(),
        image.height(),
    ) {
        return false;
    }
    let count = image.components().len();
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= count,
            count == compact_image_components(image).len(),
            forall|k: int| 0 <= k < c ==> {
                let comp = #[trigger] compact_image_component_views(image)[k];
                let len = match comp.samples {
                    crate::specs::Part1TypedSampleSequence::Signed(s) => s.len(),
                    crate::specs::Part1TypedSampleSequence::Unsigned(s) => s.len(),
                };
                crate::specs::part1_component_output_shape_valid(comp.width, comp.height, len as usize)
            },
        decreases count - c,
    ))]
    while c < count {
        let output = &image.components()[c];
        if !crate::refinement::component_output_shape_valid(
            output.width(),
            output.height(),
            output.samples().len(),
        ) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let comps = compact_image_components(image);
            compact_component_view_known(&comps[c as int]);
            assert(compact_image_component_views(image)[c as int] == compact_component_view(&comps[c as int]));
        }
        c += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_validate_typed_output_components(compact_image_component_views(image), 0);
    }
    true
}

#[derive(Clone, Copy)]
struct CompactComponentPlan {
    info: ComponentInfo,
    width: u32,
    height: u32,
    crop: [u32; 4],
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn compact_component_plan_valid(
    size: &ImageSize,
    region: [u32; 4],
    scale: u32,
    k: int,
    cp: CompactComponentPlan,
) -> bool {
    let d_res = crate::specs::part1_assembly_component_dimensions(
        assembly_size_view(size),
        k as u16,
        (0u32, 0u32),
        Some((region, scale)),
    );
    d_res.is_ok()
        && ({
            let d = d_res.get_Ok_0();
            let crop = (cp.crop[0], cp.crop[1], cp.crop[2], cp.crop[3]);
            crate::specs::part1_assembly_component_crop(assembly_size_view(size), d, true)
                == Ok::<Option<(u32, u32, u32, u32)>, DecodeError>(Some(crop))
                && crate::specs::part1_image_size_component(
                    codestream::image_size_component_count(size),
                    codestream::image_size_component_infos(size),
                    k as u16,
                ) == Ok::<ComponentInfo, DecodeError>(d.0)
                && compact_precision_ok(d.0)
                && cp.info == d.0
                && cp.width == d.1
                && cp.height == d.2
                && d.1 > 0
                && d.2 > 0
                && crop.2 == crop.0 + d.1
                && crop.3 == crop.1 + d.2
                && (d.1 as nat) * (d.2 as nat) <= usize::MAX
        })
}

}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        size.components > 0,
    ensures match result {
        None => true,
        Some(plans) => {
            codestream::image_size_component_count(size) == size.components
                && plans.len() == size.components as usize
                && forall|k: int| 0 <= k < plans.len() ==>
                    compact_component_plan_valid(size, region, scale, k, #[trigger] plans@[k])
        },
    },
))]
fn plan_compact_components(
    size: &ImageSize,
    region: [u32; 4],
    scale: u32,
    limits: &ResourceLimits,
) -> Option<Vec<CompactComponentPlan>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::selection_geometry_known_fields(size);
        crate::image::assembly_size_view_known(size);
    }
    let comp_count = usize::from(size.components);
    let mut comp_plans: Vec<CompactComponentPlan> =
        crate::allocation::empty_with_capacity(comp_count).ok()?;
    let mut decoded_bytes = 0_u64;
    let mut c = 0_u16;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= size.components,
            comp_count == size.components as usize,
            comp_plans.len() == c as usize,
            decoded_bytes <= crate::limits::resource_decoded_bytes_limit(limits),
            assembly_size_view(size) == (size.width, size.height, size.x_origin, size.y_origin, size.components, size.component_info@),
            c > 0 ==> codestream::image_size_component_count(size) == size.components
                && codestream::image_size_component_infos(size) == size.component_info@,
            forall|k: int| 0 <= k < c as int ==>
                compact_component_plan_valid(size, region, scale, k, #[trigger] comp_plans@[k]),
        decreases size.components - c,
    ))]
    while c < size.components {
        let dims = assembly_component_dimensions(size, c, [0, 0], Some((region, scale))).ok()?;
        let info = dims.0;
        if !compact_precision_supported(info) {
            return None;
        }
        if dims.1 == 0 || dims.2 == 0 {
            return None;
        }
        let _ = codestream::image_component_info(size, c).ok()?;
        let area = checked_area_u32(dims.1, dims.2).ok()?;
        if area == 0 {
            return None;
        }
        charge_assembly_bytes(area, &mut decoded_bytes, limits.maximum_decoded_bytes()).ok()?;
        let crop = assembly_component_crop(size, dims, true).ok()??;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_plans = comp_plans@;
        }
        comp_plans.push(CompactComponentPlan {
            info,
            width: dims.1,
            height: dims.2,
            crop: [crop.0, crop.1, crop.2, crop.3],
        });
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < c as int + 1 implies
                compact_component_plan_valid(size, region, scale, k, #[trigger] comp_plans@[k]) by {
                if k < c as int {
                    let _ = prev_plans[k];
                }
            }
        }
        c += 1;
    }
    Some(comp_plans)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(30), verus_spec(result =>
    requires
        layout.info.image_size.components > 0,
        codestream::image_size_component_count(&layout.info.image_size) == layout.info.image_size.components,
        selection.tiles.len() == 1,
        crate::specs::part1_assembly_selected_header(selection.region, selection.discard_levels) == Ok(header),
        comp_plans.len() == layout.info.image_size.components as usize,
        forall|k: int| 0 <= k < comp_plans.len() ==>
            compact_component_plan_valid(&layout.info.image_size, selection.region, header.0, k, #[trigger] comp_plans@[k]),
        optional_index_matches(codestream::tile_parts_owned_view(layout.tile_parts@), index),
    ensures match result {
        None => true,
        Some(image) => {
            let size = &layout.info.image_size;
            let init_acc = crate::specs::Part2DecodedLayoutTile { prepared: Seq::empty(), counters: (0, 0, 0), mct_work: 0 };
            let decoded_res = crate::specs::part2_selected_layout_tiles(
                size,
                codestream::tile_parts_owned_view(layout.tile_parts@),
                codestream::codestream_profile_capabilities(&layout.info.profile),
                selection.tiles@,
                selection.region,
                selection.discard_levels,
                limits,
                0,
                init_acc,
            );
            compact_image_valid(&image)
                && decoded_res.is_ok()
                && crate::specs::part2_trailer_selected_value(
                    size,
                    codestream::tile_parts_owned_view(layout.tile_parts@),
                    codestream::codestream_profile_capabilities(&layout.info.profile),
                    selection.tiles@,
                    selection.region,
                    selection.discard_levels,
                    limits,
                    0,
                    init_acc,
                    0u8,
                ) == Ok::<crate::specs::Part2TrailerReconstructed, DecodeError>((
                    decoded_res.get_Ok_0(),
                    super::pdf_trailers::TileTrailerRecoveryReport {
                        discarded_tile_trailer_bytes: 0,
                    },
                ))
                && crate::specs::part1_decoded_image_typed(
                    decoded_res.get_Ok_0(),
                    crate::limits::resource_decoded_bytes_limit(limits),
                ) == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image))
        },
    },
))]
fn try_decode_single_tile_compact(
    layout: &CodestreamLayout<'_>,
    selection: &super::ValidatedSelection,
    header: (u32, u32, u32, u32, u32),
    comp_plans: &[CompactComponentPlan],
    index: &Option<super::tile_part_index::TilePartIndex>,
    limits: &ResourceLimits,
) -> Option<CompactImage> {
    let size = &layout.info.image_size;
    let comp_count = comp_plans.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::selection_geometry_known_fields(size);
        crate::image::assembly_size_view_known(size);
    }
    let tile_index = selection.tiles[0];
    let tile_parts = collect_tile_parts_with_index(&layout.tile_parts, tile_index, index).ok()?;
    if !tile_eligible_compact(size, tile_index, &tile_parts, &layout.info.profile) {
        return None;
    }
    let metadata_res =
        prepare_tile_decode_metadata(&tile_parts, size.components, Some(selection.discard_levels));
    #[cfg(verus_keep_ghost)]
    proof! {
        if metadata_res.is_ok() {
            assert(super::tile_decode_metadata_outcome(metadata_res)
                != Err::<crate::specs::Part2TileDecodeMetadata, DecodeError>(DecodeError::AllocationFailed));
        }
    }
    let metadata = metadata_res.ok()?;
    let mut decoded_tile = try_decode_tile_i32(
        size,
        tile_index,
        &tile_parts,
        &layout.info.profile,
        Some(selection.discard_levels),
        &metadata,
        limits,
        (0, 0, 0),
    )?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost raw_tiles = mallat_planes_i32_view(decoded_tile.planes@);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|ci: int| 0 <= ci < size.components implies {
            let info_res = #[trigger] crate::specs::part1_image_size_component(
                codestream::image_size_component_count(size),
                codestream::image_size_component_infos(size),
                ci as u16,
            );
            info_res.is_ok() && compact_precision_ok(info_res.get_Ok_0())
        } by {
            let _ = comp_plans@[ci];
        }
    }
    if !finalize_tile_planes_in_place(&mut decoded_tile.planes, size, decoded_tile.standard) {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost final_planes_seq = decoded_tile.planes@;
    }
    let final_tile = decoded_tile;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost post_tiles = crate::specs::part1_prepared_standard_transform(raw_tiles, final_tile.standard).1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(final_tile.planes@ == final_planes_seq);
    }
    let mut ci = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ci <= comp_count,
            comp_count == comp_plans.len() && comp_count == final_tile.planes.len(),
            final_tile.planes@ == final_planes_seq,
            forall|k: int| 0 <= k < comp_count ==>
                finalized_tile_plane_ok(size, post_tiles, k, #[trigger] final_planes_seq[k]),
            forall|k: int| 0 <= k < ci ==> {
                let cp = comp_plans@[k];
                (#[trigger] final_tile.planes@[k]).component == k as u16
                    && final_tile.planes@[k].x == cp.crop[0] && final_tile.planes@[k].y == cp.crop[1]
                    && final_tile.planes@[k].width == cp.width && final_tile.planes@[k].height == cp.height
                    && final_tile.planes@[k].samples.len() == (cp.width as nat) * (cp.height as nat)
            },
        decreases comp_count - ci,
    ))]
    while ci < comp_count {
        let p = &final_tile.planes[ci];
        let cp = comp_plans[ci];
        if usize::from(p.component) != ci
            || p.x != cp.crop[0]
            || p.y != cp.crop[1]
            || p.width != cp.width
            || p.height != cp.height
        {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let _ = final_planes_seq[ci as int];
            let _ = comp_plans@[ci as int];
        }
        ci += 1;
    }
    let mut components: Vec<CompactComponent> =
        crate::allocation::empty_with_capacity(comp_count).ok()?;
    let mut planes_iter = final_tile.planes.into_iter();
    let mut k = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= comp_count,
            comp_count == comp_plans.len() && comp_count == post_tiles.len() && comp_count == final_planes_seq.len(),
            components.len() == k,
            vstd::std_specs::iter::IteratorSpec::remaining(&planes_iter) == final_planes_seq.skip(k as int),
            forall|j: int| 0 <= j < comp_count ==>
                compact_component_plan_valid(size, selection.region, header.0, j, #[trigger] comp_plans@[j]),
            forall|j: int| 0 <= j < comp_count ==>
                finalized_tile_plane_ok(size, post_tiles, j, #[trigger] final_planes_seq[j]),
            forall|j: int| 0 <= j < k ==> {
                let cc = #[trigger] components@[j];
                let pt = post_tiles[j];
                let cp = comp_plans@[j];
                let cv = compact_component_view(&cc);
                cv.width == cp.width && cv.height == cp.height && cv.info == cp.info
                    && compact_component_samples(&cc).len() == pt.6.len()
                    && compact_component_definitions(&cc).len() == 0
                    && forall|m: int| 0 <= m < pt.6.len() ==>
                        compact_sample_matches_i64(pt.6[m], pt.5, cp.info, #[trigger] compact_component_samples(&cc)[m])
            },
        decreases comp_count - k,
    ))]
    while k < comp_count {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev_comps = components@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(final_planes_seq.skip(k as int).len() > 0);
            assert(final_planes_seq.skip(k as int)[0] == final_planes_seq[k as int]);
            assert(final_planes_seq.skip(k as int).drop_first() =~= final_planes_seq.skip(k as int + 1));
        }
        let plane = planes_iter.next()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(plane == final_planes_seq[k as int]);
        }
        let cp = comp_plans[k];
        components.push(compact_component_from_parts(
            cp.width,
            cp.height,
            cp.info,
            plane.samples,
        ));
        #[cfg(verus_keep_ghost)]
        proof! {
            let _ = comp_plans@[k as int];
            let _ = final_planes_seq[k as int];
            assert forall|j: int| 0 <= j < k as int + 1 implies {
                let cc = #[trigger] components@[j];
                let pt = post_tiles[j];
                let cpj = comp_plans@[j];
                let cv = compact_component_view(&cc);
                cv.width == cpj.width && cv.height == cpj.height && cv.info == cpj.info
                    && compact_component_samples(&cc).len() == pt.6.len()
                    && compact_component_definitions(&cc).len() == 0
                    && forall|m: int| 0 <= m < pt.6.len() ==>
                        compact_sample_matches_i64(pt.6[m], pt.5, cpj.info, #[trigger] compact_component_samples(&cc)[m])
            } by {
                if j < k as int {
                    let _ = prev_comps[j];
                } else {
                    assert(compact_component_plan_valid(size, selection.region, header.0, k as int, comp_plans@[k as int]));
                    assert(finalized_tile_plane_ok(size, post_tiles, k as int, final_planes_seq[k as int]));
                    assert(compact_component_samples(&components@[k as int]) == final_planes_seq[k as int].samples@);
                    assert forall|m: int| 0 <= m < post_tiles[k as int].6.len() implies
                        compact_sample_matches_i64(
                            post_tiles[k as int].6[m],
                            post_tiles[k as int].5,
                            cp.info,
                            #[trigger] compact_component_samples(&components@[k as int])[m],
                        ) by {
                        assert(compact_component_samples(&components@[k as int])[m] == final_planes_seq[k as int].samples@[m]);
                    }
                }
            }
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost comps_before = components@; }
    let image = compact_image_from_components_with_origin(
        header.3, header.4, header.1, header.2, components, limits,
    )
    .ok()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(compact_image_components(&image) == comps_before);
        assert(crate::specs::part2_typed_image_admission_prefix(
            compact_components_output_view(compact_image_components(&image)),
            crate::limits::resource_decoded_bytes_limit(limits),
            comp_count as nat,
        ).is_ok());
        let dims_seq = Seq::new(comp_count as nat, |i: int| {
            let _ = comp_plans@[i];
            crate::specs::part1_assembly_component_dimensions(
                assembly_size_view(size), i as u16, (0u32, 0u32), Some((selection.region, header.0)),
            ).get_Ok_0()
        });
        let crops_seq = Seq::new(comp_count as nat, |i: int| (
            comp_plans@[i].crop[0], comp_plans@[i].crop[1], comp_plans@[i].crop[2], comp_plans@[i].crop[3],
        ));
        let decoded_comps = Seq::new(comp_count as nat, |i: int| (dims_seq[i].1, dims_seq[i].2, dims_seq[i].0, post_tiles[i].5, post_tiles[i].6));
        assert forall|i: int| 0 <= i < comp_count implies {
            let d = #[trigger] dims_seq[i];
            let cr = crops_seq[i];
            let t = post_tiles[i];
            crate::specs::part1_assembly_component_dimensions(assembly_size_view(size), i as u16, (0u32, 0u32), Some((selection.region, header.0)))
                == Ok::<(ComponentInfo, u32, u32, u32, u32, u32, u32), DecodeError>(d)
                && crate::specs::part1_assembly_component_crop(assembly_size_view(size), d, true)
                    == Ok::<Option<(u32, u32, u32, u32)>, DecodeError>(Some(cr))
                && d.1 > 0 && d.2 > 0
                && cr.2 == cr.0 + d.1 && cr.3 == cr.1 + d.2
                && t.0 == i as u16 && t.1 == cr.0 && t.2 == cr.1
                && t.3 == d.1 && t.4 == d.2
                && t.6.len() == (d.1 as nat) * (d.2 as nat)
                && t.6.len() <= usize::MAX
        } by {
            let _ = comp_plans@[i];
            let _ = final_planes_seq[i];
        }
        lemma_single_tile_bytes_sum(
            decoded_comps,
            compact_image_components(&image),
            crate::limits::resource_decoded_bytes_limit(limits),
            decoded_comps.len(),
        );
        let total_b = part1_decoded_bytes_sum(
            decoded_comps,
            crate::limits::resource_decoded_bytes_limit(limits),
            decoded_comps.len(),
        ).get_Ok_0();
        assert(decoded_comps =~= Seq::new(post_tiles.len(), |c: int| (dims_seq[c].1, dims_seq[c].2, dims_seq[c].0, post_tiles[c].5, post_tiles[c].6)));
        lemma_single_tile_full_cover_assembly(
            assembly_size_view(size),
            post_tiles,
            header,
            selection.region,
            selection.discard_levels,
            crate::limits::resource_decoded_bytes_limit(limits),
            dims_seq,
            crops_seq,
            total_b,
        );
        let decoded_img = (header.3, header.4, header.1, header.2, decoded_comps);
        assert forall|c: int| 0 <= c < decoded_img.4.len() implies {
            let dc = #[trigger] decoded_img.4[c];
            let cc = #[trigger] compact_image_components(&image)[c];
            let cview = compact_component_view(&cc);
            dc.0 == cview.width
                && dc.1 == cview.height
                && dc.2 == cview.info
                && (dc.3 == 0u8 || dc.3 == 16u8)
                && compact_precision_ok(dc.2)
                && dc.4.len() == compact_component_samples(&cc).len()
                && compact_component_definitions(&cc).len() == 0
                && forall|m: int| 0 <= m < dc.4.len() ==>
                    compact_sample_matches_i64(dc.4[m], dc.3, dc.2, #[trigger] compact_component_samples(&cc)[m])
        } by {
            let _ = comp_plans@[c];
            let _ = final_planes_seq[c];
        }
        lemma_compact_image_matches_decoded_typed(
            decoded_img,
            image,
            crate::limits::resource_decoded_bytes_limit(limits),
            total_b,
        );
        reveal_with_fuel(crate::specs::part2_selected_layout_tiles, 2);
        reveal_with_fuel(crate::specs::part2_trailer_selected_value, 2);
        assert(Seq::<crate::specs::Part1AssemblyTile>::empty() + post_tiles =~= post_tiles);
        assert(!crate::specs::part2_has_mixed_tile_fractions(post_tiles)) by {
            reveal(crate::specs::part2_has_mixed_tile_fractions);
            reveal(crate::specs::part2_component_has_fraction16);
            if crate::specs::part2_has_mixed_tile_fractions(post_tiles) {
                let i = choose|i: int| 0 <= i < post_tiles.len()
                    && post_tiles[i].5 == 0u8
                    && crate::specs::part2_component_has_fraction16(post_tiles, post_tiles[i].0);
                let j = choose|j: int| 0 <= j < post_tiles.len()
                    && post_tiles[j].0 == post_tiles[i].0
                    && post_tiles[j].5 == 16u8;
                assert(finalized_tile_plane_ok(size, post_tiles, i, final_planes_seq[i]));
                assert(finalized_tile_plane_ok(size, post_tiles, j, final_planes_seq[j]));
                assert(i == j);
            }
        };
    }
    Some(image)
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn multi_tile_comp_state_ok(
    cp: CompactComponentPlan,
    crop: (u32, u32, u32, u32),
    out_plane: Seq<i32>,
    cursor: TileGridCursor,
    fb: Option<u8>,
    init_plane: crate::specs::Part1AssemblyPlane,
    ghost_plane: crate::specs::Part1AssemblyPlane,
    tiles_so_far: Seq<crate::specs::Part1AssemblyTile>,
    component: u16,
) -> bool {
    let area = (cp.width as nat) * (cp.height as nat);
    out_plane.len() == area
        && crop == (cp.crop[0], cp.crop[1], cp.crop[2], cp.crop[3])
        && tile_cursor_valid(cursor)
        && cursor.width == cp.width && cursor.height == cp.height
        && init_plane == (cp.width, cp.height, None::<u8>, Seq::new(area, |_i: int| 0i64), Seq::new(area, |_i: int| false))
        && ghost_plane.0 == cp.width && ghost_plane.1 == cp.height
        && ghost_plane.2 == fb
        && (fb.is_some() ==> fb.get_Some_0() == 0u8 || fb.get_Some_0() == 16u8)
        && ghost_plane.3.len() == area
        && ghost_plane.4 == tile_cursor_visited_seq(cursor)
        && crate::specs::part1_assembly_tiles_prefix(
            init_plane, tiles_so_far, component, Some(crop), tiles_so_far.len(),
        ) == (Ok::<(), DecodeError>(()), ghost_plane)
        && forall|idx: int| 0 <= idx < area as int && #[trigger] ghost_plane.4[idx] ==>
            ghost_plane.2.is_some()
                && compact_sample_matches_i64(ghost_plane.3[idx], ghost_plane.2.get_Some_0(), cp.info, out_plane[idx])
}

}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(30), verus_spec(result =>
    requires
        layout.info.image_size.components > 0,
        codestream::image_size_component_count(&layout.info.image_size) == layout.info.image_size.components,
        selection.tiles.len() > 0,
        crate::specs::part1_assembly_selected_header(selection.region, selection.discard_levels) == Ok(header),
        comp_plans.len() == layout.info.image_size.components as usize,
        forall|k: int| 0 <= k < comp_plans.len() ==>
            compact_component_plan_valid(&layout.info.image_size, selection.region, header.0, k, #[trigger] comp_plans@[k]),
        optional_index_matches(codestream::tile_parts_owned_view(layout.tile_parts@), index),
    ensures match result {
        None => true,
        Some(image) => {
            let size = &layout.info.image_size;
            let init_acc = crate::specs::Part2DecodedLayoutTile { prepared: Seq::empty(), counters: (0, 0, 0), mct_work: 0 };
            let decoded_res = crate::specs::part2_selected_layout_tiles(
                size,
                codestream::tile_parts_owned_view(layout.tile_parts@),
                codestream::codestream_profile_capabilities(&layout.info.profile),
                selection.tiles@,
                selection.region,
                selection.discard_levels,
                limits,
                0,
                init_acc,
            );
            compact_image_valid(&image)
                && decoded_res.is_ok()
                && crate::specs::part2_trailer_selected_value(
                    size,
                    codestream::tile_parts_owned_view(layout.tile_parts@),
                    codestream::codestream_profile_capabilities(&layout.info.profile),
                    selection.tiles@,
                    selection.region,
                    selection.discard_levels,
                    limits,
                    0,
                    init_acc,
                    0u8,
                ) == Ok::<crate::specs::Part2TrailerReconstructed, DecodeError>((
                    decoded_res.get_Ok_0(),
                    super::pdf_trailers::TileTrailerRecoveryReport {
                        discarded_tile_trailer_bytes: 0,
                    },
                ))
                && crate::specs::part1_decoded_image_typed(
                    decoded_res.get_Ok_0(),
                    crate::limits::resource_decoded_bytes_limit(limits),
                ) == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image))
        },
    },
))]
fn try_decode_multi_tile_compact<'data>(
    layout: &CodestreamLayout<'data>,
    selection: &super::ValidatedSelection,
    header: (u32, u32, u32, u32, u32),
    comp_plans: &[CompactComponentPlan],
    index: &Option<super::tile_part_index::TilePartIndex>,
    limits: &ResourceLimits,
) -> Option<CompactImage> {
    let size = &layout.info.image_size;
    let comp_count = comp_plans.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::selection_geometry_known_fields(size);
        crate::image::assembly_size_view_known(size);
    }
    let mut out_planes: Vec<Vec<i32>> = crate::allocation::empty_with_capacity(comp_count).ok()?;
    let mut cursors: Vec<TileGridCursor> =
        crate::allocation::empty_with_capacity(comp_count).ok()?;
    let mut fbs: Vec<Option<u8>> = crate::allocation::empty_with_capacity(comp_count).ok()?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut ghost_planes = Seq::<crate::specs::Part1AssemblyPlane>::empty();
        let ghost mut init_planes = Seq::<crate::specs::Part1AssemblyPlane>::empty();
        let ghost dims_seq = Seq::new(comp_count as nat, |i: int| {
            let _ = comp_plans@[i];
            crate::specs::part1_assembly_component_dimensions(
                assembly_size_view(size), i as u16, (0u32, 0u32), Some((selection.region, header.0)),
            ).get_Ok_0()
        });
        let ghost crops_seq = Seq::new(comp_count as nat, |i: int| (
            comp_plans@[i].crop[0], comp_plans@[i].crop[1], comp_plans@[i].crop[2], comp_plans@[i].crop[3],
        ));
    }
    let mut ci = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ci <= comp_count,
            comp_count == comp_plans.len(),
            out_planes.len() == ci && cursors.len() == ci && fbs.len() == ci,
            ghost_planes.len() == ci as nat && init_planes.len() == ci as nat,
            forall|k: int| 0 <= k < comp_count ==>
                compact_component_plan_valid(size, selection.region, header.0, k, #[trigger] comp_plans@[k]),
            forall|k: int| 0 <= k < ci ==> {
                let cp = comp_plans@[k];
                let area = (cp.width as nat) * (cp.height as nat);
                tile_cursor_valid(#[trigger] cursors@[k])
                    && out_planes@[k].len() == area
                    && cursors@[k].width == cp.width && cursors@[k].height == cp.height
                    && fbs@[k] == None::<u8>
                    && init_planes[k] == (cp.width, cp.height, None::<u8>, Seq::new(area, |_i: int| 0i64), Seq::new(area, |_i: int| false))
                    && ghost_planes[k] == init_planes[k]
                    && ghost_planes[k].4 == tile_cursor_visited_seq(cursors@[k])
            },
        decreases comp_count - ci,
    ))]
    while ci < comp_count {
        #[cfg(verus_keep_ghost)]
        proof! { let _ = comp_plans@[ci as int]; }
        let cp = comp_plans[ci];
        let area = checked_area_u32(cp.width, cp.height).ok()?;
        let buf = crate::allocation::zero_i32_values(area).ok()?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev_cursors = cursors@; }
        out_planes.push(buf);
        let cur = TileGridCursor {
            width: cp.width,
            height: cp.height,
            cur_x: 0,
            cur_y: 0,
            row_h: 0,
        };
        cursors.push(cur);
        fbs.push(None);
        #[cfg(verus_keep_ghost)]
        proof! {
            let p_init: crate::specs::Part1AssemblyPlane = (
                cp.width, cp.height, None::<u8>,
                Seq::new(area as nat, |_i: int| 0i64),
                Seq::new(area as nat, |_i: int| false),
            );
            assert(p_init.4 =~= tile_cursor_visited_seq(cur));
            init_planes = init_planes.push(p_init);
            ghost_planes = ghost_planes.push(p_init);
            assert forall|k: int| 0 <= k < ci as int + 1 implies {
                let cpk = comp_plans@[k];
                let ak = (cpk.width as nat) * (cpk.height as nat);
                tile_cursor_valid(#[trigger] cursors@[k])
                    && out_planes@[k].len() == ak
                    && cursors@[k].width == cpk.width && cursors@[k].height == cpk.height
                    && fbs@[k] == None::<u8>
                    && init_planes[k] == (cpk.width, cpk.height, None::<u8>, Seq::new(ak, |_i: int| 0i64), Seq::new(ak, |_i: int| false))
                    && ghost_planes[k] == init_planes[k]
                    && ghost_planes[k].4 == tile_cursor_visited_seq(cursors@[k])
            } by {
                if k < ci as int {
                    assert(cursors@[k] == prev_cursors[k]);
                    let _ = prev_cursors[k];
                }
            }
        }
        ci += 1;
    }

    let mut tile_parts_buf: Vec<codestream::TilePartPayload<'data>> = Vec::new();
    let mut tile_scratch = CompactTileScratch::new();
    let mut counters = (0_u64, 0_u64, 0_u64);
    let mut mct_work = 0_u64;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut all_prepared = Seq::<crate::specs::Part1AssemblyTile>::empty();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < comp_count implies
            crate::specs::part1_assembly_tiles_prefix(
                init_planes[k], all_prepared, k as u16, Some(crops_seq[k]), all_prepared.len(),
            ) == (Ok::<(), DecodeError>(()), ghost_planes[k]) by {
            let _ = cursors@[k];
            crate::proofs::production_impl::production_assembly_tiles_empty(
                init_planes[k], all_prepared, k as u16, Some(crops_seq[k]),
            );
        }
    }

    let mut selected_tile = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            selected_tile <= selection.tiles.len(),
            comp_count == size.components as usize,
            codestream::image_size_component_count(size) == size.components,
            comp_plans.len() == comp_count && dims_seq.len() == comp_count && crops_seq.len() == comp_count,
            out_planes.len() == comp_count && cursors.len() == comp_count && fbs.len() == comp_count,
            ghost_planes.len() == comp_count && init_planes.len() == comp_count,
            optional_index_matches(codestream::tile_parts_owned_view(layout.tile_parts@), index),
            forall|t: int| 0 <= t < all_prepared.len() ==> #[trigger] all_prepared[t].0 < comp_count as u16,
            forall|k: int| 0 <= k < comp_count ==>
                compact_component_plan_valid(size, selection.region, header.0, k, #[trigger] comp_plans@[k]),
            forall|k: int| 0 <= k < comp_count ==>
                multi_tile_comp_state_ok(
                    comp_plans@[k],
                    crops_seq[k],
                    out_planes@[k]@,
                    #[trigger] cursors@[k],
                    fbs@[k],
                    init_planes[k],
                    ghost_planes[k],
                    all_prepared,
                    k as u16,
                ),
            crate::specs::part2_selected_layout_tiles(
                size,
                codestream::tile_parts_owned_view(layout.tile_parts@),
                codestream::codestream_profile_capabilities(&layout.info.profile),
                selection.tiles@,
                selection.region,
                selection.discard_levels,
                limits,
                0,
                crate::specs::Part2DecodedLayoutTile { prepared: Seq::empty(), counters: (0, 0, 0), mct_work: 0 },
            ) == crate::specs::part2_selected_layout_tiles(
                size,
                codestream::tile_parts_owned_view(layout.tile_parts@),
                codestream::codestream_profile_capabilities(&layout.info.profile),
                selection.tiles@,
                selection.region,
                selection.discard_levels,
                limits,
                selected_tile as nat,
                crate::specs::Part2DecodedLayoutTile { prepared: all_prepared, counters, mct_work },
            ),
            crate::specs::part2_trailer_selected_value(
                size,
                codestream::tile_parts_owned_view(layout.tile_parts@),
                codestream::codestream_profile_capabilities(&layout.info.profile),
                selection.tiles@,
                selection.region,
                selection.discard_levels,
                limits,
                0,
                crate::specs::Part2DecodedLayoutTile { prepared: Seq::empty(), counters: (0, 0, 0), mct_work: 0 },
                0u8,
            ) == crate::specs::part2_trailer_selected_value(
                size,
                codestream::tile_parts_owned_view(layout.tile_parts@),
                codestream::codestream_profile_capabilities(&layout.info.profile),
                selection.tiles@,
                selection.region,
                selection.discard_levels,
                limits,
                selected_tile as nat,
                crate::specs::Part2DecodedLayoutTile { prepared: all_prepared, counters, mct_work },
                0u8,
            ),
        decreases selection.tiles.len() - selected_tile,
    ))]
    while selected_tile < selection.tiles.len() {
        #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
        if crate::deadline::checkpoint().is_err() {
            return None;
        }
        let tile_index = selection.tiles[selected_tile];
        collect_tile_parts_with_index_into(
            &layout.tile_parts,
            tile_index,
            index,
            &mut tile_parts_buf,
        )
        .ok()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|ci: int| 0 <= ci < size.components implies {
                let info_res = #[trigger] crate::specs::part1_image_size_component(
                    codestream::image_size_component_count(size),
                    codestream::image_size_component_infos(size),
                    ci as u16,
                );
                info_res.is_ok() && compact_precision_ok(info_res.get_Ok_0())
            } by {
                let _ = comp_plans@[ci];
            }
        }
        let (final_planes, next_counters, next_work) = try_decode_one_tile_compact(
            size,
            tile_index,
            &tile_parts_buf,
            &layout.info.profile,
            selection.discard_levels,
            &mut tile_scratch,
            limits,
            counters,
            mct_work,
        )?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost final_planes_seq = final_planes@;
            let ghost tile_res = crate::specs::part2_decode_tile_parts_owned(
                size,
                tile_index,
                codestream::tile_parts_owned_view(tile_parts_buf@),
                codestream::codestream_profile_capabilities(&layout.info.profile),
                Some(selection.discard_levels),
                limits,
                Seq::empty(),
                counters,
                mct_work,
            ).get_Ok_0();
            let ghost post_tiles = tile_res.prepared;
            let ghost prev_prepared = all_prepared;
            let ghost next_prepared = all_prepared + post_tiles;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_decode_tile_prepend_and_trailer(
                size,
                tile_index,
                codestream::tile_parts_owned_view(tile_parts_buf@),
                codestream::codestream_profile_capabilities(&layout.info.profile),
                selection.discard_levels,
                limits,
                all_prepared,
                counters,
                mct_work,
                tile_res,
            );
            assert forall|j: int| 0 <= j < comp_count implies
                post_tiles[j].0 == j as u16
                    && finalized_tile_plane_ok(size, post_tiles, j, #[trigger] final_planes_seq[j]) by {
                assert(final_planes_seq[j] == final_planes@[j]);
            }
        }
        let mut comp_i = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                comp_i <= comp_count,
                comp_count == size.components as usize,
                comp_count == comp_plans.len() && comp_count == final_planes.len() && comp_count == post_tiles.len(),
                final_planes@ == final_planes_seq,
                out_planes.len() == comp_count && cursors.len() == comp_count && fbs.len() == comp_count,
                ghost_planes.len() == comp_count && init_planes.len() == comp_count && crops_seq.len() == comp_count,
                next_prepared == prev_prepared + post_tiles,
                forall|j: int| 0 <= j < comp_count ==>
                    post_tiles[j].0 == j as u16
                        && finalized_tile_plane_ok(size, post_tiles, j, #[trigger] final_planes_seq[j]),
                forall|k: int| 0 <= k < comp_count ==>
                    compact_component_plan_valid(size, selection.region, header.0, k, #[trigger] comp_plans@[k]),
                forall|k: int| 0 <= k < comp_count ==>
                    multi_tile_comp_state_ok(
                        comp_plans@[k],
                        crops_seq[k],
                        out_planes@[k]@,
                        #[trigger] cursors@[k],
                        fbs@[k],
                        init_planes[k],
                        ghost_planes[k],
                        if k < comp_i { next_prepared } else { prev_prepared },
                        k as u16,
                    ),
            decreases comp_count - comp_i,
        ))]
        while comp_i < comp_count {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev_out_planes = out_planes@;
                let ghost prev_cursors = cursors@;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(compact_component_plan_valid(size, selection.region, header.0, comp_i as int, comp_plans@[comp_i as int]));
                assert(multi_tile_comp_state_ok(
                    comp_plans@[comp_i as int], crops_seq[comp_i as int], out_planes@[comp_i as int]@,
                    cursors@[comp_i as int], fbs@[comp_i as int], init_planes[comp_i as int],
                    ghost_planes[comp_i as int], prev_prepared, comp_i as u16,
                ));
                assert(finalized_tile_plane_ok(size, post_tiles, comp_i as int, final_planes_seq[comp_i as int]));
            }
            let cp = comp_plans[comp_i];
            let mut dst_vec = Vec::new();
            core::mem::swap(&mut out_planes[comp_i], &mut dst_vec);
            let mut cur = cursors[comp_i];
            let mut fb = fbs[comp_i];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost old_dst_seq = dst_vec@;
                let ghost old_cur = cur;
                let ghost old_fb = fb;
                let ghost old_gp = ghost_planes[comp_i as int];
            }
            let ok = scatter_tile_plane_i32(
                &mut dst_vec,
                &mut cur,
                &mut fb,
                cp.crop,
                &final_planes[comp_i],
            );
            core::mem::swap(&mut out_planes[comp_i], &mut dst_vec);
            if !ok {
                return None;
            }
            cursors[comp_i] = cur;
            fbs[comp_i] = fb;
            #[cfg(verus_keep_ghost)]
            proof! {
                let src_p = final_planes@[comp_i as int];
                let gt = post_tiles[comp_i as int];
                assert(old_dst_seq == prev_out_planes[comp_i as int]@);
                assert forall|idx: int| 0 <= idx < old_dst_seq.len() && #[trigger] old_gp.4[idx] implies
                    old_gp.2.is_some()
                        && compact_sample_matches_i64(old_gp.3[idx], old_gp.2.get_Some_0(), cp.info, old_dst_seq[idx]) by {
                    assert(old_dst_seq[idx] == prev_out_planes[comp_i as int]@[idx]);
                }
                lemma_scatter_matches_assembly_step(
                    old_gp,
                    gt,
                    old_cur,
                    cur,
                    old_dst_seq,
                    out_planes@[comp_i as int]@,
                    old_fb,
                    fb,
                    cp.crop,
                    comp_i as u16,
                    cp.info,
                    src_p.x,
                    src_p.y,
                    src_p.width,
                    src_p.height,
                    src_p.fraction_bits,
                    src_p.samples@,
                );
                let step = crate::specs::part1_assembly_tile_step(
                    old_gp, gt, comp_i as u16, Some(crops_seq[comp_i as int]),
                );
                assert forall|j: int| 0 <= j < post_tiles.len() implies post_tiles[j].0 == j as u16 by {
                    assert(finalized_tile_plane_ok(size, post_tiles, j, final_planes_seq[j]));
                }
                lemma_assembly_tiles_append_batch(
                    init_planes[comp_i as int],
                    prev_prepared,
                    post_tiles,
                    old_gp,
                    step.1,
                    comp_i as u16,
                    Some(crops_seq[comp_i as int]),
                    post_tiles.len(),
                );
                ghost_planes = ghost_planes.update(comp_i as int, step.1);
                assert forall|k: int| 0 <= k < comp_count && k != comp_i as int implies
                    #[trigger] cursors@[k] == prev_cursors[k] && out_planes@[k] == prev_out_planes[k] by {
                    let _ = prev_cursors[k];
                }
            }
            comp_i += 1;
        }
        recycle_tile_planes(&mut tile_scratch, final_planes);
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::part2_selected_layout_tiles, 1);
            reveal_with_fuel(crate::specs::part2_trailer_selected_value, 1);
            assert forall|t: int| 0 <= t < next_prepared.len() implies #[trigger] next_prepared[t].0 < comp_count as u16 by {
                if t < all_prepared.len() {
                    assert(next_prepared[t] == all_prepared[t]);
                } else {
                    let j = t - all_prepared.len();
                    assert(next_prepared[t] == post_tiles[j]);
                    assert(finalized_tile_plane_ok(size, post_tiles, j, final_planes_seq[j]));
                }
            };
            all_prepared = next_prepared;
        }
        counters = next_counters;
        mct_work = next_work;
        selected_tile += 1;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < comp_count implies tile_cursor_valid(#[trigger] cursors@[j]) by {
            let _ = cursors@[j];
        }
    }
    let mut k = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= comp_count,
            comp_count == cursors.len() && comp_count == fbs.len() && comp_count == out_planes.len(),
            forall|j: int| 0 <= j < comp_count ==> tile_cursor_valid(#[trigger] cursors@[j]),
            forall|j: int| 0 <= j < k ==> tile_cursor_complete(#[trigger] cursors@[j]) && fbs@[j].is_some(),
        decreases comp_count - k,
    ))]
    while k < comp_count {
        let cur = cursors[k];
        if cur.cur_x != cur.width || cur.cur_y + cur.row_h != cur.height || fbs[k].is_none() {
            return None;
        }
        k += 1;
    }

    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost final_out_planes = out_planes@; }
    let mut components: Vec<CompactComponent> =
        crate::allocation::empty_with_capacity(comp_count).ok()?;
    let mut planes_iter = out_planes.into_iter();
    let mut ci = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ci <= comp_count,
            comp_count == comp_plans.len() && comp_count == ghost_planes.len() && comp_count == final_out_planes.len(),
            comp_count == cursors.len() && comp_count == fbs.len() && comp_count == init_planes.len() && comp_count == crops_seq.len(),
            components.len() == ci,
            vstd::std_specs::iter::IteratorSpec::remaining(&planes_iter) == final_out_planes.skip(ci as int),
            forall|j: int| 0 <= j < comp_count ==>
                multi_tile_comp_state_ok(
                    comp_plans@[j],
                    crops_seq[j],
                    final_out_planes[j]@,
                    #[trigger] cursors@[j],
                    fbs@[j],
                    init_planes[j],
                    ghost_planes[j],
                    all_prepared,
                    j as u16,
                ) && tile_cursor_complete(cursors@[j]) && fbs@[j].is_some(),
            forall|j: int| 0 <= j < ci ==> {
                let cc = #[trigger] components@[j];
                let gp = ghost_planes[j];
                let cp = comp_plans@[j];
                let cv = compact_component_view(&cc);
                cv.width == cp.width && cv.height == cp.height && cv.info == cp.info
                    && gp.2.is_some()
                    && (gp.2.get_Some_0() == 0u8 || gp.2.get_Some_0() == 16u8)
                    && compact_component_samples(&cc).len() == gp.3.len()
                    && compact_component_definitions(&cc).len() == 0
                    && forall|m: int| 0 <= m < gp.3.len() ==>
                        compact_sample_matches_i64(gp.3[m], gp.2.get_Some_0(), cp.info, #[trigger] compact_component_samples(&cc)[m])
            },
        decreases comp_count - ci,
    ))]
    while ci < comp_count {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev_comps = components@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(multi_tile_comp_state_ok(
                comp_plans@[ci as int], crops_seq[ci as int], final_out_planes[ci as int]@,
                cursors@[ci as int], fbs@[ci as int], init_planes[ci as int],
                ghost_planes[ci as int], all_prepared, ci as u16,
            ));
            assert(final_out_planes.skip(ci as int).len() > 0);
            assert(final_out_planes.skip(ci as int)[0] == final_out_planes[ci as int]);
            assert(final_out_planes.skip(ci as int).drop_first() =~= final_out_planes.skip(ci as int + 1));
        }
        let samples = planes_iter.next()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(samples == final_out_planes[ci as int]);
        }
        let cp = comp_plans[ci];
        #[cfg(verus_keep_ghost)]
        proof! {
            let cur = cursors@[ci as int];
            assert(cur.width > 0 && cur.height > 0 && samples.len() == (cur.width as nat) * (cur.height as nat));
            assert forall|idx: int| 0 <= idx < samples.len() implies ghost_planes[ci as int].4[idx] by {
                crate::specs::rowwise_coordinates(idx, cur.width as int, cur.height as int);
            }
        }
        components.push(compact_component_from_parts(
            cp.width, cp.height, cp.info, samples,
        ));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < ci as int + 1 implies {
                let cc = #[trigger] components@[j];
                let gp = ghost_planes[j];
                let cpj = comp_plans@[j];
                let cv = compact_component_view(&cc);
                cv.width == cpj.width && cv.height == cpj.height && cv.info == cpj.info
                    && gp.2.is_some()
                    && (gp.2.get_Some_0() == 0u8 || gp.2.get_Some_0() == 16u8)
                    && compact_component_samples(&cc).len() == gp.3.len()
                    && compact_component_definitions(&cc).len() == 0
                    && forall|m: int| 0 <= m < gp.3.len() ==>
                        compact_sample_matches_i64(gp.3[m], gp.2.get_Some_0(), cpj.info, #[trigger] compact_component_samples(&cc)[m])
            } by {
                if j < ci as int {
                    let _ = prev_comps[j];
                } else {
                    assert(compact_component_samples(&components@[ci as int]) == final_out_planes[ci as int]@);
                    assert forall|m: int| 0 <= m < ghost_planes[ci as int].3.len() implies
                        compact_sample_matches_i64(
                            ghost_planes[ci as int].3[m],
                            ghost_planes[ci as int].2.get_Some_0(),
                            cp.info,
                            #[trigger] compact_component_samples(&components@[ci as int])[m],
                        ) by {
                        assert(compact_component_samples(&components@[ci as int])[m] == final_out_planes[ci as int]@[m]);
                        assert(ghost_planes[ci as int].4[m]);
                    }
                }
            }
        }
        ci += 1;
    }

    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost comps_before = components@; }
    let image = compact_image_from_components_with_origin(
        header.3, header.4, header.1, header.2, components, limits,
    )
    .ok()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(compact_image_components(&image) == comps_before);
        assert(crate::specs::part2_typed_image_admission_prefix(
            compact_components_output_view(compact_image_components(&image)),
            crate::limits::resource_decoded_bytes_limit(limits),
            comp_count as nat,
        ).is_ok());
        let decoded_comps = Seq::new(comp_count as nat, |i: int| (dims_seq[i].1, dims_seq[i].2, dims_seq[i].0, ghost_planes[i].2.get_Some_0(), ghost_planes[i].3));
        assert forall|c: int| 0 <= c < comp_count implies {
            let d = #[trigger] dims_seq[c];
            let cr = crops_seq[c];
            let area = (d.1 as nat) * (d.2 as nat);
            let init_p: crate::specs::Part1AssemblyPlane = (
                d.1, d.2, None,
                Seq::new(area, |_i: int| 0i64),
                Seq::new(area, |_i: int| false),
            );
            crate::specs::part1_assembly_component_dimensions(assembly_size_view(size), c as u16, (0u32, 0u32), Some((selection.region, header.0)))
                == Ok::<(ComponentInfo, u32, u32, u32, u32, u32, u32), DecodeError>(d)
                && crate::specs::part1_assembly_component_crop(assembly_size_view(size), d, true)
                    == Ok::<Option<(u32, u32, u32, u32)>, DecodeError>(Some(cr))
                && d.1 > 0 && d.2 > 0 && area <= usize::MAX
                && ghost_planes[c].2.is_some()
                && ghost_planes[c].3.len() == area
                && ghost_planes[c].4.len() == area
                && (forall|idx: int| 0 <= idx < area as int ==> ghost_planes[c].4[idx])
                && crate::specs::part1_assembly_tiles_prefix(init_p, all_prepared, c as u16, Some(cr), all_prepared.len())
                    == (Ok::<(), DecodeError>(()), ghost_planes[c])
        } by {
            let _ = comp_plans@[c];
            let _ = final_out_planes[c];
            let cur = cursors@[c];
            assert forall|idx: int| 0 <= idx < (dims_seq[c].1 as nat) * (dims_seq[c].2 as nat) implies
                ghost_planes[c].4[idx] by {
                crate::specs::rowwise_coordinates(idx, cur.width as int, cur.height as int);
            }
        }
        lemma_single_tile_bytes_sum(
            decoded_comps,
            compact_image_components(&image),
            crate::limits::resource_decoded_bytes_limit(limits),
            decoded_comps.len(),
        );
        let total_b = part1_decoded_bytes_sum(
            decoded_comps,
            crate::limits::resource_decoded_bytes_limit(limits),
            decoded_comps.len(),
        ).get_Ok_0();
        lemma_multi_tile_assembly_full(
            assembly_size_view(size),
            all_prepared,
            header,
            selection.region,
            selection.discard_levels,
            crate::limits::resource_decoded_bytes_limit(limits),
            dims_seq,
            crops_seq,
            ghost_planes,
            total_b,
        );
        let decoded_img = (header.3, header.4, header.1, header.2, decoded_comps);
        assert forall|c: int| 0 <= c < decoded_img.4.len() implies {
            let dc = #[trigger] decoded_img.4[c];
            let cc = #[trigger] compact_image_components(&image)[c];
            let cview = compact_component_view(&cc);
            dc.0 == cview.width
                && dc.1 == cview.height
                && dc.2 == cview.info
                && (dc.3 == 0u8 || dc.3 == 16u8)
                && compact_precision_ok(dc.2)
                && dc.4.len() == compact_component_samples(&cc).len()
                && compact_component_definitions(&cc).len() == 0
                && forall|m: int| 0 <= m < dc.4.len() ==>
                    compact_sample_matches_i64(dc.4[m], dc.3, dc.2, #[trigger] compact_component_samples(&cc)[m])
        } by {
            let _ = comp_plans@[c];
            let _ = final_out_planes[c];
        }
        lemma_compact_image_matches_decoded_typed(
            decoded_img,
            image,
            crate::limits::resource_decoded_bytes_limit(limits),
            total_b,
        );
        reveal_with_fuel(crate::specs::part2_selected_layout_tiles, 1);
        reveal_with_fuel(crate::specs::part2_trailer_selected_value, 1);
        assert(!crate::specs::part2_has_mixed_tile_fractions(all_prepared)) by {
            reveal(crate::specs::part2_has_mixed_tile_fractions);
            reveal(crate::specs::part2_component_has_fraction16);
            if crate::specs::part2_has_mixed_tile_fractions(all_prepared) {
                let i = choose|i: int| 0 <= i < all_prepared.len()
                    && all_prepared[i].5 == 0u8
                    && crate::specs::part2_component_has_fraction16(all_prepared, all_prepared[i].0);
                let j = choose|j: int| 0 <= j < all_prepared.len()
                    && all_prepared[j].0 == all_prepared[i].0
                    && all_prepared[j].5 == 16u8;
                let c = all_prepared[i].0 as int;
                assert(0 <= c < comp_count);
                let d = dims_seq[c];
                let cr = crops_seq[c];
                let area = (d.1 as nat) * (d.2 as nat);
                let init_p: crate::specs::Part1AssemblyPlane = (
                    d.1, d.2, None,
                    Seq::new(area, |_idx: int| 0i64),
                    Seq::new(area, |_idx: int| false),
                );
                crate::specs::part1_assembly_tiles_prefix_uniform_fraction(
                    init_p, all_prepared, c as u16, Some(cr), all_prepared.len(),
                );
                assert(Some(all_prepared[i].5) == ghost_planes[c].2);
                assert(Some(all_prepared[j].5) == ghost_planes[c].2);
            }
        };
    }
    Some(image)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures match result {
        None => true,
        Some(image) => {
            let source = codestream::decoder_layout_input_view(layout);
            let sel = crate::options::decode_selection_view(requested);
            let decoded_img = crate::specs::part2_decode_layout_selected(layout, requested, limits);
            compact_image_valid(&image)
                && decoded_img.is_ok()
                && crate::specs::part2_trailer_layout_value(source, sel, limits)
                    == Ok::<crate::specs::Part2TrailerReconstructed, DecodeError>((
                        decoded_img.get_Ok_0(),
                        super::pdf_trailers::TileTrailerRecoveryReport {
                            discarded_tile_trailer_bytes: 0,
                        },
                    ))
                && crate::specs::part2_typed_layout(layout, decoded_img.get_Ok_0(), sel.2, limits)
                    == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image))
                && crate::specs::part1_validate_typed_output_shape(
                    input_bytes,
                    layout.tile_parts.len(),
                    layout.info.image_size.components,
                    compact_image_value_view(image),
                ) == Ok::<(), DecodeError>(())
                && crate::specs::part2_decode_typed_layout(input_bytes, layout, limits, Some(requested))
                    == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image))
        },
    },
))]
fn try_decode_layout_compact(
    input_bytes: usize,
    layout: &CodestreamLayout<'_>,
    requested: &DecodeSelection,
    limits: &ResourceLimits,
) -> Option<CompactImage> {
    if crate::allocation::refusal_active() {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::decoder_layout_input_fields(layout);
        super::decoder_execution_inputs_known(layout);
        codestream::selection_geometry_known_fields(&layout.info.image_size);
        crate::image::assembly_size_view_known(&layout.info.image_size);
    }
    validate_part2_execution(layout).ok()?;
    let sel_res = validate_selection(&layout.info.image_size, requested);
    #[cfg(verus_keep_ghost)]
    proof! {
        if sel_res.is_ok() {
            assert(super::validated_selection_outcome(sel_res)
                != Err::<crate::specs::Part2ValidatedSelection, DecodeError>(DecodeError::AllocationFailed));
        }
    }
    let selection = sel_res.ok()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::validated_selection_view);
        reveal(super::validated_selection_outcome);
        assert([selection.region@[0], selection.region@[1], selection.region@[2], selection.region@[3]] == selection.region);
        crate::specs::part2_index_selection_slots(
            codestream::selection_geometry_view(&layout.info.image_size),
            crate::options::decode_selection_view(requested),
        );
    }
    let size = &layout.info.image_size;
    if selection.tiles.is_empty()
        || size.components == 0
        || selection.discard_levels != requested.discard_levels()
    {
        return None;
    }
    let header = assembly_selected_header(selection.region, selection.discard_levels).ok()?;
    let comp_plans = plan_compact_components(size, selection.region, header.0, limits)?;
    let slots = tile_index_slots(size);
    let index = prepare_tile_part_index(&layout.tile_parts, slots, selection.tiles.len()).ok()?;
    let image = if selection.tiles.len() == 1 {
        match try_decode_single_tile_compact(
            layout,
            &selection,
            header,
            &comp_plans,
            &index,
            limits,
        ) {
            Some(img) => img,
            None => try_decode_multi_tile_compact(
                layout,
                &selection,
                header,
                &comp_plans,
                &index,
                limits,
            )?,
        }
    } else {
        try_decode_multi_tile_compact(layout, &selection, header, &comp_plans, &index, limits)?
    };
    if !check_no_nlt_and_extents(layout, &image, selection.discard_levels)
        || !validate_compact_output_shape(input_bytes, layout, &image)
    {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::layout_accumulation_view);
        reveal(crate::specs::part2_typed_layout);
        reveal(crate::specs::part2_decode_typed_layout);
        reveal(crate::specs::part2_decode_layout_selected);
        let source = codestream::decoder_layout_input_view(layout);
        let sel = crate::options::decode_selection_view(requested);
        assert(source.size == layout.info.image_size);
        assert(selection.region@.len() == 4);
        assert(crate::specs::part2_validate_selection(codestream::selection_geometry_view(&source.size), sel)
            == Ok::<crate::specs::Part2ValidatedSelection, DecodeError>((selection.tiles@, selection.region@, selection.discard_levels)));
        assert(selection.discard_levels == sel.2);
        let decoded_img = crate::specs::part2_decode_layout_selected(layout, requested, limits);
        assert(decoded_img.is_ok());
        assert(crate::specs::part2_trailer_layout_value(source, sel, limits)
            == Ok::<crate::specs::Part2TrailerReconstructed, DecodeError>((
                decoded_img.get_Ok_0(),
                super::pdf_trailers::TileTrailerRecoveryReport {
                    discarded_tile_trailer_bytes: 0,
                },
            )));
        assert(crate::specs::part2_typed_layout(layout, decoded_img.get_Ok_0(), sel.2, limits)
            == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image)));
        assert(crate::specs::part2_decode_typed_layout(input_bytes, layout, limits, Some(requested))
            == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image)));
    }
    Some(image)
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn lemma_single_tile_bytes_sum(
    decoded_comps: Seq<crate::specs::Part1DecodedComponentModel>,
    compact_comps: Seq<CompactComponent>,
    max_bytes: u64,
    count: nat,
)
    requires
        count <= decoded_comps.len(),
        decoded_comps.len() == compact_comps.len(),
        forall|c: int| 0 <= c < decoded_comps.len() ==>
            decoded_comps[c].4.len() == compact_component_samples(&compact_comps[c]).len(),
        crate::specs::part2_typed_image_admission_prefix(
            compact_components_output_view(compact_comps),
            max_bytes,
            count,
        ).is_ok(),
    ensures
        part1_decoded_bytes_sum(decoded_comps, max_bytes, count)
            == crate::specs::part2_typed_image_admission_prefix(
                compact_components_output_view(compact_comps),
                max_bytes,
                count,
            ),
    decreases count,
{
    if count == 0 {
        crate::proofs::production_impl::production_typed_image_admission_empty(
            compact_components_output_view(compact_comps), max_bytes,
        );
    } else {
        let idx = (count - 1) as int;
        crate::proofs::production_impl::production_typed_image_admission_step(
            compact_components_output_view(compact_comps), max_bytes, idx as nat,
        );
        lemma_single_tile_bytes_sum(decoded_comps, compact_comps, max_bytes, idx as nat);
        let prev = crate::specs::part2_typed_image_admission_prefix(
            compact_components_output_view(compact_comps), max_bytes, idx as nat,
        ).get_Ok_0();
        let c_out = compact_components_output_view(compact_comps)[idx];
        compact_component_view_known(&compact_comps[idx]);
        assert(crate::specs::part2_typed_sample_count(c_out.0.samples) == decoded_comps[idx].4.len());
        let step = crate::specs::part1_accumulate_decoded_bytes(decoded_comps[idx].4.len(), prev, max_bytes);
        assert(step.0.is_ok() && Ok::<u64, DecodeError>(step.1)
            == crate::specs::part2_typed_image_admit_component(c_out, prev, max_bytes));
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        compact_component_valid(source),
    ensures match result {
        None => true,
        Some(copied) => compact_component_valid(&copied)
            && Ok::<crate::specs::Part2TypedComponentOutput, DecodeError>(compact_component_output_view(&copied))
                == crate::specs::part2_typed_component_copy(compact_component_output_view(source)),
    },
))]
fn copy_compact_component(source: &CompactComponent) -> Option<CompactComponent> {
    let src = source.samples();
    let mut copied_samples = if src.is_empty() {
        Vec::new()
    } else {
        crate::allocation::empty_with_capacity(src.len()).ok()?
    };
    copied_samples.extend_from_slice(src);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < src.len() implies copied_samples@[i] == src@[i] by {
            assert(vstd::pervasive::cloned::<i32>(src@[i], copied_samples@[i]));
        }
        assert(copied_samples@ =~= src@);
    }
    let mut copied = compact_component_from_parts(
        source.width(),
        source.height(),
        source.info(),
        copied_samples,
    );
    copied.try_copy_channel_definitions(source).ok()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        compact_component_view_known(source);
        compact_component_view_known(&copied);
        assert(compact_component_view(&copied) == compact_component_view(source));
        assert(compact_component_output_view(&copied) == compact_component_output_view(source));
    }
    Some(copied)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        compact_component_valid(source),
    ensures match result {
        None => true,
        Some(mapped) => compact_component_valid(&mapped)
            && Ok::<crate::specs::Part2TypedComponentOutput, DecodeError>(compact_component_output_view(&mapped))
                == crate::specs::part2_palette_component(
                    compact_component_view(source),
                    jp2::palette_view(palette),
                    column,
                ),
    },
))]
fn map_palette_component_compact(
    source: &CompactComponent,
    palette: &jp2::Palette,
    column: u8,
) -> Option<CompactComponent> {
    let descriptor = palette.columns().get(usize::from(column))?;
    let precision = descriptor.precision;
    let out_info = ComponentInfo {
        precision,
        signed: descriptor.signed,
        ..source.info()
    };
    if !compact_precision_supported(out_info) {
        return None;
    }
    let entries = usize::from(palette.entries());
    let mut lut: Vec<i32> = if entries == 0 {
        Vec::new()
    } else {
        crate::allocation::empty_with_capacity(entries).ok()?
    };
    let shift = u32::from(precision - 1);
    let (min_v, max_v) = if descriptor.signed {
        let half = 1_i64 << shift;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(1i64 <= half && half <= 1_073_741_824i64) by(bit_vector)
                requires 1u8 <= precision <= 31u8, shift == (precision - 1) as u32, half == (1i64 << shift);
            assert(half == (1i64 << ((precision - 1) as u8))) by(bit_vector)
                requires 1u8 <= precision <= 31u8, shift == (precision - 1) as u32, half == (1i64 << shift);
        }
        (-half, half - 1)
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(1u64 <= (1u64 << (precision as u32)) && (1u64 << (precision as u32)) <= 1_073_741_824u64) by(bit_vector)
                requires 1u8 <= precision <= 30u8;
        }
        let max_u64 = (1_u64 << u32::from(precision)) - 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(1u64 <= max_u64 && max_u64 <= 1_073_741_823u64) by(bit_vector)
                requires 1u8 <= precision <= 30u8, max_u64 == ((1u64 << (precision as u32)) - 1u64);
            assert(max_u64 == ((1u64 << precision) - 1u64)) by(bit_vector)
                requires 1u8 <= precision <= 30u8, max_u64 == ((1u64 << (precision as u32)) - 1u64);
        }
        (0_i64, max_u64 as i64)
    };
    let mut entry = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            entry <= entries,
            entries == jp2::palette_view(palette).0 as usize,
            lut.len() == entry,
            (column as int) < jp2::palette_view(palette).1.len(),
            *descriptor == jp2::palette_view(palette).1[column as int],
            precision == descriptor.precision,
            compact_precision_ok(out_info),
            out_info.precision == descriptor.precision && out_info.signed == descriptor.signed,
            descriptor.signed ==> min_v == crate::specs::part1_output_minimum(precision, true)
                && max_v == crate::specs::part1_output_maximum(precision, true)
                && -1_073_741_824i64 <= min_v && max_v <= 1_073_741_823i64,
            !descriptor.signed ==> min_v == 0i64 && max_v == ((1u64 << precision) - 1u64) as i64
                && 1i64 <= max_v <= 1_073_741_823i64,
            forall|e: int| 0 <= e < entry ==>
                palette_lut_entry_ok(jp2::palette_view(palette), column, e, #[trigger] lut@[e]),
        decreases entries - entry,
    ))]
    while entry < entries {
        let val = palette.value(entry as u16, column).ok()?;
        if val < min_v || val > max_v {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev_lut = lut@; }
        lut.push(val as i32);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((val as i32) as i64 == val);
            if !descriptor.signed {
                assert((val as i32) >= 0i32);
                assert((val as u64) <= ((1u64 << precision) - 1) as u64);
            }
            assert(palette_lut_entry_ok(jp2::palette_view(palette), column, entry as int, lut@[entry as int]));
            assert forall|e: int| 0 <= e < entry as int + 1 implies
                palette_lut_entry_ok(jp2::palette_view(palette), column, e, #[trigger] lut@[e]) by {
                if e < entry as int {
                    let _ = prev_lut[e];
                    assert(lut@[e] == prev_lut[e]);
                }
            }
        }
        entry += 1;
    }

    let src = source.samples();
    let sample_count = src.len();
    let mut out_samples: Vec<i32> = if sample_count == 0 {
        Vec::new()
    } else {
        crate::allocation::empty_with_capacity(sample_count).ok()?
    };
    let mut si = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            si <= sample_count,
            sample_count == src.len(),
            out_samples.len() == si,
            lut.len() == entries,
            entries == jp2::palette_view(palette).0 as usize,
            forall|i: int| 0 <= i < si ==> {
                0 <= #[trigger] src@[i] && (src@[i] as int) < entries as int
                    && out_samples@[i] == lut@[src@[i] as int]
            },
        decreases sample_count - si,
    ))]
    while si < sample_count {
        let raw_idx = src[si];
        if raw_idx < 0 || (raw_idx as usize) >= entries {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev_out = out_samples@; }
        out_samples.push(lut[raw_idx as usize]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < si as int + 1 implies {
                0 <= #[trigger] src@[i] && (src@[i] as int) < entries as int
                    && out_samples@[i] == lut@[src@[i] as int]
            } by {
                if i < si as int {
                    let _ = src@[i];
                    assert(out_samples@[i] == prev_out[i]);
                } else {
                    assert(i == si as int);
                    assert(out_samples@[i] == lut@[raw_idx as int]);
                }
            }
        }
        si += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        compact_component_view_known(source);
        assert(compact_precision_ok(ComponentInfo {
            precision: descriptor.precision,
            signed: descriptor.signed,
            x_subsampling: 1,
            y_subsampling: 1,
            x_registration: 0,
            y_registration: 0,
        }));
        lemma_palette_compact_samples(
            src@,
            compact_component_view(source).info.signed,
            jp2::palette_view(palette),
            column,
            lut@,
            out_samples@,
            sample_count as nat,
        );
        assert(out_samples@.take(sample_count as int) =~= out_samples@);
    }
    let mapped =
        compact_component_from_parts(source.width(), source.height(), out_info, out_samples);
    #[cfg(verus_keep_ghost)]
    proof! {
        if !descriptor.signed {
            assert forall|i: int| 0 <= i < compact_component_samples(&mapped).len() implies
                #[trigger] compact_component_samples(&mapped)[i] >= 0i32 by {
                let e = src@[i] as int;
                let _ = lut@[e];
            }
        }
    }
    Some(mapped)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        compact_image_valid(&decoded),
    ensures match result {
        None => true,
        Some(image) => compact_image_valid(&image)
            && Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image))
                == crate::specs::part2_apply_output_header(
                    compact_image_value_view(decoded),
                    jp2::output_header_view(header),
                    crate::limits::resource_component_limit(limits),
                    crate::limits::resource_decoded_bytes_limit(limits),
                ),
    },
))]
fn apply_jp2_output_compact(
    decoded: CompactImage,
    header: &jp2::Jp2Header,
    limits: &ResourceLimits,
) -> Option<CompactImage> {
    let image_width = decoded.width();
    let image_height = decoded.height();
    let image_x_origin = decoded.x_origin();
    let image_y_origin = decoded.y_origin();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost decoded_view = compact_image_value_view(decoded);
        let ghost input_components = compact_components_output_view(compact_image_components(&decoded));
        let ghost raw_header = jp2::output_header_view(header);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(input_components =~= Seq::new(decoded_view.1.len(),
            |i: int| (decoded_view.1[i], decoded_view.2[i])));
    }
    let mut components = if header.component_mappings.is_empty() {
        let (_, _, _, _, owned) = decoded.into_parts();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(compact_components_output_view(owned@) =~= input_components);
        }
        owned
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::proofs::production_impl::production_output_mapping_empty(input_components, raw_header);
        }
        let mut mapped: Vec<CompactComponent> =
            crate::allocation::empty_with_capacity(header.component_mappings.len()).ok()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(compact_components_output_view(mapped@) =~= Seq::empty());
        }
        let mut mapping_index = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                mapping_index <= header.component_mappings.len(),
                compact_image_valid(&decoded),
                compact_components_valid(mapped@),
                raw_header == jp2::output_header_view(header),
                raw_header.1.len() > 0,
                input_components == compact_components_output_view(compact_image_components(&decoded)),
                crate::specs::part2_output_mapping_prefix(input_components, raw_header, mapping_index as nat)
                    == Ok(compact_components_output_view(mapped@)),
            decreases header.component_mappings.len() - mapping_index,
        ))]
        while mapping_index < header.component_mappings.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::proofs::production_impl::production_output_mapping_step(
                    input_components, raw_header, mapping_index as nat,
                );
            }
            let mapping = header.component_mappings.get(mapping_index)?;
            let source = decoded.component(mapping.component).ok()?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(compact_component_valid(source)) by {
                    let cs = compact_image_components(&decoded);
                    let _ = cs[mapping.component as int];
                }
            }
            let component = match mapping.mapping_type {
                jp2::MappingType::Direct => copy_compact_component(source)?,
                jp2::MappingType::Palette { column } => {
                    let palette = header.palette.as_ref()?;
                    map_palette_component_compact(source, palette, column)?
                }
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = mapped@;
                let ghost comp_out = compact_component_output_view(&component);
            }
            mapped.push(component);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(compact_components_output_view(mapped@)
                    =~= compact_components_output_view(before).push(comp_out));
                assert forall|i: int| 0 <= i < mapped.len() implies compact_component_valid(&#[trigger] mapped@[i]) by {
                    if i < before.len() {
                        let _ = before[i];
                    }
                }
            }
            mapping_index = mapping_index.checked_add(1)?;
        }
        mapped
    };

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mapped_start = compact_components_output_view(components@);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::proofs::production_impl::production_output_definition_empty(mapped_start, raw_header.2);
    }
    let mut definition_index = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            definition_index <= header.channel_definition_records.len(),
            compact_components_valid(components@),
            raw_header == jp2::output_header_view(header),
            (if raw_header.1.len() == 0 {
                Ok::<Seq<crate::specs::Part2TypedComponentOutput>, DecodeError>(input_components)
            } else {
                crate::specs::part2_output_mapping_prefix(input_components, raw_header, raw_header.1.len())
            }) == Ok(mapped_start),
            crate::specs::part2_output_definition_prefix(mapped_start, raw_header.2, definition_index as nat)
                == Ok(compact_components_output_view(components@)),
        decreases header.channel_definition_records.len() - definition_index,
    ))]
    while definition_index < header.channel_definition_records.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost previous_components = compact_components_output_view(components@);
            let ghost before_comps = components@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::proofs::production_impl::production_output_definition_step(
                mapped_start, raw_header.2, definition_index as nat,
            );
        }
        let record = header.channel_definition_records.get(definition_index)?;
        let component = components.get_mut(usize::from(record.channel))?;
        component
            .try_add_channel_definition(record.definition)
            .ok()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let ch = record.channel as int;
            let prev = previous_components[ch];
            let curr = compact_component_output_view(&components@[ch]);
            assert(curr.0 == prev.0);
            assert(curr.1 =~= prev.1.push(channel_definition_view(record.definition)));
            assert(compact_components_output_view(components@) =~= previous_components.update(
                ch, (prev.0, prev.1.push(channel_definition_view(record.definition))),
            ));
            assert forall|i: int| 0 <= i < components.len() implies compact_component_valid(&#[trigger] components@[i]) by {
                let _ = before_comps[i];
            }
        }
        definition_index = definition_index.checked_add(1)?;
    }

    compact_image_from_components_with_origin(
        image_width,
        image_height,
        image_x_origin,
        image_y_origin,
        components,
        limits,
    )
    .ok()
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures match result {
        CompactPdfAttempt::Fallback => true,
        CompactPdfAttempt::UntrimmedError(error) =>
            error != DecodeError::AllocationFailed
                && crate::specs::part2_pdf_typed_value(
                    input@,
                    crate::options::decode_selection_view(requested),
                    crate::options::decode_options_limits(options),
                ) == Err(error),
        CompactPdfAttempt::Compact(image) =>
            compact_image_valid(&image)
                && compact_pdf_typed_image(crate::specs::part2_pdf_typed_value(
                    input@,
                    crate::options::decode_selection_view(requested),
                    crate::options::decode_options_limits(options),
                )) == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image)),
    },
))]
fn try_decode_pdf_untrimmed_compact(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> CompactPdfAttempt {
    if crate::allocation::refusal_active() {
        return CompactPdfAttempt::Fallback;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::decoder_layout_errors_known();
        reveal(crate::specs::part2_typed_layout);
        crate::specs::part2_pdf_value_unfold(
            input@,
            crate::options::decode_selection_view(requested),
            crate::options::decode_options_limits(options),
        );
    }
    let prepared = match prepare_pdf_input(input, options) {
        Ok(prepared) => prepared,
        Err(DecodeError::AllocationFailed) => return CompactPdfAttempt::Fallback,
        Err(error) => return CompactPdfAttempt::UntrimmedError(error),
    };
    let encoded = effective_input(&prepared);
    let layout = match codestream::parse_layout(encoded, options.limits()) {
        Ok(layout) => layout,
        Err(DecodeError::AllocationFailed) => return CompactPdfAttempt::Fallback,
        Err(error) => return CompactPdfAttempt::UntrimmedError(error),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        super::pdf_compat::prepared_pdf_input_view_known(&prepared);
        codestream::decoder_layout_input_matches_raw(&layout);
        codestream::decoder_layout_input_fields(&layout);
        codestream::decoder_layout_complete_info_matches_raw(&layout);
    }
    let Ok(_ignored) = validate_pdf_layout(input, &prepared, &layout, options) else {
        return CompactPdfAttempt::Fallback;
    };
    let chosen = if prepared.ordinary {
        None
    } else {
        match automatic_tile(&layout, requested) {
            Ok(chosen) => chosen,
            Err(_) => return CompactPdfAttempt::Fallback,
        }
    };
    let adjusted = effective_selection(chosen, requested);
    let selected = match &adjusted {
        None => requested,
        Some(value) => value,
    };
    let Some(mut image) =
        try_decode_layout_compact(encoded.len(), &layout, selected, options.limits())
    else {
        return CompactPdfAttempt::Fallback;
    };
    let Ok(selected_header) = output_header(&prepared) else {
        return CompactPdfAttempt::Fallback;
    };
    if let Some(header) = selected_header {
        #[cfg(verus_keep_ghost)]
        proof! { jp2::raw_render_header_known(header); }
        let Some(applied) = apply_jp2_output_compact(image, header, options.limits()) else {
            return CompactPdfAttempt::Fallback;
        };
        image = applied;
    }
    if finish_report(
        &layout.info.image_size,
        requested,
        chosen,
        image.components().len(),
        options.limits(),
    )
    .is_err()
    {
        return CompactPdfAttempt::Fallback;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_pdf_layout_value);
        reveal(crate::specs::part2_decode_layout_selected);
    }
    CompactPdfAttempt::Compact(image)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures match result {
        CompactPdfAttempt::Fallback => true,
        CompactPdfAttempt::UntrimmedError(error) =>
            error != DecodeError::AllocationFailed
                && crate::specs::part2_pdf_eol_typed_value(
                    input@,
                    crate::options::decode_selection_view(requested),
                    crate::options::decode_options_limits(options),
                ) == Err(error),
        CompactPdfAttempt::Compact(image) =>
            compact_image_valid(&image)
                && compact_pdf_typed_image(crate::specs::part2_pdf_eol_typed_value(
                    input@,
                    crate::options::decode_selection_view(requested),
                    crate::options::decode_options_limits(options),
                )) == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image)),
    },
))]
fn try_decode_pdf_eol_compact(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> CompactPdfAttempt {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_pdf_eol_contracts_unfold(
            input@,
            crate::options::decode_selection_view(requested),
            crate::options::decode_options_limits(options),
        );
    }
    match try_decode_pdf_untrimmed_compact(input, options, requested) {
        CompactPdfAttempt::Compact(image) => CompactPdfAttempt::Compact(image),
        CompactPdfAttempt::Fallback => CompactPdfAttempt::Fallback,
        CompactPdfAttempt::UntrimmedError(error) => match pdf_eol_end(input, error) {
            None => CompactPdfAttempt::UntrimmedError(error),
            Some(end) => {
                match try_decode_pdf_untrimmed_compact(&input[..end], options, requested) {
                    CompactPdfAttempt::Compact(image) => CompactPdfAttempt::Compact(image),
                    CompactPdfAttempt::UntrimmedError(e2) => CompactPdfAttempt::UntrimmedError(e2),
                    CompactPdfAttempt::Fallback => CompactPdfAttempt::Fallback,
                }
            }
        },
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures match result {
        None => true,
        Some(image) =>
            compact_image_valid(&image)
                && compact_pdf_typed_image(crate::specs::part2_pdf_count_typed_value(
                    input@,
                    crate::options::decode_selection_view(requested),
                    crate::options::decode_options_limits(options),
                )) == Ok::<crate::specs::Part1DecodedTypedImage, DecodeError>(compact_image_value_view(image)),
    },
))]
fn try_decode_pdf_compatible_compact(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> Option<CompactImage> {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_pdf_count_contracts_unfold(
            input@,
            crate::options::decode_selection_view(requested),
            crate::options::decode_options_limits(options),
        );
    }
    match try_decode_pdf_eol_compact(input, options, requested) {
        CompactPdfAttempt::Compact(image) => Some(image),
        CompactPdfAttempt::Fallback => None,
        CompactPdfAttempt::UntrimmedError(
            error @ DecodeError::MalformedInput {
                kind: MalformedKind::InvalidTilePart,
                ..
            },
        ) => {
            let repaired = prepare_pdf_count_repair(input, options, error).ok()?;
            match try_decode_pdf_eol_compact(&repaired.bytes, options, requested) {
                CompactPdfAttempt::Compact(image) => Some(image),
                _ => None,
            }
        }
        CompactPdfAttempt::UntrimmedError(_) => None,
    }
}

/// Decode a raw JPEG 2000 codestream with a selection into compact `i32` output
/// when precision and features admit the compact pipeline, falling back to
/// [`DecodedImageOutput::Wide`] otherwise.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures
        decoded_image_output_outcome(result) != Err(DecodeError::AllocationFailed) ==>
            decoded_image_output_outcome(result)
                == crate::specs::part2_decode_raw_codestream(
                    input@,
                    crate::options::decode_options_limits(options),
                    Some(selection),
                ),
))]
pub fn decode_codestream_selected_compact(
    input: &[u8],
    options: &DecodeOptions,
    selection: &DecodeSelection,
) -> Result<DecodedImageOutput, DecodeError> {
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    crate::deadline::checkpoint()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::decoder_layout_errors_known();
        crate::specs::part2_decode_raw_codestream_unfold(
            input@,
            crate::options::decode_options_limits(options),
            Some(selection),
        );
    }
    #[allow(
        clippy::collapsible_if,
        reason = "MSRV 1.88 and Verus require separate if-let bindings."
    )]
    if !crate::allocation::refusal_active() {
        if let Ok(layout) = codestream::parse_layout(input, options.limits()) {
            #[cfg(verus_keep_ghost)]
            proof! {
                codestream::decoder_layout_input_matches_raw(&layout);
                reveal(crate::specs::part2_decode_typed_layout);
            }
            if let Some(image) =
                try_decode_layout_compact(input.len(), &layout, selection, options.limits())
            {
                return Ok(DecodedImageOutput::Compact(image));
            }
        }
    }
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    crate::deadline::checkpoint()?;
    match decode_codestream_selected(input, options, selection) {
        Ok(wide) => Ok(DecodedImageOutput::Wide(wide)),
        Err(error) => Err(error),
    }
}

/// Decode a strict JP2 file with a selection into compact `i32` output when
/// precision and features admit the compact pipeline, falling back to
/// [`DecodedImageOutput::Wide`] otherwise.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures
        decoded_image_output_outcome(result) != Err(DecodeError::AllocationFailed) ==>
            decoded_image_output_outcome(result)
                == crate::specs::part2_decode_raw_single_container(
                    input@,
                    crate::options::decode_options_limits(options),
                    Some(selection),
                    false,
                ),
))]
pub fn decode_jp2_selected_compact(
    input: &[u8],
    options: &DecodeOptions,
    selection: &DecodeSelection,
) -> Result<DecodedImageOutput, DecodeError> {
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    crate::deadline::checkpoint()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::decoder_layout_errors_known();
        crate::specs::part2_decode_raw_single_container_unfold(
            input@,
            crate::options::decode_options_limits(options),
            Some(selection),
            false,
        );
    }
    #[allow(
        clippy::collapsible_if,
        reason = "MSRV 1.88 and Verus require separate if-let bindings."
    )]
    if !crate::allocation::refusal_active() {
        if let Ok(inspected) = jp2::parse_and_inspect_for_display(input, options.limits()) {
            #[cfg(verus_keep_ghost)]
            proof! { jp2::raw_render_file_known(jp2::raw_inspected_file_reference(&inspected)); }
            if validate_jp2_display_profile(inspected.file()).is_ok() {
                if let Ok(source) = inspected.file().codestream(0) {
                    let stream = source.data();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        crate::specs::part2_decode_raw_codestream_unfold(
                            stream@,
                            crate::options::decode_options_limits(options),
                            Some(selection),
                        );
                    }
                    if let Ok(layout) = codestream::parse_layout(stream, options.limits()) {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            codestream::decoder_layout_input_matches_raw(&layout);
                            reveal(crate::specs::part2_decode_typed_layout);
                        }
                        if let Some(decoded) = try_decode_layout_compact(
                            stream.len(),
                            &layout,
                            selection,
                            options.limits(),
                        ) {
                            if let Some(output) = apply_jp2_output_compact(
                                decoded,
                                inspected.file().header(),
                                options.limits(),
                            ) {
                                return Ok(DecodedImageOutput::Compact(output));
                            }
                        }
                    }
                }
            }
        }
    }
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    crate::deadline::checkpoint()?;
    match decode_jp2_selected(input, options, selection) {
        Ok(wide) => Ok(DecodedImageOutput::Wide(wide)),
        Err(error) => Err(error),
    }
}

/// Decode a PDF-compatible raw, JP2, JPH, or single-codestream JPX stream with
/// explicit PDF recovery into compact `i32` output when precision and features
/// admit the compact pipeline, falling back to [`DecodedImageOutput::Wide`] otherwise.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures
        decoded_image_output_outcome(result) != Err(DecodeError::AllocationFailed) ==>
            decoded_image_output_outcome(result)
                == compact_pdf_typed_image(crate::specs::part2_pdf_framing_typed_value(
                    input@,
                    crate::options::decode_selection_view(requested),
                    crate::options::decode_options_limits(options),
                )),
))]
pub fn decode_pdf_compatible_compact(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> Result<DecodedImageOutput, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_pdf_framing_contracts_unfold(
            input@,
            crate::options::decode_selection_view(requested),
            crate::options::decode_options_limits(options),
        );
    }
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    crate::deadline::checkpoint()?;
    if let Some(image) = try_decode_pdf_compatible_compact(input, options, requested) {
        return Ok(DecodedImageOutput::Compact(image));
    }
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    crate::deadline::checkpoint()?;
    match decode_pdf_compatible(input, options, requested) {
        Ok(decoded) => Ok(DecodedImageOutput::Wide(decoded.image)),
        Err(error) => Err(error),
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use crate::TypedSamples;

    fn assert_compact_matches_typed(compact: &CompactImage, wide: &crate::TypedImage) {
        assert_eq!(
            (
                compact.width(),
                compact.height(),
                compact.x_origin(),
                compact.y_origin()
            ),
            (
                wide.width(),
                wide.height(),
                wide.x_origin(),
                wide.y_origin()
            )
        );
        assert_eq!(compact.components().len(), wide.components().len());
        for (cc, wc) in compact.components().iter().zip(wide.components()) {
            assert_eq!(
                (cc.width(), cc.height(), cc.info()),
                (wc.width(), wc.height(), wc.info())
            );
            assert_eq!(cc.channel_definitions(), wc.channel_definitions());
            match wc.samples() {
                TypedSamples::Signed(expected) => {
                    let got: Vec<i64> = cc.samples().iter().map(|&v| i64::from(v)).collect();
                    assert_eq!(got, *expected);
                }
                TypedSamples::Unsigned(expected) => {
                    let got: Vec<u64> = cc
                        .samples()
                        .iter()
                        .map(|&v| {
                            assert!(v >= 0, "unsigned compact sample must be non-negative");
                            v as u64
                        })
                        .collect();
                    assert_eq!(got, *expected);
                }
            }
        }
    }

    fn jp2_box(box_type: &[u8; 4], payload: &[u8]) -> Vec<u8> {
        let len = (8 + payload.len()) as u32;
        let mut out = Vec::with_capacity(len as usize);
        out.extend_from_slice(&len.to_be_bytes());
        out.extend_from_slice(box_type);
        out.extend_from_slice(payload);
        out
    }

    fn build_1x1_j2k() -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&[0xff, 0x4f]); // SOC
        // SIZ: 1x1, 1 comp, 8-bit unsigned
        bytes.extend_from_slice(&[0xff, 0x51, 0x00, 0x29]);
        bytes.extend_from_slice(&0_u16.to_be_bytes());
        bytes.extend_from_slice(&1_u32.to_be_bytes());
        bytes.extend_from_slice(&1_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&1_u32.to_be_bytes());
        bytes.extend_from_slice(&1_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&1_u16.to_be_bytes());
        bytes.extend_from_slice(&[0x07, 0x01, 0x01]);
        // COD: LRCP, 1 layer, no MCT, 0 decomp, 32x32 cb, 5/3 reversible
        bytes.extend_from_slice(&[
            0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x03, 0x03, 0x00, 0x01,
        ]);
        // QCD: reversible, 1 guard bit, LL0 exp=8
        bytes.extend_from_slice(&[0xff, 0x5c, 0x00, 0x04, 0x20, 0x40]);
        // SOT: tile 0, empty packet (0x00)
        let tile_data = [0x00_u8];
        let psot = (12 + 2 + tile_data.len()) as u32;
        bytes.extend_from_slice(&[0xff, 0x90, 0x00, 0x0a, 0x00, 0x00]);
        bytes.extend_from_slice(&psot.to_be_bytes());
        bytes.extend_from_slice(&[0x00, 0x01, 0xff, 0x93]);
        bytes.extend_from_slice(&tile_data);
        bytes.extend_from_slice(&[0xff, 0xd9]);
        bytes
    }

    fn build_rgb_32x32_j2k(
        reversible: bool,
        mct: bool,
        multi_tile: bool,
        bad_tnsot: bool,
    ) -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&[0xff, 0x4f]); // SOC
        // SIZ: 32x32, 3 comps, 8-bit unsigned
        let siz_len = 38_u16 + 3 * 3;
        bytes.extend_from_slice(&[0xff, 0x51]);
        bytes.extend_from_slice(&siz_len.to_be_bytes());
        bytes.extend_from_slice(&0_u16.to_be_bytes());
        bytes.extend_from_slice(&32_u32.to_be_bytes());
        bytes.extend_from_slice(&32_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        let tile_dim = if multi_tile { 16_u32 } else { 32_u32 };
        bytes.extend_from_slice(&tile_dim.to_be_bytes());
        bytes.extend_from_slice(&tile_dim.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&3_u16.to_be_bytes());
        for _ in 0..3 {
            bytes.extend_from_slice(&[0x07, 0x01, 0x01]);
        }
        let transform = if reversible { 0x01_u8 } else { 0x00_u8 };
        let mct_byte = u8::from(mct);
        // COD: LRCP, 1 layer, 2 decomp levels, 32x32 cb
        bytes.extend_from_slice(&[
            0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, mct_byte, 0x02, 0x03, 0x03, 0x00,
            transform,
        ]);
        if reversible {
            bytes.extend_from_slice(&[
                0xff, 0x5c, 0x00, 0x0a, 0x20, 0x40, 0x48, 0x48, 0x50, 0x48, 0x48, 0x50,
            ]);
        } else {
            bytes.extend_from_slice(&[0xff, 0x5c, 0x00, 0x11, 0x22]);
            for &(exp, mant) in &[
                (9_u16, 128_u16),
                (9, 256),
                (9, 256),
                (8, 512),
                (8, 256),
                (8, 256),
                (7, 512),
            ] {
                bytes.extend_from_slice(&((exp << 11) | mant).to_be_bytes());
            }
        }
        // LRCP with 1 layer, 3 resolutions, 3 components => 9 packets per tile.
        let tile_data = [
            0xe2_u8, 0x2a, 0x55, // res 0, comp 0
            0xe2, 0x11, 0x33, // res 0, comp 1
            0xe2, 0x44, 0x22, // res 0, comp 2
            0x00, 0x00, 0x00, // res 1 comps 0..3
            0x00, 0x00, 0x00, // res 2 comps 0..3
        ];
        let tile_count = if multi_tile { 4_u16 } else { 1_u16 };
        for tile in 0..tile_count {
            if bad_tnsot {
                // Split tile_data into 2 tile parts (TPsot=0 and TPsot=1), both declaring
                // off-by-one TNsot=1 so PDF count repair corrects both SOT fields.
                let (part0, part1) = tile_data.split_at(9);
                for (tp_idx, part) in [part0, part1].iter().enumerate() {
                    let psot = (12 + 2 + part.len()) as u32;
                    bytes.extend_from_slice(&[0xff, 0x90, 0x00, 0x0a]);
                    bytes.extend_from_slice(&tile.to_be_bytes());
                    bytes.extend_from_slice(&psot.to_be_bytes());
                    bytes.extend_from_slice(&[tp_idx as u8, 1_u8, 0xff, 0x93]);
                    bytes.extend_from_slice(part);
                }
            } else {
                let psot = (12 + 2 + tile_data.len()) as u32;
                bytes.extend_from_slice(&[0xff, 0x90, 0x00, 0x0a]);
                bytes.extend_from_slice(&tile.to_be_bytes());
                bytes.extend_from_slice(&psot.to_be_bytes());
                bytes.extend_from_slice(&[0x00, 1_u8, 0xff, 0x93]);
                bytes.extend_from_slice(&tile_data);
            }
        }
        bytes.extend_from_slice(&[0xff, 0xd9]);
        bytes
    }

    fn build_jp2_with_palette_and_cdef(raw: &[u8]) -> Vec<u8> {
        let mut ftyp = Vec::new();
        ftyp.extend_from_slice(b"jp2 ");
        ftyp.extend_from_slice(&0_u32.to_be_bytes());
        ftyp.extend_from_slice(b"jp2 ");
        let mut ihdr = Vec::new();
        ihdr.extend_from_slice(&1_u32.to_be_bytes());
        ihdr.extend_from_slice(&1_u32.to_be_bytes());
        ihdr.extend_from_slice(&1_u16.to_be_bytes());
        ihdr.extend_from_slice(&[7, 7, 0, 0]);
        let colr = [1_u8, 0, 0, 0, 0, 0, 16]; // sRGB
        // pclr: 256 entries, 3 columns (8-bit unsigned each)
        let mut pclr = Vec::new();
        pclr.extend_from_slice(&256_u16.to_be_bytes());
        pclr.push(3);
        pclr.extend_from_slice(&[7, 7, 7]);
        for i in 0_u16..256 {
            let v = i as u8;
            pclr.push(v);
            pclr.push(v.wrapping_mul(3));
            pclr.push(255 - v);
        }
        // cmap: 4 output channels: palette cols 0,1,2 + direct comp 0 as alpha
        let mut cmap = Vec::new();
        cmap.extend_from_slice(&[0, 0, 1, 0]);
        cmap.extend_from_slice(&[0, 0, 1, 1]);
        cmap.extend_from_slice(&[0, 0, 1, 2]);
        cmap.extend_from_slice(&[0, 0, 0, 0]);
        // cdef: 4 channels (R, G, B, Opacity)
        let mut cdef = Vec::new();
        cdef.extend_from_slice(&4_u16.to_be_bytes());
        cdef.extend_from_slice(&[0, 0, 0, 0, 0, 1]);
        cdef.extend_from_slice(&[0, 1, 0, 0, 0, 2]);
        cdef.extend_from_slice(&[0, 2, 0, 0, 0, 3]);
        cdef.extend_from_slice(&[0, 3, 0, 1, 0, 0]);

        let mut jp2h = Vec::new();
        jp2h.extend_from_slice(&jp2_box(b"ihdr", &ihdr));
        jp2h.extend_from_slice(&jp2_box(b"colr", &colr));
        jp2h.extend_from_slice(&jp2_box(b"pclr", &pclr));
        jp2h.extend_from_slice(&jp2_box(b"cmap", &cmap));
        jp2h.extend_from_slice(&jp2_box(b"cdef", &cdef));

        let mut out = Vec::new();
        out.extend_from_slice(&jp2_box(b"jP  ", &[0x0d, 0x0a, 0x87, 0x0a]));
        out.extend_from_slice(&jp2_box(b"ftyp", &ftyp));
        out.extend_from_slice(&jp2_box(b"jp2h", &jp2h));
        out.extend_from_slice(&jp2_box(b"jp2c", raw));
        out
    }

    #[test]
    fn compact_matches_wide_across_single_multi_tile_rct_ict_and_discard() {
        let options = DecodeOptions::default();
        for reversible in [true, false] {
            for mct in [false, true] {
                for multi_tile in [false, true] {
                    let stream = build_rgb_32x32_j2k(reversible, mct, multi_tile, false);
                    for discard in [0_u8, 1] {
                        let sel = DecodeSelection::default().with_discard_levels(discard);
                        let wide = decode_codestream_selected(&stream, &options, &sel).unwrap();
                        let out =
                            decode_codestream_selected_compact(&stream, &options, &sel).unwrap();
                        let compact = out
                            .as_compact()
                            .expect("standard 8-bit stream must take compact i32 path");
                        assert_compact_matches_typed(compact, &wide);
                    }
                }
            }
        }
    }

    #[test]
    fn compact_handles_1x1_palette_cdef_and_lenient_pdf_eol_and_tnsot() {
        let options = DecodeOptions::default();
        let sel = DecodeSelection::default();

        // 1x1 (decomp == 0) stream (#522)
        let raw_1x1 = build_1x1_j2k();
        let wide_1x1 = decode_codestream_selected(&raw_1x1, &options, &sel).unwrap();
        let compact_1x1 = decode_codestream_selected_compact(&raw_1x1, &options, &sel).unwrap();
        assert_compact_matches_typed(
            compact_1x1
                .as_compact()
                .expect("1x1 decomp=0 must be compact"),
            &wide_1x1,
        );

        // JP2 with pclr + cmap (Palette + Direct) + cdef (#522)
        let jp2_pal = build_jp2_with_palette_and_cdef(&raw_1x1);
        let wide_pal = decode_jp2_selected(&jp2_pal, &options, &sel).unwrap();
        let compact_pal = decode_jp2_selected_compact(&jp2_pal, &options, &sel).unwrap();
        assert_compact_matches_typed(
            compact_pal
                .as_compact()
                .expect("JP2 palette/cmap stream must be compact"),
            &wide_pal,
        );

        // Trailing PDF EOL bytes (\r\n) on JP2 with palette (#522)
        let mut jp2_eol = jp2_pal.clone();
        jp2_eol.extend_from_slice(b"\r\n");
        let wide_eol = decode_pdf_compatible(&jp2_eol, &options, &sel).unwrap();
        let compact_eol = decode_pdf_compatible_compact(&jp2_eol, &options, &sel).unwrap();
        assert_compact_matches_typed(
            compact_eol
                .as_compact()
                .expect("PDF trailing EOL stream must recover into compact"),
            &wide_eol.image,
        );

        // Off-by-one TNsot repair (#522)
        let bad_tnsot = build_rgb_32x32_j2k(true, true, false, true);
        let wide_tnsot = decode_pdf_compatible(&bad_tnsot, &options, &sel).unwrap();
        assert_eq!(wide_tnsot.recovery.corrected_tile_part_count_fields, 2);
        let compact_tnsot = decode_pdf_compatible_compact(&bad_tnsot, &options, &sel).unwrap();
        assert_compact_matches_typed(
            compact_tnsot
                .as_compact()
                .expect("PDF TNsot-repaired stream must recover into compact"),
            &wide_tnsot.image,
        );
    }

    #[test]
    fn compact_take_samples_transfers_backing_buffer_zero_copy() {
        let stream = build_rgb_32x32_j2k(true, true, false, false);
        let mut out = decode_codestream_selected_compact(
            &stream,
            &DecodeOptions::default(),
            &DecodeSelection::default(),
        )
        .unwrap();
        let compact = out.as_compact_mut().expect("must be compact");
        let comp = compact.component_mut(0).expect("component 0 must exist");
        let orig_ptr = comp.samples().as_ptr();
        let orig_len = comp.samples().len();
        let taken = comp.take_samples();
        assert_eq!(taken.as_ptr(), orig_ptr);
        assert_eq!(taken.len(), orig_len);
        assert!(comp.samples().is_empty());
    }

    fn build_rgb_48x48_2x2_tiled_j2k(reversible: bool, mct: bool, s_byte: u8) -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&[0xff, 0x4f]); // SOC
        // SIZ: 48x48 image, 32x32 tiles -> 2x2 non-uniform tiles (32x32, 16x32, 32x16, 16x16)
        let siz_len = 38_u16 + 3 * 3;
        bytes.extend_from_slice(&[0xff, 0x51]);
        bytes.extend_from_slice(&siz_len.to_be_bytes());
        bytes.extend_from_slice(&0_u16.to_be_bytes());
        bytes.extend_from_slice(&48_u32.to_be_bytes());
        bytes.extend_from_slice(&48_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&32_u32.to_be_bytes());
        bytes.extend_from_slice(&32_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&3_u16.to_be_bytes());
        for _ in 0..3 {
            bytes.extend_from_slice(&[s_byte, 0x01, 0x01]);
        }
        let transform = if reversible { 0x01_u8 } else { 0x00_u8 };
        let mct_byte = u8::from(mct);
        bytes.extend_from_slice(&[
            0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, mct_byte, 0x02, 0x03, 0x03, 0x00,
            transform,
        ]);
        let prec = (s_byte & 0x7f) + 1;
        let exp_delta = u16::from(prec.saturating_sub(8));
        if reversible {
            let e0 = ((8 + exp_delta) as u8) << 3;
            let e1 = ((9 + exp_delta) as u8) << 3;
            let e2 = ((10 + exp_delta) as u8) << 3;
            bytes.extend_from_slice(&[0xff, 0x5c, 0x00, 0x0a, 0x20, e0, e1, e1, e2, e1, e1, e2]);
        } else {
            bytes.extend_from_slice(&[0xff, 0x5c, 0x00, 0x11, 0x22]);
            for &(exp, mant) in &[
                (9_u16 + exp_delta, 128_u16),
                (9 + exp_delta, 256),
                (9 + exp_delta, 256),
                (8 + exp_delta, 512),
                (8 + exp_delta, 256),
                (8 + exp_delta, 256),
                (7 + exp_delta, 512),
            ] {
                bytes.extend_from_slice(&((exp << 11) | mant).to_be_bytes());
            }
        }
        let tile_payloads: [[u8; 15]; 4] = [
            [
                0xe2, 0x2a, 0x55, 0xe2, 0x11, 0x33, 0xe2, 0x44, 0x22, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x00,
            ],
            [
                0xe2, 0x71, 0x19, 0xe2, 0x38, 0x62, 0xe2, 0x05, 0x4c, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x00,
            ],
            [
                0xe2, 0x5c, 0x21, 0xe2, 0x63, 0x14, 0xe2, 0x29, 0x7a, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x00,
            ],
            [
                0xe2, 0x18, 0x6f, 0xe2, 0x42, 0x31, 0xe2, 0x55, 0x0e, 0x00, 0x00, 0x00, 0x00, 0x00,
                0x00,
            ],
        ];
        for (tile, tile_data) in tile_payloads.iter().enumerate() {
            let psot = (12 + 2 + tile_data.len()) as u32;
            bytes.extend_from_slice(&[0xff, 0x90, 0x00, 0x0a]);
            bytes.extend_from_slice(&(tile as u16).to_be_bytes());
            bytes.extend_from_slice(&psot.to_be_bytes());
            bytes.extend_from_slice(&[0x00, 1_u8, 0xff, 0x93]);
            bytes.extend_from_slice(tile_data);
        }
        bytes.extend_from_slice(&[0xff, 0xd9]);
        bytes
    }

    #[test]
    fn compact_multitile_reuses_scratch_buffers_and_matches_baseline() {
        let options = DecodeOptions::default();
        let limits = options.limits();
        for reversible in [true, false] {
            for s_byte in [0x07_u8, 0x87_u8, 0x05_u8] {
                let stream = build_rgb_48x48_2x2_tiled_j2k(reversible, true, s_byte);
                let sel = DecodeSelection::default();
                let wide = decode_codestream_selected(&stream, &options, &sel).unwrap();
                let compact_out =
                    decode_codestream_selected_compact(&stream, &options, &sel).unwrap();
                let compact = compact_out
                    .as_compact()
                    .expect("tiled RGB stream must use compact path");
                assert_compact_matches_typed(compact, &wide);

                // Verify backing Vec<i32> plane buffers, tile_parts_buf, plan_precincts,
                // plan_blocks, and contributions_buf are reused without reallocation across tiles.
                let layout = codestream::parse_layout(&stream, limits).unwrap();
                let size = &layout.info.image_size;
                let slots = tile_index_slots(size);
                let index = prepare_tile_part_index(&layout.tile_parts, slots, 4).unwrap();
                assert!(index.is_some());
                for use_index in [true, false] {
                    let active_index = if use_index { &index } else { &None };
                    let mut tile_parts_buf = Vec::new();
                    let mut tile_scratch = CompactTileScratch::new();
                    let mut first_ptrs: [Option<*const i32>; 3] = [None; 3];
                    let mut first_caps = [0_usize; 3];
                    let mut tile_parts_ptr = None;
                    let mut tile_parts_cap = 0_usize;
                    let mut precincts_ptr = None;
                    let mut precincts_cap = 0_usize;
                    let mut blocks_ptr = None;
                    let mut blocks_cap = 0_usize;
                    let mut contrib_ptr = None;
                    let mut contrib_cap = 0_usize;
                    for tile_idx in 0_u16..4 {
                        collect_tile_parts_with_index_into(
                            &layout.tile_parts,
                            tile_idx,
                            active_index,
                            &mut tile_parts_buf,
                        )
                        .unwrap();
                        let meta =
                            prepare_tile_decode_metadata(&tile_parts_buf, size.components, Some(0))
                                .unwrap();
                        let decoded = try_decode_tile_i32_into(
                            size,
                            tile_idx,
                            &tile_parts_buf,
                            &layout.info.profile,
                            Some(0),
                            &meta,
                            &mut tile_scratch,
                            limits,
                            (0, 0, 0),
                        )
                        .unwrap_or_else(|| {
                            panic!("try_decode_tile_i32_into returned None for reversible={reversible} s_byte={s_byte:#x} tile={tile_idx}")
                        });
                        if tile_idx == 0 {
                            tile_parts_ptr = Some(tile_parts_buf.as_ptr());
                            tile_parts_cap = tile_parts_buf.capacity();
                            assert!(tile_parts_cap >= 1);
                            precincts_ptr = Some(tile_scratch.plan_precincts.as_ptr());
                            precincts_cap = tile_scratch.plan_precincts.capacity();
                            assert!(precincts_cap >= 1);
                            blocks_ptr = Some(tile_scratch.plan_blocks.as_ptr());
                            blocks_cap = tile_scratch.plan_blocks.capacity();
                            assert!(blocks_cap >= 1);
                            contrib_ptr = Some(tile_scratch.contributions_buf.as_ptr());
                            contrib_cap = tile_scratch.contributions_buf.capacity();
                            assert!(contrib_cap >= 1);
                        } else {
                            assert_eq!(Some(tile_parts_buf.as_ptr()), tile_parts_ptr);
                            assert_eq!(tile_parts_buf.capacity(), tile_parts_cap);
                            assert_eq!(Some(tile_scratch.plan_precincts.as_ptr()), precincts_ptr);
                            assert_eq!(tile_scratch.plan_precincts.capacity(), precincts_cap);
                            assert_eq!(Some(tile_scratch.plan_blocks.as_ptr()), blocks_ptr);
                            assert_eq!(tile_scratch.plan_blocks.capacity(), blocks_cap);
                            assert_eq!(Some(tile_scratch.contributions_buf.as_ptr()), contrib_ptr);
                            assert_eq!(tile_scratch.contributions_buf.capacity(), contrib_cap);
                        }
                        let mut planes = decoded.planes;
                        assert!(finalize_tile_planes_in_place(
                            &mut planes,
                            size,
                            decoded.standard
                        ));
                        assert_eq!(planes.len(), 3);
                        for c in 0..3 {
                            if tile_idx == 0 {
                                first_ptrs[c] = Some(planes[c].samples.as_ptr());
                                first_caps[c] = planes[c].samples.capacity();
                                assert!(first_caps[c] >= 32 * 32);
                            } else {
                                assert_eq!(
                                    Some(planes[c].samples.as_ptr()),
                                    first_ptrs[c],
                                    "ptr changed for reversible={reversible} s_byte={s_byte:#x} tile={tile_idx} comp={c} cap={} first_cap={}",
                                    planes[c].samples.capacity(),
                                    first_caps[c]
                                );
                                assert_eq!(planes[c].samples.capacity(), first_caps[c]);
                            }
                        }
                        recycle_tile_planes(&mut tile_scratch, planes);
                    }
                    // Verify early None return after planning preserves scratch capacities for subsequent tiles.
                    collect_tile_parts_with_index_into(
                        &layout.tile_parts,
                        0,
                        active_index,
                        &mut tile_parts_buf,
                    )
                    .unwrap();
                    let meta =
                        prepare_tile_decode_metadata(&tile_parts_buf, size.components, Some(0))
                            .unwrap();
                    assert!(
                        try_decode_tile_i32_into(
                            size,
                            0,
                            &tile_parts_buf,
                            &layout.info.profile,
                            Some(0),
                            &meta,
                            &mut tile_scratch,
                            limits,
                            (limits.maximum_packets(), 0, 0),
                        )
                        .is_none()
                    );
                    assert_eq!(Some(tile_scratch.plan_precincts.as_ptr()), precincts_ptr);
                    assert_eq!(tile_scratch.plan_precincts.capacity(), precincts_cap);
                    assert_eq!(Some(tile_scratch.plan_blocks.as_ptr()), blocks_ptr);
                    assert_eq!(tile_scratch.plan_blocks.capacity(), blocks_cap);
                    assert_eq!(Some(tile_scratch.contributions_buf.as_ptr()), contrib_ptr);
                    assert_eq!(tile_scratch.contributions_buf.capacity(), contrib_cap);
                    let recovered = try_decode_tile_i32_into(
                        size,
                        0,
                        &tile_parts_buf,
                        &layout.info.profile,
                        Some(0),
                        &meta,
                        &mut tile_scratch,
                        limits,
                        (0, 0, 0),
                    )
                    .expect("subsequent decode after early None must succeed");
                    assert_eq!(Some(tile_scratch.plan_precincts.as_ptr()), precincts_ptr);
                    assert_eq!(tile_scratch.plan_precincts.capacity(), precincts_cap);
                    assert_eq!(Some(tile_scratch.plan_blocks.as_ptr()), blocks_ptr);
                    assert_eq!(tile_scratch.plan_blocks.capacity(), blocks_cap);
                    assert_eq!(Some(tile_scratch.contributions_buf.as_ptr()), contrib_ptr);
                    assert_eq!(tile_scratch.contributions_buf.capacity(), contrib_cap);
                    recycle_tile_planes(&mut tile_scratch, recovered.planes);
                }
            }
        }
    }

    #[test]
    fn compact_fused_u8_rct_and_ict_match_general_finalize_bit_exact() {
        let u8_info = ComponentInfo {
            precision: 8,
            signed: false,
            x_subsampling: 1,
            y_subsampling: 1,
            x_registration: 0,
            y_registration: 0,
        };
        let infos = [u8_info; 3];

        // Cover rounding boundaries, clamping edges, and full i32 extremes.
        let mut r_base = vec![
            0_i32,
            -128,
            127,
            -129,
            128,
            -1_000,
            1_000,
            -(128 << 16),
            127 << 16,
            -(128 << 16) - 32_768,
            -(128 << 16) - 32_769,
            (127 << 16) + 32_767,
            (127 << 16) + 32_768,
            -67_108_864,
            67_108_864,
            i32::MIN,
            i32::MAX,
        ];
        let mut g_base = vec![
            0_i32,
            -128,
            127,
            127,
            -128,
            512,
            -512,
            32_768,
            -32_768,
            32_767,
            -32_769,
            1 << 16,
            -(1 << 16),
            67_108_864,
            -67_108_864,
            i32::MIN,
            i32::MAX,
        ];
        let mut b_base = vec![
            0_i32,
            127,
            -128,
            -128,
            127,
            -256,
            768,
            -32_768,
            32_768,
            -32_767,
            32_769,
            -(1 << 16),
            1 << 16,
            -67_108_864,
            67_108_864,
            i32::MAX,
            i32::MIN,
        ];

        // Add deterministic pseudo-random sweep across normal and Q16 dynamic ranges.
        let mut state = 0x1234_5678_9abc_def0_u64;
        for step in 0..512 {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let s0 = (state >> 32) as i32;
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let s1 = (state >> 32) as i32;
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            let s2 = (state >> 32) as i32;
            if step % 2 == 0 {
                r_base.push(s0 >> 22);
                g_base.push(s1 >> 22);
                b_base.push(s2 >> 22);
            } else {
                r_base.push(s0 >> 7);
                g_base.push(s1 >> 7);
                b_base.push(s2 >> 7);
            }
        }

        // RCT parity
        let (mut r_fast, mut g_fast, mut b_fast) = (r_base.clone(), g_base.clone(), b_base.clone());
        let (mut r_ref, mut g_ref, mut b_ref) = (r_base.clone(), g_base.clone(), b_base.clone());
        apply_i32_standard_ct_and_finalize_u8(&mut r_fast, &mut g_fast, &mut b_fast, false);
        finalize_rct_in_place_i32(&mut r_ref, &mut g_ref, &mut b_ref, infos);
        assert_eq!(r_fast, r_ref);
        assert_eq!(g_fast, g_ref);
        assert_eq!(b_fast, b_ref);

        // ICT parity
        let (mut r_fast, mut g_fast, mut b_fast) = (r_base.clone(), g_base.clone(), b_base.clone());
        let (mut r_ref, mut g_ref, mut b_ref) = (r_base, g_base, b_base);
        apply_i32_standard_ct_and_finalize_u8(&mut r_fast, &mut g_fast, &mut b_fast, true);
        finalize_ict_in_place_i32(&mut r_ref, &mut g_ref, &mut b_ref, infos);
        assert_eq!(r_fast, r_ref);
        assert_eq!(g_fast, g_ref);
        assert_eq!(b_fast, b_ref);
    }

    #[test]
    fn finalize_plane_in_place_i32_matches_i64_across_all_precisions_and_boundaries() {
        let edges = [
            i32::MIN,
            i32::MIN + 1,
            i32::MIN + 32_768,
            -(1_i32 << 30),
            -(1_i32 << 29),
            -(1_i32 << 29) - 1,
            -(1_i32 << 16),
            -65_536,
            -32_769,
            -32_768,
            -32_767,
            -256,
            -128,
            -1,
            0,
            1,
            127,
            128,
            255,
            32_767,
            32_768,
            32_769,
            65_535,
            65_536,
            (1_i32 << 29) - 1,
            1_i32 << 29,
            (1_i32 << 30) - 1,
            1_i32 << 30,
            i32::MAX - 32_769,
            i32::MAX - 32_768,
            i32::MAX - 32_767,
            i32::MAX - 1,
            i32::MAX,
        ];
        for (signed, max_precision) in [(false, 30_u8), (true, 31_u8)] {
            for precision in 1_u8..=max_precision {
                let info = ComponentInfo {
                    precision,
                    signed,
                    x_subsampling: 1,
                    y_subsampling: 1,
                    x_registration: 0,
                    y_registration: 0,
                };
                let shift = u32::from(precision - 1);
                let mut input = Vec::with_capacity(edges.len() + 8);
                input.extend_from_slice(&edges);
                if precision <= 30 {
                    let level = 1_i32 << shift;
                    input.extend_from_slice(&[
                        -level - 1,
                        -level,
                        -level + 1,
                        level - 2,
                        level - 1,
                        level,
                    ]);
                }
                for fb in [0_u8, 16_u8] {
                    let expected: Vec<i32> = input
                        .iter()
                        .map(|&v| finalize_sample_from_i64(i64::from(v), fb, info))
                        .collect();
                    let mut actual = input.clone();
                    finalize_plane_in_place_i32(&mut actual, fb, info);
                    assert_eq!(
                        actual, expected,
                        "mismatch for signed={signed} precision={precision} fb={fb}"
                    );
                }
            }
        }
    }

    #[test]
    fn standard_ct_u8_chunked_fast_fallback_and_tail_match_i64_reference() {
        let infos = [ComponentInfo {
            precision: 8,
            signed: false,
            x_subsampling: 1,
            y_subsampling: 1,
            x_registration: 0,
            y_registration: 0,
        }; 3];
        let limit: i32 = 1 << 28;
        let in_range_vals = [
            -limit,
            -limit + 1,
            -1_000_000,
            -32_768,
            -128,
            -1,
            0,
            1,
            127,
            32_768,
            1_000_000,
            limit - 2,
            limit - 1,
        ];
        let out_of_range_vals = [
            i32::MIN,
            -limit - 1,
            limit,
            limit + 1,
            i32::MAX - 32_767,
            i32::MAX,
        ];

        // Chunk 0 (256): all in-range (fast i32 path, including exact +-2^28 boundaries)
        // Chunk 1 (256): in-range except a single out-of-range sample at the last lane (fallback i64 path)
        // Chunk 2 (256): mixed extreme values (fallback i64 path)
        // Chunk 3 (19): partial tail < 256 (in-range)
        let len = 256 * 3 + 19;
        let mut r_base = Vec::with_capacity(len);
        let mut g_base = Vec::with_capacity(len);
        let mut b_base = Vec::with_capacity(len);
        for i in 0..len {
            let a = in_range_vals[i % in_range_vals.len()];
            let b = in_range_vals[(i * 3 + 1) % in_range_vals.len()];
            let c = in_range_vals[(i * 5 + 2) % in_range_vals.len()];
            r_base.push(a);
            g_base.push(b);
            b_base.push(c);
        }
        // Trigger fallback on chunk 1 via the final lane of `b` with exact `+(1 << 28)`
        b_base[511] = limit;
        // Trigger fallback on chunk 2 with extreme values across all 3 planes
        for (k, &v) in out_of_range_vals.iter().enumerate() {
            r_base[512 + k] = v;
            g_base[512 + k + 8] = v;
            b_base[512 + k + 16] = v;
        }

        for irreversible in [false, true] {
            let (mut r_fast, mut g_fast, mut b_fast) =
                (r_base.clone(), g_base.clone(), b_base.clone());
            let (mut r_ref, mut g_ref, mut b_ref) =
                (r_base.clone(), g_base.clone(), b_base.clone());
            apply_i32_standard_ct_and_finalize_u8(
                &mut r_fast,
                &mut g_fast,
                &mut b_fast,
                irreversible,
            );
            if irreversible {
                finalize_ict_in_place_i32(&mut r_ref, &mut g_ref, &mut b_ref, infos);
            } else {
                finalize_rct_in_place_i32(&mut r_ref, &mut g_ref, &mut b_ref, infos);
            }
            assert_eq!(r_fast, r_ref, "R mismatch irreversible={irreversible}");
            assert_eq!(g_fast, g_ref, "G mismatch irreversible={irreversible}");
            assert_eq!(b_fast, b_ref, "B mismatch irreversible={irreversible}");
        }

        // Also test a partial tail (< 256) that triggers the fallback path via `-(1 << 28) - 1`.
        let r_tail = vec![0_i32; 17];
        let mut g_tail = vec![128_i32; 17];
        let b_tail = vec![-128_i32; 17];
        g_tail[9] = -limit - 1;
        for irreversible in [false, true] {
            let (mut rf, mut gf, mut bf) = (r_tail.clone(), g_tail.clone(), b_tail.clone());
            let (mut rr, mut gr, mut br) = (r_tail.clone(), g_tail.clone(), b_tail.clone());
            apply_i32_standard_ct_and_finalize_u8(&mut rf, &mut gf, &mut bf, irreversible);
            if irreversible {
                finalize_ict_in_place_i32(&mut rr, &mut gr, &mut br, infos);
            } else {
                finalize_rct_in_place_i32(&mut rr, &mut gr, &mut br, infos);
            }
            assert_eq!((rf, gf, bf), (rr, gr, br));
        }
    }

    #[test]
    fn compact_enforces_exact_resource_limit_frontiers_matching_wide() {
        let single_raw = build_rgb_32x32_j2k(true, true, false, false);
        let tiled_raw = build_rgb_48x48_2x2_tiled_j2k(false, true, 0);
        let jp2_palette = build_jp2_with_palette_and_cdef(&build_1x1_j2k());
        let full = DecodeSelection::full_image();
        let tiled_sel = DecodeSelection::tile(0).with_discard_levels(1);

        let check_pair = |label: &str,
                          compact: Result<DecodedImageOutput, DecodeError>,
                          wide: Result<crate::TypedImage, DecodeError>| {
            match (compact, wide) {
                (Ok(DecodedImageOutput::Compact(c)), Ok(w)) => {
                    assert_compact_matches_typed(&c, &w);
                }
                (Ok(DecodedImageOutput::Wide(c)), Ok(w)) => assert_eq!(c, w),
                (Err(ce), Err(we)) => assert_eq!(ce, we, "error mismatch on {label}"),
                (c, w) => panic!(
                    "outcome mismatch on {label}: compact={:?} wide={:?}",
                    c.is_ok(),
                    w.is_ok()
                ),
            }
        };

        let check_binary_frontier = |label: &str,
                                     upper: u64,
                                     make_limits: &dyn Fn(u64) -> ResourceLimits,
                                     run_wide: &dyn Fn(
            &DecodeOptions,
        ) -> Result<
            crate::TypedImage,
            DecodeError,
        >,
                                     run_compact: &dyn Fn(
            &DecodeOptions,
        ) -> Result<
            DecodedImageOutput,
            DecodeError,
        >| {
            let zero_opts = DecodeOptions::new(make_limits(0));
            check_pair(
                &format!("{label}:0"),
                run_compact(&zero_opts),
                run_wide(&zero_opts),
            );
            assert!(
                run_wide(&zero_opts).is_err(),
                "{label}: zero budget should reject"
            );
            let mut lo = 0_u64;
            let mut hi = upper;
            assert!(
                run_wide(&DecodeOptions::new(make_limits(hi))).is_ok(),
                "{label}: upper budget too small"
            );
            while hi - lo > 1 {
                let mid = lo + (hi - lo) / 2;
                let opts = DecodeOptions::new(make_limits(mid));
                let w = run_wide(&opts);
                let c = run_compact(&opts);
                let ok = w.is_ok();
                check_pair(&format!("{label}:{mid}"), c, w);
                if ok {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            for boundary in [lo, hi] {
                let opts = DecodeOptions::new(make_limits(boundary));
                check_pair(
                    &format!("{label}:frontier:{boundary}"),
                    run_compact(&opts),
                    run_wide(&opts),
                );
            }
        };

        let make_decoded_bytes = |v: u64| {
            ResourceLimits::default()
                .with_maximum_decoded_bytes(v)
                .unwrap()
        };
        let make_work_units = |v: u64| {
            ResourceLimits::default()
                .with_maximum_work_units(v)
                .unwrap()
        };
        let make_code_blocks = |v: u64| {
            ResourceLimits::default()
                .with_maximum_code_blocks(v)
                .unwrap()
        };

        check_binary_frontier(
            "raw-single-decoded-bytes",
            1 << 20,
            &make_decoded_bytes,
            &|o| crate::decode_codestream_selected(&single_raw, o, &full),
            &|o| decode_codestream_selected_compact(&single_raw, o, &full),
        );
        check_binary_frontier(
            "raw-single-work-units",
            200_000,
            &make_work_units,
            &|o| crate::decode_codestream_selected(&single_raw, o, &full),
            &|o| decode_codestream_selected_compact(&single_raw, o, &full),
        );
        check_binary_frontier(
            "raw-tiled-discard-decoded-bytes",
            1 << 20,
            &make_decoded_bytes,
            &|o| crate::decode_codestream_selected(&tiled_raw, o, &tiled_sel),
            &|o| decode_codestream_selected_compact(&tiled_raw, o, &tiled_sel),
        );
        check_binary_frontier(
            "raw-tiled-discard-work-units",
            200_000,
            &make_work_units,
            &|o| crate::decode_codestream_selected(&tiled_raw, o, &tiled_sel),
            &|o| decode_codestream_selected_compact(&tiled_raw, o, &tiled_sel),
        );
        check_binary_frontier(
            "raw-tiled-code-blocks",
            256,
            &make_code_blocks,
            &|o| crate::decode_codestream_selected(&tiled_raw, o, &full),
            &|o| decode_codestream_selected_compact(&tiled_raw, o, &full),
        );
        check_binary_frontier(
            "jp2-palette-decoded-bytes",
            1 << 20,
            &make_decoded_bytes,
            &|o| crate::decode_jp2_selected(&jp2_palette, o, &full),
            &|o| decode_jp2_selected_compact(&jp2_palette, o, &full),
        );
        check_binary_frontier(
            "pdf-tiled-work-units",
            200_000,
            &make_work_units,
            &|o| crate::decode_pdf_compatible(&tiled_raw, o, &full).map(|d| d.image),
            &|o| decode_pdf_compatible_compact(&tiled_raw, o, &full),
        );
    }

    #[cfg(feature = "cooperative-deadlines")]
    #[test]
    fn compact_fast_paths_honor_cooperative_deadlines() {
        use std::time::{Duration, Instant};

        let single_raw = build_rgb_32x32_j2k(true, true, false, false);
        let tiled_raw = build_rgb_48x48_2x2_tiled_j2k(false, true, 0);
        let jp2_palette = build_jp2_with_palette_and_cdef(&build_1x1_j2k());
        let options = DecodeOptions::default();
        let full = DecodeSelection::full_image();

        // Expired deadline cancels every public compact entrypoint cleanly.
        assert_eq!(
            crate::with_decode_deadline(Instant::now(), || {
                decode_codestream_selected_compact(&single_raw, &options, &full)
            }),
            Err(DecodeError::DeadlineExceeded),
        );
        assert_eq!(
            crate::with_decode_deadline(Instant::now(), || {
                decode_jp2_selected_compact(&jp2_palette, &options, &full)
            }),
            Err(DecodeError::DeadlineExceeded),
        );
        assert_eq!(
            crate::with_decode_deadline(Instant::now(), || {
                decode_pdf_compatible_compact(&tiled_raw, &options, &full)
            }),
            Err(DecodeError::DeadlineExceeded),
        );

        // Mid-decode expiry after layout parsing aborts multi-tile compact,
        // fast-DWT, and fast-legacy without completing the fast path.
        let layout = codestream::parse_layout(&tiled_raw, options.limits()).unwrap();
        let mut dwt_plane = vec![0_i32; 64];
        let mut dwt_scratch = crate::transform::FastDwtScratch::new();
        let mut legacy_scratch = crate::tier1::FastLegacyScratch::new();
        let mid_result =
            crate::with_decode_deadline(Instant::now() + Duration::from_millis(5), || {
                std::thread::sleep(Duration::from_millis(15));
                assert!(
                    try_decode_layout_compact(tiled_raw.len(), &layout, &full, options.limits())
                        .is_none(),
                    "multi-tile compact path must abort once deadline expires"
                );
                assert!(
                    !crate::transform::inverse_level_in_place_i32(
                        &mut dwt_plane,
                        8,
                        4,
                        4,
                        8,
                        8,
                        true,
                        true,
                        true,
                        true,
                        false,
                        false,
                        false,
                        options.limits().maximum_decoded_bytes(),
                        &mut dwt_scratch,
                    ),
                    "fast DWT must bail out once deadline expires"
                );
                assert!(
                    !crate::tier1::try_decode_fast_legacy_discard(
                        4,
                        4,
                        8,
                        0,
                        false,
                        31,
                        crate::tier1::SubbandOrientation::Ll,
                        crate::tier1::Tier1CodingStyle::from_code_block_style(0).unwrap(),
                        &[0_u8; 4],
                        1,
                        &mut legacy_scratch,
                        options.limits(),
                    ),
                    "fast legacy Tier-1 must bail out once deadline expires"
                );
                Ok(())
            });
        assert_eq!(mid_result, Err(DecodeError::DeadlineExceeded));

        // Generous deadline succeeds bit-exact with Compact output.
        let expected = crate::decode_codestream_selected(&tiled_raw, &options, &full).unwrap();
        let actual = crate::with_decode_deadline(Instant::now() + Duration::from_secs(30), || {
            decode_codestream_selected_compact(&tiled_raw, &options, &full)
        })
        .unwrap();
        match actual {
            DecodedImageOutput::Compact(compact) => {
                assert_compact_matches_typed(&compact, &expected)
            }
            DecodedImageOutput::Wide(wide) => assert_eq!(wide, expected),
        }
    }
}
