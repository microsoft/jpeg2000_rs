use super::ChannelDefinition;
use super::TypedImage;
use super::arithmetic::{arithmetic_overflow, checked_area, invalid_image};
#[cfg(verus_keep_ghost)]
use super::{
    channel_definition_view, channel_definition_views, typed_image_components,
    typed_image_geometry, typed_image_value_view,
};
use crate::codestream::ComponentInfo;
use crate::{DecodeError, Resource, ResourceLimits};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A single decoded image component stored in compact 4-byte `i32` samples.
///
/// Used when component precision fits in signed 31-bit (`1..=31`) or unsigned
/// 30-bit (`1..=30`) `i32` values, matching OpenJPEG's `OPJ_INT32` layout with
/// half the memory footprint of [`crate::TypedComponent`].
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub struct CompactComponent {
    width: u32,
    height: u32,
    info: ComponentInfo,
    channel_definitions: Vec<ChannelDefinition>,
    samples: Vec<i32>,
}

/// A decoded JPEG 2000 image whose components store compact 4-byte `i32` samples.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub struct CompactImage {
    width: u32,
    height: u32,
    x_origin: u32,
    y_origin: u32,
    components: Vec<CompactComponent>,
}

/// Decoded image output in either compact `i32` form or full-width 64-bit form.
///
/// Compact output is returned whenever the stream fits in `i32` samples without
/// precision loss; higher-precision or fallback paths return [`Self::Wide`].
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub enum DecodedImageOutput {
    Compact(CompactImage),
    Wide(TypedImage),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn compact_samples_nonnegative(samples: Seq<i32>) -> bool {
        forall|i: int| 0 <= i < samples.len() ==> #[trigger] samples[i] >= 0i32
    }

    pub open spec fn compact_samples_view(
        samples: Seq<i32>,
        signed: bool,
    ) -> crate::specs::Part1TypedSampleSequence {
        if signed {
            crate::specs::Part1TypedSampleSequence::Signed(
                Seq::new(samples.len(), |i: int| samples[i] as i64),
            )
        } else {
            crate::specs::Part1TypedSampleSequence::Unsigned(
                Seq::new(samples.len(), |i: int| samples[i] as u64),
            )
        }
    }

    pub closed spec fn compact_component_samples(component: &CompactComponent) -> Seq<i32> {
        component.samples@
    }

    pub closed spec fn compact_component_definitions(
        component: &CompactComponent,
    ) -> Seq<ChannelDefinition> {
        component.channel_definitions@
    }

    pub closed spec fn compact_component_view(
        component: &CompactComponent,
    ) -> crate::specs::Part1TypedComponentModel {
        crate::specs::Part1TypedComponentModel {
            width: component.width,
            height: component.height,
            info: component.info,
            samples: compact_samples_view(component.samples@, component.info.signed),
        }
    }

    pub proof fn compact_component_view_known(component: &CompactComponent)
        ensures
            compact_component_view(component).samples
                == compact_samples_view(
                    compact_component_samples(component),
                    compact_component_view(component).info.signed,
                ),
            crate::specs::part2_typed_sample_count(compact_component_view(component).samples)
                == compact_component_samples(component).len(),
    {}

    pub open spec fn compact_component_valid(component: &CompactComponent) -> bool {
        !compact_component_view(component).info.signed
            ==> compact_samples_nonnegative(compact_component_samples(component))
    }

    pub open spec fn compact_component_output_view(
        component: &CompactComponent,
    ) -> crate::specs::Part2TypedComponentOutput {
        (
            compact_component_view(component),
            channel_definition_views(compact_component_definitions(component)),
        )
    }

    pub open spec fn compact_components_view(
        components: Seq<CompactComponent>,
    ) -> Seq<crate::specs::Part1TypedComponentModel> {
        Seq::new(components.len(), |i: int| compact_component_view(&components[i]))
    }

    pub open spec fn compact_components_output_view(
        components: Seq<CompactComponent>,
    ) -> Seq<crate::specs::Part2TypedComponentOutput> {
        Seq::new(components.len(), |i: int| compact_component_output_view(&components[i]))
    }

    pub open spec fn compact_components_valid(components: Seq<CompactComponent>) -> bool {
        forall|i: int| 0 <= i < components.len() ==> compact_component_valid(&#[trigger] components[i])
    }

    pub closed spec fn compact_image_geometry(image: &CompactImage) -> (u32, u32, u32, u32) {
        (image.width, image.height, image.x_origin, image.y_origin)
    }

    pub closed spec fn compact_image_components(image: &CompactImage) -> Seq<CompactComponent> {
        image.components@
    }

    pub open spec fn compact_image_component_views(
        image: &CompactImage,
    ) -> Seq<crate::specs::Part1TypedComponentModel> {
        compact_components_view(compact_image_components(image))
    }

    pub open spec fn compact_image_definition_views(
        image: &CompactImage,
    ) -> Seq<Seq<(super::ChannelType, super::ChannelAssociation)>> {
        let components = compact_image_components(image);
        Seq::new(components.len(), |i: int| {
            channel_definition_views(compact_component_definitions(&components[i]))
        })
    }

    pub open spec fn compact_image_value_view(
        image: CompactImage,
    ) -> crate::specs::Part1DecodedTypedImage {
        (
            compact_image_geometry(&image),
            compact_image_component_views(&image),
            compact_image_definition_views(&image),
        )
    }

    pub open spec fn compact_image_outcome(
        result: Result<CompactImage, DecodeError>,
    ) -> Result<crate::specs::Part1DecodedTypedImage, DecodeError> {
        match result {
            Ok(image) => Ok(compact_image_value_view(image)),
            Err(error) => Err(error),
        }
    }

    pub open spec fn compact_image_valid(image: &CompactImage) -> bool {
        compact_components_valid(compact_image_components(image))
    }

    pub open spec fn decoded_image_output_view(
        output: DecodedImageOutput,
    ) -> crate::specs::Part1DecodedTypedImage {
        match output {
            DecodedImageOutput::Compact(image) => compact_image_value_view(image),
            DecodedImageOutput::Wide(image) => typed_image_value_view(image),
        }
    }

    pub open spec fn decoded_image_output_outcome(
        result: Result<DecodedImageOutput, DecodeError>,
    ) -> Result<crate::specs::Part1DecodedTypedImage, DecodeError> {
        match result {
            Ok(output) => Ok(decoded_image_output_view(output)),
            Err(error) => Err(error),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(component =>
    ensures
        compact_component_view(&component) == (crate::specs::Part1TypedComponentModel {
            width,
            height,
            info,
            samples: compact_samples_view(samples@, info.signed),
        }),
        compact_component_samples(&component) == samples@,
        compact_component_definitions(&component) == Seq::<ChannelDefinition>::empty(),
        compact_component_output_view(&component) == (
            compact_component_view(&component),
            Seq::<(super::ChannelType, super::ChannelAssociation)>::empty(),
        ),
))]
pub(crate) fn compact_component_from_parts(
    width: u32,
    height: u32,
    info: ComponentInfo,
    samples: Vec<i32>,
) -> CompactComponent {
    CompactComponent {
        width,
        height,
        info,
        channel_definitions: Vec::new(),
        samples,
    }
}

impl CompactComponent {
    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == compact_component_view(self).width,
    ))]
    pub const fn width(&self) -> u32 {
        self.width
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == compact_component_view(self).height,
    ))]
    pub const fn height(&self) -> u32 {
        self.height
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == compact_component_view(self).info,
    ))]
    pub const fn info(&self) -> ComponentInfo {
        self.info
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value@ == compact_component_samples(self),
    ))]
    pub fn samples(&self) -> &[i32] {
        &self.samples
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value@ == compact_component_samples(&self),
    ))]
    pub fn into_samples(self) -> Vec<i32> {
        self.samples
    }

    /// Take ownership of the backing `i32` sample buffer, leaving this component empty.
    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures
            value@ == compact_component_samples(old(self)),
            compact_component_samples(final(self)) == Seq::<i32>::empty(),
            compact_component_view(final(self)).width == compact_component_view(old(self)).width,
            compact_component_view(final(self)).height == compact_component_view(old(self)).height,
            compact_component_view(final(self)).info == compact_component_view(old(self)).info,
            compact_component_definitions(final(self)) == compact_component_definitions(old(self)),
    ))]
    pub fn take_samples(&mut self) -> Vec<i32> {
        let mut empty = Vec::new();
        core::mem::swap(&mut self.samples, &mut empty);
        empty
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(definitions =>
        ensures definitions@ == compact_component_definitions(self),
    ))]
    pub fn channel_definitions(&self) -> &[ChannelDefinition] {
        &self.channel_definitions
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures
            result == Ok(()) || result == Err(DecodeError::AllocationFailed),
            compact_component_view(final(self)) == compact_component_view(old(self)),
            compact_component_samples(final(self)) == compact_component_samples(old(self)),
            compact_component_definitions(final(self)) == if result.is_ok() {
                compact_component_definitions(old(self)).push(definition)
            } else {
                compact_component_definitions(old(self))
            },
            compact_component_output_view(final(self)) == if result.is_ok() {
                (
                    compact_component_output_view(old(self)).0,
                    compact_component_output_view(old(self))
                        .1
                        .push(channel_definition_view(definition)),
                )
            } else {
                compact_component_output_view(old(self))
            },
    ))]
    pub(crate) fn try_add_channel_definition(
        &mut self,
        definition: ChannelDefinition,
    ) -> Result<(), DecodeError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost previous = compact_component_output_view(self).1; }
        crate::allocation::reserve_additional(&mut self.channel_definitions, 1)?;
        self.channel_definitions.push(definition);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(compact_component_output_view(self).1
                =~= previous.push(channel_definition_view(definition)));
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures
            result == Ok(()) || result == Err(DecodeError::AllocationFailed),
            compact_component_view(final(self)) == compact_component_view(old(self)),
            compact_component_samples(final(self)) == compact_component_samples(old(self)),
            compact_component_definitions(final(self)) == if result.is_ok() {
                compact_component_definitions(source)
            } else {
                compact_component_definitions(old(self))
            },
            compact_component_output_view(final(self)) == if result.is_ok() {
                (
                    compact_component_output_view(old(self)).0,
                    compact_component_output_view(source).1,
                )
            } else {
                compact_component_output_view(old(self))
            },
    ))]
    pub(crate) fn try_copy_channel_definitions(
        &mut self,
        source: &Self,
    ) -> Result<(), DecodeError> {
        let mut copied = if source.channel_definitions.is_empty() {
            Vec::new()
        } else {
            crate::allocation::empty_with_capacity(source.channel_definitions.len())?
        };
        let mut index = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                index <= source.channel_definitions.len(),
                copied@ == source.channel_definitions@.take(index as int),
            decreases source.channel_definitions.len() - index,
        ))]
        while index < source.channel_definitions.len() {
            copied.push(source.channel_definitions[index]);
            index += 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(copied@ =~= source.channel_definitions@.take(index as int));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(copied@ =~= source.channel_definitions@);
        }
        self.channel_definitions = copied;
        Ok(())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        compact_image_outcome(result) == crate::specs::part2_typed_image_from_parts(
            width,
            height,
            x_origin,
            y_origin,
            compact_components_output_view(components@),
            crate::limits::resource_component_limit(limits),
            crate::limits::resource_decoded_bytes_limit(limits),
        ),
        result.is_ok() ==> compact_image_components(&result.get_Ok_0()) == components@
            && compact_image_geometry(&result.get_Ok_0()) == (width, height, x_origin, y_origin),
        result.is_ok() && compact_components_valid(components@) ==> compact_image_valid(&result.get_Ok_0()),
))]
pub(crate) fn compact_image_from_components_with_origin(
    width: u32,
    height: u32,
    x_origin: u32,
    y_origin: u32,
    components: Vec<CompactComponent>,
    limits: &ResourceLimits,
) -> Result<CompactImage, DecodeError> {
    x_origin
        .checked_add(width)
        .ok_or_else(arithmetic_overflow)?;
    y_origin
        .checked_add(height)
        .ok_or_else(arithmetic_overflow)?;
    let component_count = match u16::try_from(components.len()) {
        Ok(count) => count,
        Err(_) => return Err(arithmetic_overflow()),
    };
    if component_count > limits.maximum_components() {
        return Err(DecodeError::LimitExceeded {
            resource: Resource::Components,
            limit: u64::from(limits.maximum_components()),
            actual: components.len() as u64,
        });
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::proofs::production_impl::production_typed_image_admission_empty(
            compact_components_output_view(components@),
            crate::limits::resource_decoded_bytes_limit(limits),
        );
    }
    let mut decoded_bytes = 0_u64;
    let mut index = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            index <= components.len(),
            x_origin as nat + width as nat <= u32::MAX,
            y_origin as nat + height as nat <= u32::MAX,
            components.len() <= u16::MAX,
            components.len() <= crate::limits::resource_component_limit(limits),
            crate::specs::part2_typed_image_admission_prefix(
                compact_components_output_view(components@),
                crate::limits::resource_decoded_bytes_limit(limits),
                index as nat,
            ) == Ok(decoded_bytes),
        decreases components.len() - index,
    ))]
    while index < components.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::proofs::production_impl::production_typed_image_admission_step(
                compact_components_output_view(components@),
                crate::limits::resource_decoded_bytes_limit(limits),
                index as nat,
            );
            crate::proofs::production_impl::production_typed_image_admission_error(
                compact_components_output_view(components@),
                crate::limits::resource_decoded_bytes_limit(limits),
                index as nat + 1,
                components.len() as nat,
            );
        }
        let component = components.get(index).ok_or_else(invalid_image)?;
        let sample_count = component.samples.len();
        let expected_samples = checked_area(component.width, component.height)?;
        if sample_count != expected_samples {
            return Err(invalid_image());
        }
        decoded_bytes = decoded_bytes
            .checked_add(
                (sample_count as u64)
                    .checked_mul(8)
                    .ok_or_else(arithmetic_overflow)?,
            )
            .ok_or_else(arithmetic_overflow)?;
        if decoded_bytes > limits.maximum_decoded_bytes() {
            return Err(DecodeError::LimitExceeded {
                resource: Resource::DecodedBytes,
                limit: limits.maximum_decoded_bytes(),
                actual: decoded_bytes,
            });
        }
        index = index.checked_add(1).ok_or_else(arithmetic_overflow)?;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(Seq::new(components@.len(), |i: int| compact_components_output_view(components@)[i].0)
            =~= compact_components_view(components@));
        assert(Seq::new(components@.len(), |i: int| compact_components_output_view(components@)[i].1)
            =~= Seq::new(components@.len(), |i: int| channel_definition_views(compact_component_definitions(&components@[i]))));
    }
    Ok(CompactImage {
        width,
        height,
        x_origin,
        y_origin,
        components,
    })
}

impl CompactImage {
    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == compact_image_geometry(self).0,
    ))]
    pub const fn width(&self) -> u32 {
        self.width
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == compact_image_geometry(self).1,
    ))]
    pub const fn height(&self) -> u32 {
        self.height
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == compact_image_geometry(self).2,
    ))]
    pub const fn x_origin(&self) -> u32 {
        self.x_origin
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == compact_image_geometry(self).3,
    ))]
    pub const fn y_origin(&self) -> u32 {
        self.y_origin
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(components =>
        ensures components@ == compact_image_components(self),
    ))]
    pub fn components(&self) -> &[CompactComponent] {
        &self.components
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures match result {
            Ok(component) => (index as int) < compact_image_components(self).len()
                && *component == compact_image_components(self)[index as int],
            Err(error) => (index as int) >= compact_image_components(self).len()
                && error == crate::specs::part1_image_error(false),
        },
    ))]
    pub fn component(&self, index: u16) -> Result<&CompactComponent, DecodeError> {
        match self.components.get(usize::from(index)) {
            Some(component) => Ok(component),
            None => Err(invalid_image()),
        }
    }

    pub fn component_mut(&mut self, index: u16) -> Option<&mut CompactComponent> {
        self.components.get_mut(usize::from(index))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(parts =>
        ensures
            parts.0 == compact_image_geometry(&self).0,
            parts.1 == compact_image_geometry(&self).1,
            parts.2 == compact_image_geometry(&self).2,
            parts.3 == compact_image_geometry(&self).3,
            parts.4@ == compact_image_components(&self),
    ))]
    pub(crate) fn into_parts(self) -> (u32, u32, u32, u32, Vec<CompactComponent>) {
        (
            self.width,
            self.height,
            self.x_origin,
            self.y_origin,
            self.components,
        )
    }
}

impl DecodedImageOutput {
    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == match self {
            DecodedImageOutput::Compact(image) => compact_image_geometry(image).0,
            DecodedImageOutput::Wide(image) => typed_image_geometry(image).0,
        },
    ))]
    pub const fn width(&self) -> u32 {
        match self {
            Self::Compact(image) => image.width(),
            Self::Wide(image) => image.width(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == match self {
            DecodedImageOutput::Compact(image) => compact_image_geometry(image).1,
            DecodedImageOutput::Wide(image) => typed_image_geometry(image).1,
        },
    ))]
    pub const fn height(&self) -> u32 {
        match self {
            Self::Compact(image) => image.height(),
            Self::Wide(image) => image.height(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == match self {
            DecodedImageOutput::Compact(image) => compact_image_geometry(image).2,
            DecodedImageOutput::Wide(image) => typed_image_geometry(image).2,
        },
    ))]
    pub const fn x_origin(&self) -> u32 {
        match self {
            Self::Compact(image) => image.x_origin(),
            Self::Wide(image) => image.x_origin(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == match self {
            DecodedImageOutput::Compact(image) => compact_image_geometry(image).3,
            DecodedImageOutput::Wide(image) => typed_image_geometry(image).3,
        },
    ))]
    pub const fn y_origin(&self) -> u32 {
        match self {
            Self::Compact(image) => image.y_origin(),
            Self::Wide(image) => image.y_origin(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(value =>
        ensures value == match self {
            DecodedImageOutput::Compact(image) => compact_image_components(image).len(),
            DecodedImageOutput::Wide(image) => typed_image_components(image).len(),
        },
    ))]
    pub fn component_count(&self) -> usize {
        match self {
            Self::Compact(image) => image.components().len(),
            Self::Wide(image) => image.components().len(),
        }
    }

    pub const fn is_compact(&self) -> bool {
        matches!(self, Self::Compact(_))
    }

    pub const fn as_compact(&self) -> Option<&CompactImage> {
        match self {
            Self::Compact(image) => Some(image),
            Self::Wide(_) => None,
        }
    }

    pub const fn as_compact_mut(&mut self) -> Option<&mut CompactImage> {
        match self {
            Self::Compact(image) => Some(image),
            Self::Wide(_) => None,
        }
    }

    pub const fn as_wide(&self) -> Option<&TypedImage> {
        match self {
            Self::Compact(_) => None,
            Self::Wide(image) => Some(image),
        }
    }
}
