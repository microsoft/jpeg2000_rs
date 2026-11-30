use super::{
    DecodeError, DecodeOptions, DecodeSelection, ImageSize, MalformedKind, ResourceLimits,
    SelectionError, TileSelection, TypedComponent, TypedImage, TypedSamples, ValidatedSelection,
    arithmetic_overflow, ceil_div_u32, codestream, decode_codestream, decode_layout_selected,
    invalid_decode, jp2, typed_layout, validate_selection,
};
#[cfg(verus_keep_ghost)]
use super::{associated_typed_outcome, color_selection_outcome, validated_selection_view};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_color_selection_cold_result(
        input@, limits, crate::options::decode_selection_view(requested), color_selection_outcome(result)),
        color_selection_outcome(result) != Err(DecodeError::AllocationFailed) ==>
            color_selection_outcome(result) == crate::specs::part2_color_selection_raw(
                input@, limits, crate::options::decode_selection_view(requested)),
))]
pub(super) fn color_selection(
    input: &[u8],
    requested: &DecodeSelection,
    limits: &ResourceLimits,
) -> Result<(DecodeSelection, [u32; 4]), DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::decoder_layout_errors_known();
        crate::specs::part2_color_selection_raw_unfold(input@, limits, crate::options::decode_selection_view(requested));
    }
    let parsed = codestream::parse_layout(input, limits);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_color_selection_cold_actual(
            input@, limits, crate::options::decode_selection_view(requested), codestream::complete_layout_outcome(parsed));
    }
    let layout = parsed?;
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::decoder_layout_input_matches_raw(&layout);
        codestream::decoder_layout_input_fields(&layout);
        codestream::selection_geometry_known_fields(&layout.info.image_size);
    }
    let size = &layout.info.image_size;
    let result = color_selection_for_size(size, requested);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_color_selection_cold_observed(input@, limits,
            crate::options::decode_selection_view(requested), codestream::complete_layout_outcome(parsed),
            color_selection_outcome(result));
    }
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_color_selection_size_result(crate::codestream::selection_geometry_view(size),
        crate::codestream::image_size_component_infos(size), size.components,
        crate::options::decode_selection_view(requested), color_selection_outcome(result)),
        color_selection_outcome(result) != Err(DecodeError::AllocationFailed) ==>
            color_selection_outcome(result) == crate::specs::part2_color_selection_requested(
                crate::codestream::selection_geometry_view(size), crate::codestream::image_size_component_infos(size),
                size.components, crate::options::decode_selection_view(requested)),
))]
pub(super) fn color_selection_for_size(
    size: &ImageSize,
    requested: &DecodeSelection,
) -> Result<(DecodeSelection, [u32; 4]), DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! { crate::codestream::selection_geometry_known_fields(size); }
    let selected = validate_selection(size, requested);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_color_selection_size_actual(crate::codestream::selection_geometry_view(size),
            crate::codestream::image_size_component_infos(size), size.components,
            crate::options::decode_selection_view(requested), super::validated_selection_outcome(selected));
    }
    let validated = selected?;
    color_selection_from_validated(size, validated)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == crate::specs::part2_color_context_padding(target, sampling, registration),
))]
fn component_context_padding(
    target: u32,
    sampling: u8,
    registration: u16,
) -> Result<u32, DecodeError> {
    if sampling == 0 {
        return Err(invalid_decode());
    }
    let predecessor =
        crate::refinement::crg_component_predecessor(target, u32::from(sampling), registration);
    let coded = predecessor
        .checked_mul(u64::from(sampling))
        .ok_or_else(arithmetic_overflow)?;
    let padding = u64::from(target)
        .checked_sub(coded)
        .ok_or_else(arithmetic_overflow)?;
    u32::try_from(padding).map_err(|_| arithmetic_overflow())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures color_selection_outcome(result) == crate::specs::part2_color_selection_context(
        size.x_origin, size.y_origin, crate::codestream::image_size_component_infos(size), size.components,
        validated_selection_view(validated),
    ),
))]
pub(super) fn color_selection_from_validated(
    size: &ImageSize,
    validated: ValidatedSelection,
) -> Result<(DecodeSelection, [u32; 4]), DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! { reveal(crate::specs::part2_color_target); }
    let discard_levels = validated.discard_levels;
    if discard_levels >= 32 {
        return Err(DecodeError::InvalidSelection {
            reason: SelectionError::ReductionTooLarge,
        });
    }
    let scale = 1_u32 << u32::from(discard_levels);
    let target = [
        ceil_div_u32(validated.region[0], scale)?,
        ceil_div_u32(validated.region[1], scale)?,
        ceil_div_u32(validated.region[2], scale)?,
        ceil_div_u32(validated.region[3], scale)?,
    ];
    let mut horizontal = 0_u32;
    let mut vertical = 0_u32;
    let mut component = 0_u16;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(scale == 1u32 << (discard_levels as u32));
        assert(crate::specs::part2_selection_ceil(validated.region[0], scale) == Ok(target[0]));
        assert(crate::specs::part2_selection_ceil(validated.region[1], scale) == Ok(target[1]));
        assert(crate::specs::part2_selection_ceil(validated.region[2], scale) == Ok(target[2]));
        assert(crate::specs::part2_selection_ceil(validated.region[3], scale) == Ok(target[3]));
        assert(target@ =~= seq![target[0], target[1], target[2], target[3]]);
        assert(crate::specs::part2_color_target(validated.region@, discard_levels) == Ok(target@));
        crate::proofs::production_impl::production_color_sampling_empty(
            crate::codestream::image_size_component_infos(size), size.components, target@);
    }
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant component <= size.components,
            validated.discard_levels < 32,
            discard_levels == validated.discard_levels,
            scale == 1u32 << (discard_levels as u32),
            crate::specs::part2_color_target(validated.region@, discard_levels) == Ok(target@),
            crate::specs::part2_color_sampling_prefix(
                crate::codestream::image_size_component_infos(size), size.components, target@, component as nat,
            ) == Ok((horizontal, vertical)),
            decreases size.components - component,
        )
    )]
    while component < size.components {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::proofs::production_impl::production_color_sampling_step(
                crate::codestream::image_size_component_infos(size), size.components, target@, component as nat);
            crate::proofs::production_impl::production_color_sampling_error_guard(
                crate::codestream::image_size_component_infos(size), size.components, target@, component as nat + 1, size.components as nat);
        }
        let info = codestream::image_component_info(size, component)?;
        horizontal = horizontal.max(component_context_padding(
            target[0],
            info.x_subsampling,
            info.x_registration,
        )?);
        vertical = vertical.max(component_context_padding(
            target[1],
            info.y_subsampling,
            info.y_registration,
        )?);
        component = component.checked_add(1).ok_or_else(arithmetic_overflow)?;
    }
    let x0 = validated.region[0]
        .saturating_sub(horizontal.saturating_mul(scale))
        .max(size.x_origin);
    let y0 = validated.region[1]
        .saturating_sub(vertical.saturating_mul(scale))
        .max(size.y_origin);
    // Retain resampling context across ROI/tile boundaries; validate the original selection first.
    let expanded = crate::options::selection_from_parts(
        TileSelection::All,
        Some(crate::ImageRegion {
            x: x0,
            y: y0,
            width: validated.region[2]
                .checked_sub(x0)
                .ok_or_else(arithmetic_overflow)?,
            height: validated.region[3]
                .checked_sub(y0)
                .ok_or_else(arithmetic_overflow)?,
        }),
        discard_levels,
    );
    Ok((expanded, target))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(result =>
        ensures crate::specs::part2_color_selected_storage_result(crate::specs::Part2ColorConvertContext {
            image:crate::image::typed_image_value_view(*image),method:crate::jp2::color_specification_method(color),
            bytes:crate::limits::resource_decoded_bytes_limit(limits),work:crate::limits::resource_work_limit(limits),
        },target,crate::color::converted_image_result(result)),
        result!=Err(DecodeError::AllocationFailed) ==> crate::color::converted_image_result(result) == crate::specs::color_convert_selected(
            crate::image::typed_image_component_views(image), crate::image::typed_image_definition_views(image),
            crate::image::typed_image_geometry(image), crate::jp2::color_specification_method(color), target,
            crate::limits::resource_decoded_bytes_limit(limits), crate::limits::resource_work_limit(limits),
        ),
    )
)]
pub(super) fn convert_selected_color(
    image: &TypedImage,
    color: &jp2::ColorSpecification,
    target: [u32; 4],
    limits: &ResourceLimits,
) -> Result<crate::color::ConvertedImage, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost context=crate::specs::Part2ColorConvertContext {image:crate::image::typed_image_value_view(*image),
            method:crate::jp2::color_specification_method(color),bytes:crate::limits::resource_decoded_bytes_limit(limits),
            work:crate::limits::resource_work_limit(limits)};
    }
    #[cfg(verus_keep_ghost)]
    proof! {crate::specs::part2_color_selected_storage_normal(context,target);}
    let conversion = crate::color::convert_jp2_color(image, color, limits);
    #[cfg(verus_keep_ghost)]
    proof! {if let Err(error)=conversion {crate::specs::part2_color_selected_storage_convert_error(context,target,error);}}
    let converted = conversion?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {let ghost converted_source=crate::color::converted_image_model(&converted);}
    let x = target[0]
        .checked_sub(image.x_origin())
        .ok_or_else(invalid_decode)?;
    let y = target[1]
        .checked_sub(image.y_origin())
        .ok_or_else(invalid_decode)?;
    let width = target[2]
        .checked_sub(target[0])
        .ok_or_else(invalid_decode)?;
    let height = target[3]
        .checked_sub(target[1])
        .ok_or_else(invalid_decode)?;
    let result = converted.crop(x, y, width, height);
    #[cfg(verus_keep_ghost)]
    proof! {crate::specs::part2_color_selected_storage_crop_actual(context,target,converted_source,crate::color::converted_image_result(result));}
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_associated_output_result(crate::image::typed_image_value_view(decoded),jp2::associated_header_option(header),
        crate::limits::resource_component_limit(limits),crate::limits::resource_decoded_bytes_limit(limits),associated_typed_outcome(result)),
    associated_typed_outcome(result)!=Err(DecodeError::AllocationFailed) ==> associated_typed_outcome(result) == crate::specs::part2_apply_associated_output(
        crate::image::typed_image_value_view(decoded), jp2::associated_header_option(header),
        crate::limits::resource_component_limit(limits), crate::limits::resource_decoded_bytes_limit(limits),
    ),
    match result { Err(_) => true, Ok(output) => output.1 == header },
))]
pub(super) fn apply_associated_output<'a>(
    decoded: TypedImage,
    header: Option<&'a jp2::Jp2Header>,
    limits: &ResourceLimits,
) -> Result<(TypedImage, Option<&'a jp2::Jp2Header>), DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {let ghost source=crate::image::typed_image_value_view(decoded);}
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(associated_typed_outcome);
        crate::specs::part2_associated_output_normal(source,jp2::associated_header_option(header),
            crate::limits::resource_component_limit(limits),crate::limits::resource_decoded_bytes_limit(limits));
    }
    let image = match header {
        Some(header) => {
            let result = apply_jp2_output(decoded, header, limits);
            #[cfg(verus_keep_ghost)]
            proof! {
                if let Err(error)=result {
                    crate::specs::part2_associated_output_error(source,jp2::associated_header_view(header),
                        crate::limits::resource_component_limit(limits),crate::limits::resource_decoded_bytes_limit(limits),error);
                }
            }
            result?
        }
        None => decoded,
    };
    Ok((image, header))
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_color_associated_storage_result(crate::image::typed_image_value_view(*image),
        jp2::associated_header_option(header),Some(target),crate::limits::resource_decoded_bytes_limit(limits),
        crate::limits::resource_work_limit(limits),crate::color::converted_image_result(result)),
    result!=Err(DecodeError::AllocationFailed) ==> crate::color::converted_image_result(result) == crate::specs::part2_convert_associated_selected(
        crate::image::typed_image_value_view(*image), jp2::associated_header_option(header), target,
        crate::limits::resource_decoded_bytes_limit(limits), crate::limits::resource_work_limit(limits),
    ),
))]
pub(super) fn convert_associated_selected_color(
    image: &TypedImage,
    header: Option<&jp2::Jp2Header>,
    target: [u32; 4],
    limits: &ResourceLimits,
) -> Result<crate::color::ConvertedImage, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {crate::specs::part2_color_associated_storage_normal(crate::image::typed_image_value_view(*image),jp2::associated_header_option(header),
    Some(target),crate::limits::resource_decoded_bytes_limit(limits),crate::limits::resource_work_limit(limits));}
    let header = match header {
        Some(header) => header,
        None => {
            return Err(DecodeError::MalformedInput {
                offset: 0,
                kind: MalformedKind::MissingRequiredStructure,
            });
        }
    };
    let result = convert_selected_color(image, &header.color, target, limits);
    #[cfg(verus_keep_ghost)]
    proof! {crate::specs::part2_color_associated_storage_actual(crate::image::typed_image_value_view(*image),jp2::associated_header_view(header),Some(target),
    crate::limits::resource_decoded_bytes_limit(limits),crate::limits::resource_work_limit(limits),crate::color::converted_image_result(result));}
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_color_associated_storage_result(crate::image::typed_image_value_view(*image),jp2::associated_header_option(header),
        None,crate::limits::resource_decoded_bytes_limit(limits),crate::limits::resource_work_limit(limits),crate::color::converted_image_result(result)),
    result!=Err(DecodeError::AllocationFailed) ==> crate::color::converted_image_result(result) == crate::specs::part2_convert_associated(
        crate::image::typed_image_value_view(*image), jp2::associated_header_option(header),
        crate::limits::resource_decoded_bytes_limit(limits), crate::limits::resource_work_limit(limits),
    ),
))]
pub(super) fn convert_associated_color(
    image: &TypedImage,
    header: Option<&jp2::Jp2Header>,
    limits: &ResourceLimits,
) -> Result<crate::color::ConvertedImage, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {crate::specs::part2_color_associated_storage_normal(crate::image::typed_image_value_view(*image),jp2::associated_header_option(header),
    None,crate::limits::resource_decoded_bytes_limit(limits),crate::limits::resource_work_limit(limits));}
    let header = match header {
        Some(header) => header,
        None => {
            return Err(DecodeError::MalformedInput {
                offset: 0,
                kind: MalformedKind::MissingRequiredStructure,
            });
        }
    };
    let result = crate::color::convert_jp2_color(image, &header.color, limits);
    #[cfg(verus_keep_ghost)]
    proof! {crate::specs::part2_color_associated_storage_actual(crate::image::typed_image_value_view(*image),jp2::associated_header_view(header),None,
    crate::limits::resource_decoded_bytes_limit(limits),crate::limits::resource_work_limit(limits),crate::color::converted_image_result(result));}
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_selected_output_result(crate::image::typed_image_value_view(decoded),jp2::associated_header_option(header),target,
        crate::limits::resource_component_limit(limits),crate::limits::resource_decoded_bytes_limit(limits),crate::limits::resource_work_limit(limits),crate::color::converted_image_result(result)),
    crate::color::converted_image_result(result)!=Err(DecodeError::AllocationFailed) ==> crate::color::converted_image_result(result) == crate::specs::part2_finish_associated_selected_output(
        crate::image::typed_image_value_view(decoded), jp2::associated_header_option(header), target,
        crate::limits::resource_component_limit(limits), crate::limits::resource_decoded_bytes_limit(limits),
        crate::limits::resource_work_limit(limits),
    ),
))]
pub(super) fn finish_associated_selected_output(
    decoded: TypedImage,
    header: Option<&jp2::Jp2Header>,
    target: [u32; 4],
    limits: &ResourceLimits,
) -> Result<crate::color::ConvertedImage, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {let ghost source=crate::image::typed_image_value_view(decoded);}
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_selected_output_normal(source,jp2::associated_header_option(header),target,
            crate::limits::resource_component_limit(limits),crate::limits::resource_decoded_bytes_limit(limits),crate::limits::resource_work_limit(limits));
    }
    let output = apply_associated_output(decoded, header, limits);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Err(error)=output {
            crate::specs::part2_selected_output_error(source,jp2::associated_header_option(header),target,
                crate::limits::resource_component_limit(limits),crate::limits::resource_decoded_bytes_limit(limits),crate::limits::resource_work_limit(limits),error);
        }
    }
    let (mapped, header) = output?;
    let converted = convert_associated_selected_color(&mapped, header, target, limits);
    #[cfg(verus_keep_ghost)]
    proof! {crate::specs::part2_selected_output_converted_actual(source,jp2::associated_header_option(header),target,
    crate::limits::resource_component_limit(limits),crate::limits::resource_decoded_bytes_limit(limits),crate::limits::resource_work_limit(limits),
    (crate::image::typed_image_value_view(mapped),jp2::associated_header_option(header)),crate::color::converted_image_result(converted));}
    converted
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_jpx_cold_result(
        jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options),
        associated_typed_outcome(result)),
    result.is_ok() ==> associated_typed_outcome(result) == crate::specs::part2_decode_jpx_codestream(
        jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options)),
    associated_typed_outcome(result) != Err(DecodeError::AllocationFailed) ==>
        associated_typed_outcome(result) == crate::specs::part2_decode_jpx_codestream(
            jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options)),
    match result {
        Err(_) => true,
        Ok(output) => output.1 == jp2::jpx_file_associated_header_reference(file, codestream_index),
    },
))]
pub(crate) fn decode_jpx_file<'a>(
    file: &'a jp2::Jp2File<'_>,
    codestream_index: usize,
    options: &DecodeOptions,
) -> Result<(TypedImage, Option<&'a jp2::Jp2Header>), DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(associated_typed_outcome);
        codestream::complete_codestream_info_errors_known();
        jp2::jpx_file_associated_header_reference_unfold(file, codestream_index);
        crate::specs::part2_decode_jpx_codestream_unfold(
            jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options));
        crate::specs::part2_jpx_cold_normal(
            jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options));
    }
    if !file.file_type().is_jpx_compatible() {
        return Err(DecodeError::malformed(0, MalformedKind::InvalidProfile));
    }

    #[cfg(any())]
    fn decode_jpx_file_selected<'a>(
        file: &'a jp2::Jp2File<'_>,
        codestream_index: usize,
        options: &DecodeOptions,
        selection: &DecodeSelection,
    ) -> Result<(TypedImage, Option<&'a jp2::Jp2Header>), DecodeError> {
        if !file.file_type().is_jpx_compatible() {
            return Err(DecodeError::malformed(0, MalformedKind::InvalidProfile));
        }
        let selected = file.codestream(codestream_index)?;
        let associated_header = Some(jp2::associated_header_for_codestream(
            selected,
            file.header(),
        )?);
        let layout = codestream::parse_layout(selected.data(), options.limits())?;
        if let Some(header) = associated_header {
            jp2::validate_selected_header(header, &layout.info, selected.box_header().offset())?;
        }
        let decoded = typed_layout(
            &layout,
            decode_layout_selected(&layout, selection, options.limits())?,
            selection.discard_levels(),
            options.limits(),
        )?;
        apply_associated_output(decoded, associated_header, options.limits())
    }
    let selected = file.codestream(codestream_index)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        jp2::codestream_source_known_fields(selected);
        crate::specs::part2_decode_jpx_source_unfold(
            jp2::codestream_source_view(selected), jp2::jpx_file_decode_view(file).2,
            crate::options::decode_options_limits(options));
    }
    let associated_header = Some(jp2::associated_header_for_codestream(
        selected,
        file.header(),
    )?);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_decode_jpx_associated_unfold(
            jp2::codestream_source_view(selected), jp2::associated_header_view(associated_header.unwrap()),
            crate::options::decode_options_limits(options));
    }
    let info = match codestream::parse(selected.data(), options.limits()) {
        Ok(info) => info,
        Err(error) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::part2_jpx_cold_info_error(
                    jp2::jpx_file_decode_view(file), codestream_index,
                    crate::options::decode_options_limits(options), jp2::codestream_source_view(selected),
                    jp2::associated_header_view(associated_header.unwrap()), error);
            }
            return Err(error);
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::complete_codestream_info_known_fields(&info);
    }
    if let Some(header) = associated_header {
        jp2::validate_selected_header(header, &info, selected.box_header().offset())?;
    }
    let decoded_result = decode_codestream(selected.data(), options);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_jpx_cold_image_actual(
            jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options),
            jp2::codestream_source_view(selected), jp2::associated_header_view(associated_header.unwrap()),
            codestream::complete_codestream_info_view(&info), crate::image::decoded_typed_image_outcome(decoded_result));
    }
    let decoded = decoded_result?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {let ghost output_source=crate::image::typed_image_value_view(decoded);}
    let output = apply_associated_output(decoded, associated_header, options.limits());
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Err(error)=output {
            crate::specs::part2_jpx_cold_output_error(jp2::jpx_file_decode_view(file),codestream_index,crate::options::decode_options_limits(options),
                jp2::codestream_source_view(selected),jp2::associated_header_view(associated_header.unwrap()),
                codestream::complete_codestream_info_view(&info),output_source,error);
        }
    }
    output
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_jpx_selected_cold_result(
        jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options),
        crate::options::decode_selection_view(selection), associated_typed_outcome(result)),
    result.is_ok() ==> associated_typed_outcome(result) == crate::specs::part2_decode_jpx_selected_file(
        jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options),
        crate::options::decode_selection_view(selection)),
    associated_typed_outcome(result) != Err(DecodeError::AllocationFailed) ==>
        associated_typed_outcome(result) == crate::specs::part2_decode_jpx_selected_file(
            jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options),
            crate::options::decode_selection_view(selection)),
    match result {
        Err(_) => true,
        Ok(output) => output.1 == jp2::jpx_file_associated_header_reference(file, codestream_index),
    },
))]
pub(super) fn decode_jpx_file_selected<'a>(
    file: &'a jp2::Jp2File<'_>,
    codestream_index: usize,
    options: &DecodeOptions,
    selection: &DecodeSelection,
) -> Result<(TypedImage, Option<&'a jp2::Jp2Header>), DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(associated_typed_outcome);
        codestream::decoder_layout_errors_known();
        jp2::jpx_file_associated_header_reference_unfold(file, codestream_index);
        crate::specs::part2_decode_jpx_selected_file_unfold(jp2::jpx_file_decode_view(file), codestream_index,
            crate::options::decode_options_limits(options), crate::options::decode_selection_view(selection));
        crate::specs::part2_jpx_selected_cold_normal(jp2::jpx_file_decode_view(file), codestream_index,
            crate::options::decode_options_limits(options), crate::options::decode_selection_view(selection));
        reveal(crate::specs::part2_decode_layout_selected);
        reveal(crate::specs::part2_typed_layout);
    }
    if !file.file_type().is_jpx_compatible() {
        return Err(DecodeError::malformed(0, MalformedKind::InvalidProfile));
    }
    let selected = file.codestream(codestream_index)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        jp2::codestream_source_known_fields(selected);
        jp2::associated_header_reference_selectors(selected, jp2::jpx_file_header_reference(file));
    }
    let associated_header = match selected.codestream_header() {
        Some(association) => match association.parsed_header() {
            Some(header) => Some(header),
            None => {
                return Err(DecodeError::malformed(
                    association.box_header().offset(),
                    MalformedKind::MissingRequiredStructure,
                ));
            }
        },
        None => Some(file.header()),
    };
    let parsed = codestream::parse_layout(selected.data(), options.limits());
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_jpx_selected_cold_actual(
            jp2::jpx_file_decode_view(file), codestream_index, crate::options::decode_options_limits(options),
            crate::options::decode_selection_view(selection), jp2::codestream_source_view(selected),
            jp2::associated_header_view(associated_header.unwrap()), codestream::complete_layout_outcome(parsed));
    }
    let layout = parsed?;
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::decoder_layout_input_matches_raw(&layout);
        codestream::decoder_layout_input_fields(&layout);
        codestream::decoder_layout_main_info_matches_raw(&layout);
        codestream::complete_codestream_info_known_fields(&layout.info);
    }
    if let Some(header) = associated_header {
        jp2::validate_selected_header(header, &layout.info, selected.box_header().offset())?;
    }
    let decoded_result = decode_layout_selected(&layout, selection, options.limits());
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Err(error)=decoded_result {
            crate::specs::part2_jpx_selected_decode_error(jp2::jpx_file_decode_view(file),codestream_index,crate::options::decode_options_limits(options),
                crate::options::decode_selection_view(selection),jp2::codestream_source_view(selected),jp2::associated_header_view(associated_header.unwrap()),error);
        }
    }
    let centered = decoded_result?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {let ghost source_image=crate::image::decoded_image_view(centered);}
    let converted = typed_layout(
        &layout,
        centered,
        selection.discard_levels(),
        options.limits(),
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Err(error)=converted {
            if let Ok(raw)=crate::specs::part1_parse_layout(jp2::codestream_source_view(selected).0,crate::options::decode_options_limits(options)) {
                crate::specs::part2_jpx_selected_conversion_error(jp2::jpx_file_decode_view(file),codestream_index,crate::options::decode_options_limits(options),
                    crate::options::decode_selection_view(selection),jp2::codestream_source_view(selected),jp2::associated_header_view(associated_header.unwrap()),raw,source_image,error);
            }
        }
    }
    let decoded = converted?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {let ghost output_source=crate::image::typed_image_value_view(decoded);}
    let output = apply_associated_output(decoded, associated_header, options.limits());
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Err(error)=output {
            if let Ok(raw)=crate::specs::part1_parse_layout(jp2::codestream_source_view(selected).0,crate::options::decode_options_limits(options)) {
                crate::specs::part2_jpx_selected_output_error(jp2::jpx_file_decode_view(file),codestream_index,crate::options::decode_options_limits(options),
                    crate::options::decode_selection_view(selection),jp2::codestream_source_view(selected),jp2::associated_header_view(associated_header.unwrap()),raw,source_image,output_source,error);
            }
        }
    }
    output
}

fn typed_image_has_at_least_256_samples(image: &TypedImage) -> bool {
    let mut total = 0_usize;
    let components = image.components();
    let mut index = 0_usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant index <= components.len(),
            decreases components.len() - index,
        )
    )]
    while index < components.len() {
        let len = match components[index].samples() {
            TypedSamples::Signed(s) => s.len(),
            TypedSamples::Unsigned(s) => s.len(),
        };
        total = total.saturating_add(len);
        if total >= 256 {
            return true;
        }
        index += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_output_storage_result(crate::specs::Part2OutputStorageContext {
        image:crate::image::typed_image_value_view(decoded),header:jp2::output_header_view(header),
        components:crate::limits::resource_component_limit(limits),maximum:crate::limits::resource_decoded_bytes_limit(limits),
    },crate::image::decoded_typed_image_outcome(result)),
    crate::image::decoded_typed_image_outcome(result)!=Err(DecodeError::AllocationFailed) ==> crate::image::decoded_typed_image_outcome(result) == crate::specs::part2_apply_output_header(
        crate::image::typed_image_value_view(decoded), jp2::output_header_view(header),
        crate::limits::resource_component_limit(limits), crate::limits::resource_decoded_bytes_limit(limits),
    ),
))]
pub(super) fn apply_jp2_output(
    decoded: TypedImage,
    header: &jp2::Jp2Header,
    limits: &ResourceLimits,
) -> Result<TypedImage, DecodeError> {
    let image_width = decoded.width();
    let image_height = decoded.height();
    let image_x_origin = decoded.x_origin();
    let image_y_origin = decoded.y_origin();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost decoded_view = crate::image::typed_image_value_view(decoded);
        let ghost input_components = crate::image::typed_components_output_view(crate::image::typed_image_components(&decoded));
        let ghost raw_header = jp2::output_header_view(header);
        let ghost context=crate::specs::Part2OutputStorageContext {
            image:decoded_view,header:raw_header,
            components:crate::limits::resource_component_limit(limits),maximum:crate::limits::resource_decoded_bytes_limit(limits),
        };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(input_components =~= Seq::new(decoded_view.1.len(),
            |i: int| (decoded_view.1[i], decoded_view.2[i])));
        crate::specs::part2_output_storage_normal(context);
    }
    let mut components = if header.component_mappings.is_empty() {
        if !crate::allocation::refusal_active() && typed_image_has_at_least_256_samples(&decoded) {
            let (_, _, _, _, owned_components) = decoded.into_parts();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(crate::image::typed_components_output_view(owned_components@) =~= input_components);
            }
            owned_components
        } else {
            let reserved = if decoded.components().is_empty() {
                Ok(Vec::new())
            } else {
                crate::allocation::empty_with_capacity(decoded.components().len())
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::part2_typed_capacity_observed(crate::specs::Part2TypedCapacityContext::Output {context},
                    crate::allocation::inspection_capacity_outcome(reserved));
                if reserved.is_err(){crate::specs::part2_output_storage_owner_refused(context);}
            }
            let mut copied = reserved?;
            let component_count = decoded.components().len();
            let mut component_index = 0_usize;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant component_index <= component_count,
                    decoded_view == crate::image::typed_image_value_view(decoded),
                    context==(crate::specs::Part2OutputStorageContext {
                        image:decoded_view,header:raw_header,
                        components:crate::limits::resource_component_limit(limits),maximum:crate::limits::resource_decoded_bytes_limit(limits),
                    }),
                    crate::specs::part2_output_storage_result(context,crate::specs::part2_apply_output_header(context.image,context.header,context.components,context.maximum)),
                    component_count == input_components.len(),
                    raw_header == jp2::output_header_view(header),
                    raw_header.1.len() == 0,
                    input_components == crate::image::typed_components_output_view(crate::image::typed_image_components(&decoded)),
                    input_components == Seq::new(decoded_view.1.len(),
                        |i: int| (decoded_view.1[i], decoded_view.2[i])),
                    crate::image::typed_components_output_view(copied@) == input_components.take(component_index as int),
                    decreases component_count - component_index,
                )
            )]
            while component_index < component_count {
                let source = decoded
                    .components()
                    .get(component_index)
                    .ok_or_else(invalid_jp2_output)?;
                let result = copy_typed_component(source);
                #[cfg(verus_keep_ghost)]
                proof! {
                    if let Err(error)=result {
                        crate::specs::part2_output_component_copy_error(context,component_index as nat,crate::image::typed_component_output_view(source),error);
                        crate::specs::part2_output_storage_component_error(context,component_index as nat,crate::image::typed_components_output_view(copied@),error);
                    }
                }
                let component = result?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::proofs::production_impl::production_typed_components_output_push(copied@, component);
                    assert(input_components.take(component_index as int + 1) =~= input_components.take(component_index as int).push(input_components[component_index as int]));
                }
                copied.push(component);
                component_index = component_index
                    .checked_add(1)
                    .ok_or_else(arithmetic_overflow)?;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(crate::image::typed_components_output_view(copied@) =~= input_components);
            }
            copied
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::proofs::production_impl::production_output_mapping_empty(input_components, raw_header);
        }
        let reserved = crate::allocation::empty_with_capacity(header.component_mappings.len());
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::part2_typed_capacity_observed(crate::specs::Part2TypedCapacityContext::Output {context},
                crate::allocation::inspection_capacity_outcome(reserved));
            if reserved.is_err(){crate::specs::part2_output_storage_owner_refused(context);}
        }
        let mut mapped = reserved?;
        #[cfg(verus_keep_ghost)]
        proof! { assert(crate::image::typed_components_output_view(mapped@) =~= Seq::empty()); }
        let mut mapping_index = 0_usize;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant mapping_index <= header.component_mappings.len(),
                context==(crate::specs::Part2OutputStorageContext {
                    image:crate::image::typed_image_value_view(decoded),header:raw_header,
                    components:crate::limits::resource_component_limit(limits),maximum:crate::limits::resource_decoded_bytes_limit(limits),
                }),
                crate::specs::part2_output_storage_result(context,crate::specs::part2_apply_output_header(context.image,context.header,context.components,context.maximum)),
                raw_header == jp2::output_header_view(header),
                raw_header.1.len() > 0,
                input_components == crate::image::typed_components_output_view(crate::image::typed_image_components(&decoded)),
                input_components == Seq::new(crate::image::typed_image_value_view(decoded).1.len(),
                    |i: int| (crate::image::typed_image_value_view(decoded).1[i], crate::image::typed_image_value_view(decoded).2[i])),
                crate::specs::part2_output_mapping_prefix(input_components, raw_header, mapping_index as nat)
                    == Ok(crate::image::typed_components_output_view(mapped@)),
                decreases header.component_mappings.len() - mapping_index,
            )
        )]
        while mapping_index < header.component_mappings.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::proofs::production_impl::production_output_mapping_step(input_components, raw_header, mapping_index as nat);
                crate::proofs::production_impl::production_output_mapping_error(input_components, raw_header, mapping_index as nat + 1, raw_header.1.len());
            }
            let mapping = header
                .component_mappings
                .get(mapping_index)
                .ok_or_else(invalid_jp2_output)?;
            let source = decoded.component(mapping.component)?;
            let component = match mapping.mapping_type {
                jp2::MappingType::Direct => {
                    let result = copy_typed_component(source);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if let Err(error)=result {
                            crate::specs::part2_output_component_copy_error(context,mapping_index as nat,crate::image::typed_component_output_view(source),error);
                            crate::specs::part2_output_storage_component_error(context,mapping_index as nat,crate::image::typed_components_output_view(mapped@),error);
                        }
                    }
                    result?
                }
                jp2::MappingType::Palette { column } => {
                    let palette = header.palette.as_ref().ok_or_else(invalid_jp2_output)?;
                    let result = map_palette_component(source, palette, column);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if let Err(error)=result {
                            crate::specs::part2_output_component_palette_error(context,mapping_index as nat,
                                crate::image::typed_component_output_view(source),crate::jp2::palette_view(palette),column,error);
                            crate::specs::part2_output_storage_component_error(context,mapping_index as nat,
                                crate::image::typed_components_output_view(mapped@),error);
                        }
                    }
                    result?
                }
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::proofs::production_impl::production_typed_components_output_push(mapped@, component);
            }
            mapped.push(component);
            mapping_index = mapping_index
                .checked_add(1)
                .ok_or_else(arithmetic_overflow)?;
        }
        mapped
    };

    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mapped_start = crate::image::typed_components_output_view(components@); }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::proofs::production_impl::production_output_definition_empty(mapped_start, raw_header.2);
    }
    let mut definition_index = 0_usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant definition_index <= header.channel_definition_records.len(),
            decoded_view == crate::image::typed_image_value_view(decoded),
            context==(crate::specs::Part2OutputStorageContext {
                image:decoded_view,header:raw_header,
                components:crate::limits::resource_component_limit(limits),maximum:crate::limits::resource_decoded_bytes_limit(limits),
            }),
            crate::specs::part2_output_storage_result(context,crate::specs::part2_apply_output_header(context.image,context.header,context.components,context.maximum)),
            raw_header == jp2::output_header_view(header),
            input_components == Seq::new(decoded_view.1.len(),
                |i: int| (decoded_view.1[i], decoded_view.2[i])),
            (if raw_header.1.len() == 0 { Ok(input_components) }
                else { crate::specs::part2_output_mapping_prefix(input_components, raw_header, raw_header.1.len()) })
                == Ok(mapped_start),
            crate::specs::part2_output_definition_prefix(mapped_start, raw_header.2, definition_index as nat)
                == Ok(crate::image::typed_components_output_view(components@)),
            decreases header.channel_definition_records.len() - definition_index,
        )
    )]
    while definition_index < header.channel_definition_records.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost previous_components = crate::image::typed_components_output_view(components@); }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::proofs::production_impl::production_output_definition_step(mapped_start, raw_header.2, definition_index as nat);
            crate::proofs::production_impl::production_output_definition_error(mapped_start, raw_header.2, definition_index as nat + 1, raw_header.2.len());
        }
        let record = header
            .channel_definition_records
            .get(definition_index)
            .ok_or_else(invalid_jp2_output)?;
        let component = components
            .get_mut(usize::from(record.channel))
            .ok_or_else(invalid_jp2_output)?;
        let appended = component.try_add_channel_definition(record.definition);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Err(error) = appended {
                if raw_header.1.len() == 0 {
                    assert(input_components.take(input_components.len() as int) =~= input_components);
                }
                crate::specs::part2_output_storage_definition_error(
                    context, mapped_start, definition_index as nat, previous_components, error);
            }
        }
        appended?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let channel = record.channel as int;
            let previous = previous_components[channel];
            let current = crate::image::typed_component_output_view(&components@[channel]);
            assert(current.0 == previous.0);
            assert(current.1 =~= previous.1.push(crate::image::channel_definition_view(record.definition)));
            assert(crate::image::typed_components_output_view(components@) =~= previous_components.update(
                channel, (previous.0, previous.1.push(crate::image::channel_definition_view(record.definition)))));
        }
        definition_index = definition_index
            .checked_add(1)
            .ok_or_else(arithmetic_overflow)?;
    }
    crate::image::typed_image_from_components_with_origin(
        image_width,
        image_height,
        image_x_origin,
        image_y_origin,
        components,
        limits,
    )
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(result =>
        ensures crate::specs::part2_output_copy_result(crate::image::typed_component_output_view(source),crate::image::typed_component_output(result)),
        crate::image::typed_component_output(result)!=Err(DecodeError::AllocationFailed) ==> crate::image::typed_component_output(result)
            == crate::specs::part2_typed_component_copy(crate::image::typed_component_output_view(source)),
    )
)]
pub(super) fn copy_typed_component(source: &TypedComponent) -> Result<TypedComponent, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {let ghost source_value=crate::image::typed_component_output_view(source);}
    let samples = match source.samples() {
        TypedSamples::Signed(source_samples) => {
            let reserved = if source_samples.is_empty() {
                Ok(Vec::new())
            } else {
                crate::allocation::empty_with_capacity(source_samples.len())
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let context=crate::specs::Part2TypedCapacityContext::Copy {source:source_value};
                crate::specs::part2_typed_capacity_observed(context,crate::allocation::inspection_capacity_outcome(reserved));
                if reserved.is_err(){crate::specs::part2_output_copy_refused(source_value);}
            }
            let mut copied = reserved?;
            copied.extend_from_slice(source_samples);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < source_samples.len() implies copied@[i] == source_samples@[i] by {
                    assert(vstd::pervasive::cloned::<i64>(source_samples@[i], copied@[i]));
                }
                assert(copied@ =~= source_samples@);
            }
            TypedSamples::Signed(copied)
        }
        TypedSamples::Unsigned(source_samples) => {
            let reserved = if source_samples.is_empty() {
                Ok(Vec::new())
            } else {
                crate::allocation::empty_with_capacity(source_samples.len())
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let context=crate::specs::Part2TypedCapacityContext::Copy {source:source_value};
                crate::specs::part2_typed_capacity_observed(context,crate::allocation::inspection_capacity_outcome(reserved));
                if reserved.is_err(){crate::specs::part2_output_copy_refused(source_value);}
            }
            let mut copied = reserved?;
            copied.extend_from_slice(source_samples);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| 0 <= i < source_samples.len() implies copied@[i] == source_samples@[i] by {
                    assert(vstd::pervasive::cloned::<u64>(source_samples@[i], copied@[i]));
                }
                assert(copied@ =~= source_samples@);
            }
            TypedSamples::Unsigned(copied)
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(crate::image::typed_samples_view(&samples) == crate::image::typed_component_view(source).samples);
    }
    let mut copied = crate::image::typed_component_from_parts(
        source.width(),
        source.height(),
        source.info(),
        samples,
    );
    let definitions = copied.try_copy_channel_definitions(source);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Err(error) = definitions {
            crate::specs::part2_output_definition_copy_refused(source_value, error);
        }
    }
    definitions?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(crate::image::typed_component_definitions(&copied)
            =~= crate::image::typed_component_definitions(source));
        crate::specs::part2_output_copy_normal(crate::image::typed_component_output_view(source));
    }
    Ok(copied)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(result =>
        ensures crate::specs::part2_palette_component_storage_result(crate::image::typed_component_output_view(source),
            crate::jp2::palette_view(palette),column,crate::image::typed_component_output(result)),
        crate::image::typed_component_output(result) != Err(DecodeError::AllocationFailed) ==>
            crate::image::typed_component_output(result) == crate::specs::part2_palette_component(
            crate::image::typed_component_view(source), crate::jp2::palette_view(palette), column,
        ),
    )
)]
pub(super) fn map_palette_component(
    source: &TypedComponent,
    palette: &jp2::Palette,
    column: u8,
) -> Result<TypedComponent, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_palette_component_storage_normal(crate::image::typed_component_output_view(source),
            crate::jp2::palette_view(palette),column);
    }
    let descriptor = palette
        .columns()
        .get(usize::from(column))
        .ok_or_else(invalid_jp2_output)?;
    let precision = descriptor.precision;
    if precision == 0 || precision > 38 {
        return Err(invalid_jp2_output());
    }
    let sample_count = match source.samples() {
        TypedSamples::Signed(samples) => samples.len(),
        TypedSamples::Unsigned(samples) => samples.len(),
    };
    let signed_capacity = if descriptor.signed && sample_count != 0 {
        crate::allocation::empty_with_capacity(sample_count)
    } else {
        Ok(Vec::new())
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if descriptor.signed {
            crate::specs::part2_typed_capacity_observed(crate::specs::Part2TypedCapacityContext::Palette {
                source:crate::image::typed_component_output_view(source),palette:crate::jp2::palette_view(palette),column,
            },crate::allocation::inspection_capacity_outcome(signed_capacity));
            if signed_capacity.is_err() {
                crate::specs::part2_palette_component_storage_refused(crate::image::typed_component_output_view(source),
                    crate::jp2::palette_view(palette),column);
            }
        }
    }
    let mut signed_samples = signed_capacity?;
    let unsigned_capacity = if descriptor.signed || sample_count == 0 {
        Ok(Vec::new())
    } else {
        crate::allocation::empty_with_capacity(sample_count)
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if !descriptor.signed {
            crate::specs::part2_typed_capacity_observed(crate::specs::Part2TypedCapacityContext::Palette {
                source:crate::image::typed_component_output_view(source),palette:crate::jp2::palette_view(palette),column,
            },crate::allocation::inspection_capacity_outcome(unsigned_capacity));
            if unsigned_capacity.is_err() {
                crate::specs::part2_palette_component_storage_refused(crate::image::typed_component_output_view(source),
                    crate::jp2::palette_view(palette),column);
            }
        }
    }
    let mut unsigned_samples = unsigned_capacity?;
    // Precision was admitted above. Keep empty columns work-free and compute
    // the modulus once, after the active sample reservation.
    let modulus = if sample_count == 0 {
        0
    } else {
        palette_modulus(precision)?
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        if sample_count != 0 {
            assert(2 <= modulus <= 274877906944) by(bit_vector)
                requires 0 < precision <= 38, modulus == 1u64 << precision;
        }
    }
    let mut sample_index = 0_usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::proofs::production_impl::production_palette_samples_empty(
            crate::image::typed_component_view(source).samples, crate::jp2::palette_view(palette), column,
        );
    }
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant sample_index <= sample_count,
            crate::specs::part2_palette_component_storage_result(crate::image::typed_component_output_view(source),
                crate::jp2::palette_view(palette),column,crate::specs::part2_palette_component(
                    crate::image::typed_component_view(source),crate::jp2::palette_view(palette),column)),
            sample_count as nat == crate::specs::part2_typed_sample_count(crate::image::typed_component_view(source).samples),
            column < crate::jp2::palette_view(palette).1.len(),
            *descriptor == crate::jp2::palette_view(palette).1[column as int],
            precision == descriptor.precision, 0 < precision <= 38,
            sample_count != 0 ==> modulus == 1u64 << precision && 2 <= modulus <= 274877906944,
            crate::specs::part2_palette_samples(
                crate::image::typed_component_view(source).samples, crate::jp2::palette_view(palette), column, sample_index as nat,
            ) == Ok(if descriptor.signed {
                crate::specs::Part1TypedSampleSequence::Signed(signed_samples@)
            } else { crate::specs::Part1TypedSampleSequence::Unsigned(unsigned_samples@) }),
            decreases sample_count - sample_index,
        )
    )]
    while sample_index < sample_count {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::proofs::production_impl::production_palette_samples_step(
                crate::image::typed_component_view(source).samples, crate::jp2::palette_view(palette), column, sample_index as nat,
            );
        }
        let index_status = match source.samples() {
            TypedSamples::Signed(samples) => {
                let value = *samples.get(sample_index).ok_or_else(invalid_jp2_output)?;
                u16::try_from(value)
            }
            TypedSamples::Unsigned(samples) => {
                let value = *samples.get(sample_index).ok_or_else(invalid_jp2_output)?;
                u16::try_from(value)
            }
        };
        let palette_index = match index_status {
            Ok(index) => index,
            Err(_) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::proofs::production_impl::production_palette_sample_error(
                        crate::image::typed_component_view(source), crate::jp2::palette_view(palette),
                        column, sample_index, crate::specs::part2_color_input_error(),
                    );
                }
                return Err(invalid_jp2_output());
            }
        };
        if palette_index >= palette.entries() {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::proofs::production_impl::production_palette_sample_error(
                    crate::image::typed_component_view(source), crate::jp2::palette_view(palette),
                    column, sample_index, crate::specs::part2_color_input_error(),
                );
            }
            return Err(invalid_jp2_output());
        }
        let value_status = palette.value(palette_index, column);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Err(error) = value_status {
                crate::proofs::production_impl::production_palette_sample_error(
                    crate::image::typed_component_view(source), crate::jp2::palette_view(palette),
                    column, sample_index, error,
                );
            }
        }
        let value = value_status?;
        if descriptor.signed {
            let half = i64::try_from(modulus.checked_div(2).ok_or_else(arithmetic_overflow)?)
                .map_err(|_| arithmetic_overflow())?;
            let minimum = 0_i64.checked_sub(half).ok_or_else(arithmetic_overflow)?;
            let maximum = half.checked_sub(1).ok_or_else(arithmetic_overflow)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(half == 1i64 << ((precision - 1) as u8)) by(bit_vector)
                    requires 0 < precision <= 38, modulus == 1u64 << precision,
                        half >= 0, half as u64 == modulus / 2;
            }
            if value < minimum || value > maximum {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::proofs::production_impl::production_palette_sample_error(
                        crate::image::typed_component_view(source), crate::jp2::palette_view(palette),
                        column, sample_index, crate::specs::part2_color_input_error(),
                    );
                }
                return Err(invalid_jp2_output());
            }
            signed_samples.push(value);
        } else {
            let maximum = modulus.checked_sub(1).ok_or_else(arithmetic_overflow)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(maximum < 274877906944) by(bit_vector)
                    requires 0 < precision <= 38, maximum == (1u64 << precision) - 1;
                assert(maximum as i64 == ((1i64 << precision) - 1)) by(bit_vector)
                    requires 0 < precision <= 38, maximum == (1u64 << precision) - 1;
            }
            let unsigned_value = match u64::try_from(value) {
                Ok(value) => value,
                Err(_) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        crate::proofs::production_impl::production_palette_sample_error(
                            crate::image::typed_component_view(source), crate::jp2::palette_view(palette),
                            column, sample_index, crate::specs::part2_color_input_error(),
                        );
                    }
                    return Err(invalid_jp2_output());
                }
            };
            if unsigned_value > maximum {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::proofs::production_impl::production_palette_sample_error(
                        crate::image::typed_component_view(source), crate::jp2::palette_view(palette),
                        column, sample_index, crate::specs::part2_color_input_error(),
                    );
                }
                return Err(invalid_jp2_output());
            }
            unsigned_samples.push(unsigned_value);
        }
        sample_index = sample_index
            .checked_add(1)
            .ok_or_else(arithmetic_overflow)?;
    }
    let mut info = source.info();
    info.precision = descriptor.precision;
    info.signed = descriptor.signed;
    let samples = if descriptor.signed {
        TypedSamples::Signed(signed_samples)
    } else {
        TypedSamples::Unsigned(unsigned_samples)
    };
    Ok(crate::image::typed_component_from_parts(
        source.width(),
        source.height(),
        info,
        samples,
    ))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(result => ensures result == crate::specs::part2_palette_modulus(precision),)
)]
pub(super) fn palette_modulus(precision: u8) -> Result<u64, DecodeError> {
    if precision == 0 || precision > 38 {
        return Err(invalid_jp2_output());
    }
    let mut modulus = 1_u64;
    let mut bit = 0_u8;
    #[cfg(verus_keep_ghost)]
    proof! { assert(1u64 << 0u32 == 1) by(bit_vector); }
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant bit <= precision, 0 < precision <= 38,
            modulus == 1u64 << (bit as u32),
            decreases precision - bit,
        )
    )]
    while bit < precision {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(modulus <= 137438953472) by(bit_vector)
                requires bit < 38, modulus == 1u64 << (bit as u32);
            assert(modulus * 2 == 1u64 << ((bit + 1) as u32)) by(bit_vector)
                requires bit < 38, modulus == 1u64 << (bit as u32);
        }
        modulus = modulus.checked_mul(2).ok_or_else(arithmetic_overflow)?;
        bit = bit.checked_add(1).ok_or_else(arithmetic_overflow)?;
    }
    Ok(modulus)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(error => ensures error == crate::specs::part2_color_input_error(),)
)]
pub(super) fn invalid_jp2_output() -> DecodeError {
    DecodeError::MalformedInput {
        offset: 0,
        kind: MalformedKind::ContainerCodestreamMismatch,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codestream::ComponentInfo;
    use crate::image::{ChannelAssociation, ChannelDefinition, ChannelType};
    use crate::jp2::{
        ChannelDefinitionRecord, ColorSpecification, ComponentBitDepth, ImageHeader, Jp2Header,
    };

    fn minimal_jp2_header(width: u32, height: u32, components: u16) -> Jp2Header {
        Jp2Header {
            image: ImageHeader {
                width,
                height,
                components,
                bit_depth: ComponentBitDepth::Uniform {
                    bits: 8,
                    signed: false,
                },
                unknown_color_space: false,
                intellectual_property: false,
            },
            color: ColorSpecification::enumerated(17),
            nested_box_count: 2,
            palette_entries: 0,
            palette_columns: 0,
            component_mapping_entries: 0,
            channel_definitions: 0,
            palette: None,
            component_mappings: Vec::new(),
            channel_definition_records: Vec::new(),
            capture_resolution: None,
            display_resolution: None,
        }
    }

    #[test]
    fn apply_jp2_output_reuses_sample_buffers_zero_copy_and_preserves_refusal_path() {
        let limits = ResourceLimits::default();
        let info = ComponentInfo {
            precision: 8,
            signed: false,
            x_subsampling: 1,
            y_subsampling: 1,
            x_registration: 0,
            y_registration: 0,
        };
        let samples: Vec<u64> = (0_u64..512).collect();
        let original_ptr = samples.as_ptr();
        let comp = TypedComponent::from_parts(32, 16, info, TypedSamples::Unsigned(samples));
        let image = crate::image::typed_image_from_components_with_origin(
            32,
            16,
            4,
            8,
            vec![comp],
            &limits,
        )
        .unwrap();

        let mut header = minimal_jp2_header(32, 16, 1);
        header
            .channel_definition_records
            .push(ChannelDefinitionRecord {
                channel: 0,
                definition: ChannelDefinition::new(
                    ChannelType::Color,
                    ChannelAssociation::Color(1),
                ),
            });

        let applied = apply_jp2_output(image, &header, &limits).unwrap();
        assert_eq!((applied.width(), applied.height()), (32, 16));
        assert_eq!((applied.x_origin(), applied.y_origin()), (4, 8));
        assert_eq!(applied.components()[0].channel_definitions().len(), 1);
        let TypedSamples::Unsigned(out_samples) = applied.components()[0].samples() else {
            panic!("expected unsigned samples");
        };
        assert_eq!(out_samples.as_ptr(), original_ptr);
        assert_eq!(out_samples.len(), 512);

        // Under an active allocation refusal test, the baseline path must still run and refuse.
        let refusal_comp =
            TypedComponent::from_parts(32, 16, info, TypedSamples::Unsigned(vec![7_u64; 512]));
        let refusal_image = crate::image::typed_image_from_components_with_origin(
            32,
            16,
            0,
            0,
            vec![refusal_comp],
            &limits,
        )
        .unwrap();
        let refused = crate::allocation::with_refusal(0, || {
            apply_jp2_output(refusal_image, &header, &limits)
        });
        assert_eq!(refused, Err(DecodeError::AllocationFailed));
    }

    #[test]
    fn copy_typed_component_bulk_copies_signed_and_unsigned() {
        let unsigned_info = ComponentInfo {
            precision: 8,
            signed: false,
            x_subsampling: 1,
            y_subsampling: 1,
            x_registration: 0,
            y_registration: 0,
        };
        let mut unsigned = TypedComponent::from_parts(
            4,
            2,
            unsigned_info,
            TypedSamples::Unsigned(vec![1, 2, 3, 4, 5, 6, 7, 8]),
        );
        unsigned.add_channel_definition(ChannelDefinition::new(
            ChannelType::Color,
            ChannelAssociation::Color(1),
        ));
        let copied_u = copy_typed_component(&unsigned).unwrap();
        assert_eq!(copied_u, unsigned);

        let signed_info = ComponentInfo {
            signed: true,
            ..unsigned_info
        };
        let signed = TypedComponent::from_parts(
            4,
            2,
            signed_info,
            TypedSamples::Signed(vec![-4, -3, -2, -1, 0, 1, 2, 3]),
        );
        let copied_s = copy_typed_component(&signed).unwrap();
        assert_eq!(copied_s, signed);
    }
}
