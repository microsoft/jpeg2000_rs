#![no_main]

use jpeg2000_decoder::{
    DecodeOptions, DecodeSelection, ImageRegion, codestream,
    decode::{
        decode_progression_prepared_image, derive_component_subbands,
        plan_progression_tile_at_with_component_overrides,
    },
    decode_codestream, decode_codestream_recover_missing_eoc, decode_codestream_selected,
    decode_codestream_selected_compact, decode_pdf_compatible, decode_pdf_compatible_compact,
    packet::decode_progression_tile_packets,
};
use jpeg2000_decoder_fuzz::{assert_compact_matches_typed, resource_limits};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let limits = resource_limits();
    let options = DecodeOptions::new(limits);
    let seed = data.first().copied().unwrap_or(0);
    let full = DecodeSelection::full_image();
    let selection = DecodeSelection::full_image()
        .with_region(ImageRegion::new(
            u32::from(seed & 3),
            u32::from((seed >> 2) & 3),
            u32::from(((seed >> 4) & 3) + 1),
            u32::from(((seed >> 6) & 3) + 1),
        ))
        .with_discard_levels(seed & 3);
    let typed = decode_codestream(data, &options);
    let compact = decode_codestream_selected_compact(data, &options, &full);
    assert_compact_matches_typed(&compact, &typed);
    let sel_typed = decode_codestream_selected(data, &options, &selection);
    let sel_compact = decode_codestream_selected_compact(data, &options, &selection);
    assert_compact_matches_typed(&sel_compact, &sel_typed);
    let pdf_typed = decode_pdf_compatible(data, &options, &full).map(|d| d.image);
    let pdf_compact = decode_pdf_compatible_compact(data, &options, &full);
    assert_compact_matches_typed(&pdf_compact, &pdf_typed);
    let pdf_sel_typed = decode_pdf_compatible(data, &options, &selection).map(|d| d.image);
    let pdf_sel_compact = decode_pdf_compatible_compact(data, &options, &selection);
    assert_compact_matches_typed(&pdf_sel_compact, &pdf_sel_typed);
    let _ = decode_codestream_recover_missing_eoc(data, &options);
    let Ok(layout) = codestream::parse_layout(data, &limits) else {
        return;
    };
    let Some(tile_part) = layout.tile_parts.first() else {
        return;
    };
    let mut component = 0_u16;
    while component < layout.info.image_size.components {
        if let (Ok(style), Ok(quantization)) = (
            tile_part.component_coding_styles.style(component),
            tile_part.component_quantizations.quantization(component),
        ) {
            let _ =
                derive_component_subbands(&layout.info.image_size, style, &quantization, component);
        }
        component += 1;
    }
    let Ok(mut plan) = plan_progression_tile_at_with_component_overrides(
        &layout.info.image_size,
        tile_part.tile_index,
        tile_part.coding_style,
        &tile_part.component_coding_styles,
        &tile_part.component_quantizations,
        &tile_part.roi_shifts,
        &limits,
    ) else {
        return;
    };
    let (grid, precincts) = plan.packet_execution();
    if decode_progression_tile_packets(&layout.tile_parts, grid, precincts, &limits).is_ok() {
        let _ = decode_progression_prepared_image(&layout.info.image_size, &plan, &limits);
    }
});
