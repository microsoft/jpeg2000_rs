use jpeg2000_decoder::{
    CompactImage, DecodeError, DecodedImageOutput, ResourceLimits, TypedImage, TypedSamples,
};

#[cfg(test)]
#[path = "../fuzz_targets/structured_framing.rs"]
mod structured_framing_tests;

pub fn resource_limits() -> ResourceLimits {
    ResourceLimits::default()
        .with_maximum_input_bytes(1 << 20)
        .unwrap()
        .with_maximum_metadata_bytes(1 << 20)
        .unwrap()
        .with_maximum_decoded_bytes(4 << 20)
        .unwrap()
        .with_maximum_code_blocks(256)
        .unwrap()
        .with_maximum_packets(4096)
        .unwrap()
        .with_maximum_jpip_fragments(256)
        .unwrap()
        .with_maximum_work_units(1_000_000)
        .unwrap()
}

fn assert_compact_image_eq_typed(compact: &CompactImage, typed: &TypedImage) {
    assert_eq!(compact.width(), typed.width());
    assert_eq!(compact.height(), typed.height());
    assert_eq!(compact.x_origin(), typed.x_origin());
    assert_eq!(compact.y_origin(), typed.y_origin());
    assert_eq!(compact.components().len(), typed.components().len());
    for (c, t) in compact.components().iter().zip(typed.components().iter()) {
        assert_eq!(c.width(), t.width());
        assert_eq!(c.height(), t.height());
        assert_eq!(c.info(), t.info());
        match t.samples() {
            TypedSamples::Signed(expected) => {
                assert_eq!(c.samples().len(), expected.len());
                for (&got, &want) in c.samples().iter().zip(expected.iter()) {
                    assert_eq!(i64::from(got), want);
                }
            }
            TypedSamples::Unsigned(expected) => {
                assert_eq!(c.samples().len(), expected.len());
                for (&got, &want) in c.samples().iter().zip(expected.iter()) {
                    assert_eq!(u64::try_from(got).unwrap(), want);
                }
            }
        }
    }
}

pub fn assert_compact_matches_typed(
    compact: &Result<DecodedImageOutput, DecodeError>,
    typed: &Result<TypedImage, DecodeError>,
) {
    match (compact, typed) {
        (Ok(DecodedImageOutput::Compact(c)), Ok(t)) => assert_compact_image_eq_typed(c, t),
        (Ok(DecodedImageOutput::Wide(w)), Ok(t)) => assert_eq!(w, t),
        (Err(ce), Err(te)) => assert_eq!(ce, te),
        (c, t) => panic!("compact/typed outcome mismatch: compact={c:?}, typed={t:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use jpeg2000_decoder::{
        DecodeOptions, DecodeSelection, decode_codestream, decode_codestream_selected_compact,
        decode_pdf_compatible, decode_pdf_compatible_compact,
    };

    #[test]
    fn fuzz_profile_rejects_large_grid_before_exhausting_process_memory() {
        let input = [
            0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x02, 0x01, 0x00, 0x00,
            0x52, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x01,
            0xcd, 0x00, 0x04, 0x81, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
            0x07, 0x01, 0x01, 0xff, 0x52, 0x00, 0x0c, 0x00, 0x02, 0x00, 0x01, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x01, 0xff, 0x5c, 0x00, 0x04, 0x00, 0x40, 0xff, 0x90, 0x00, 0x0a, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x0f, 0x00, 0x01, 0xff, 0x93, 0x00, 0xff, 0xd9,
        ];
        let options = DecodeOptions::new(resource_limits());
        let typed = decode_codestream(&input, &options);
        assert!(matches!(typed, Err(DecodeError::LimitExceeded { .. })));
        let compact =
            decode_codestream_selected_compact(&input, &options, &DecodeSelection::full_image());
        assert_compact_matches_typed(&compact, &typed);
        let pdf_typed = decode_pdf_compatible(&input, &options, &DecodeSelection::full_image())
            .map(|d| d.image);
        let pdf_compact =
            decode_pdf_compatible_compact(&input, &options, &DecodeSelection::full_image());
        assert_compact_matches_typed(&pdf_compact, &pdf_typed);
    }
}
