//! Actual color header metadata and complete borrowed ICC-byte copying.

use super::*;

verus! {

pub type Part2ColorSpecification = (
    crate::jp2::ColorMethod,
    u8,
    u8,
    Option<Seq<u8>>,
    Option<crate::jp2::EnumeratedColorParameters>,
);

#[verifier::opaque]
pub open spec fn part2_validate_color_specification_prefix(input: Part2BoxReference, base: u64)
    -> Result<(), crate::DecodeError>
{
    if input.1.len() < 3 {
        Err(part2_image_box_error(base, input.0, crate::MalformedKind::InvalidBoxLength))
    } else { Ok(()) }
}

pub open spec fn part2_parse_enumerated_color_parameters(
    payload: Seq<u8>, color_space: u32,
) -> Option<crate::jp2::EnumeratedColorParameters> {
    if color_space == crate::jp2::ENUMERATED_CIELAB && payload.len() == 35 {
        Some(crate::jp2::EnumeratedColorParameters::CieLab(
            crate::jp2::CieLabParameters {
                rl: part2_box_u32([payload[7], payload[8], payload[9], payload[10]]),
                ol: part2_box_u32([payload[11], payload[12], payload[13], payload[14]]),
                ra: part2_box_u32([payload[15], payload[16], payload[17], payload[18]]),
                oa: part2_box_u32([payload[19], payload[20], payload[21], payload[22]]),
                rb: part2_box_u32([payload[23], payload[24], payload[25], payload[26]]),
                ob: part2_box_u32([payload[27], payload[28], payload[29], payload[30]]),
                il: part2_box_u32([payload[31], payload[32], payload[33], payload[34]]),
            },
        ))
    } else if color_space == crate::jp2::ENUMERATED_CIEJAB && payload.len() == 31 {
        Some(crate::jp2::EnumeratedColorParameters::CieJab(
            crate::jp2::CieJabParameters {
                rj: part2_box_u32([payload[7], payload[8], payload[9], payload[10]]),
                oj: part2_box_u32([payload[11], payload[12], payload[13], payload[14]]),
                ra: part2_box_u32([payload[15], payload[16], payload[17], payload[18]]),
                oa: part2_box_u32([payload[19], payload[20], payload[21], payload[22]]),
                rb: part2_box_u32([payload[23], payload[24], payload[25], payload[26]]),
                ob: part2_box_u32([payload[27], payload[28], payload[29], payload[30]]),
            },
        ))
    } else {
        None
    }
}

#[verifier::opaque]
pub open spec fn part2_parse_color_specification(input: Part2BoxReference, base: u64)
    -> Result<Part2ColorSpecification, crate::DecodeError>
{
    let payload = input.1;
    if payload.len() < 3 { Err(part2_image_box_error(base, input.0, crate::MalformedKind::InvalidBoxLength)) }
    else {
        let length = (payload.len() - 3) as nat;
        if length > u64::MAX as nat {
            Err(crate::DecodeError::MalformedInput { offset: base, kind: crate::MalformedKind::ArithmeticOverflow })
        } else if payload[0] == 1 {
            if payload.len() < 7 {
                Err(part2_image_box_error(base, input.0, crate::MalformedKind::InvalidBoxLength))
            } else {
                let color_space = part2_box_u32([payload[3], payload[4], payload[5], payload[6]]);
                if payload.len() != 7 {
                    match part2_parse_enumerated_color_parameters(payload, color_space) {
                        Some(params) => Ok((crate::jp2::ColorMethod::Enumerated { color_space },
                            payload[1], payload[2], None, Some(params))),
                        None => Err(part2_image_box_error(base, input.0, crate::MalformedKind::InvalidBoxLength)),
                    }
                } else {
                    Ok((crate::jp2::ColorMethod::Enumerated { color_space },
                        payload[1], payload[2], None, None))
                }
            }
        } else if payload[0] == 2 || payload[0] == 3 {
            if length == 0 { Err(part2_image_box_error(base, input.0, crate::MalformedKind::InvalidBoxLength)) }
            else { Ok((if payload[0] == 2 { crate::jp2::ColorMethod::RestrictedIcc { profile_bytes: length as u64 } }
                else { crate::jp2::ColorMethod::AnyIcc { profile_bytes: length as u64 } },
                payload[1], payload[2], Some(payload.subrange(3, payload.len() as int)), None)) }
        } else { Err(part2_image_box_error(base, input.0, crate::MalformedKind::InvalidColorSpecification)) }
    }
}

}
