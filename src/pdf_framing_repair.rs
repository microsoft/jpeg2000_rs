//! Bounded outer framing repairs for real-world malformed PDF streams.
//!
//! Strictly gated on the original failure error and existing resource limits:
//! - Oversized `jp2c` box length whose payload is a complete codestream ending in EOC.
//! - Single-tile, single-part codestream with oversized `Psot` and missing EOC.
//! - 1-component codestream whose main-header `COD` sets `mct = 1`.

use crate::codestream::{read_u16, read_u32};
use crate::{DecodeError, MalformedKind, Resource, ResourceLimits};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == crate::specs::part2_framing_admit(input_bytes, limits),
))]
fn admit_framing_repair(input_bytes: usize, limits: &ResourceLimits) -> Result<(), DecodeError> {
    let total = input_bytes
        .checked_add(2)
        .ok_or(DecodeError::MalformedInput {
            offset: 0,
            kind: MalformedKind::ArithmeticOverflow,
        })?;
    let total_u64 = total as u64;
    if total_u64 > limits.maximum_input_bytes() {
        return Err(DecodeError::LimitExceeded {
            resource: Resource::InputBytes,
            limit: limits.maximum_input_bytes(),
            actual: total_u64,
        });
    }
    if total_u64 > limits.maximum_decoded_bytes() {
        return Err(DecodeError::LimitExceeded {
            resource: Resource::DecodedBytes,
            limit: limits.maximum_decoded_bytes(),
            actual: total_u64,
        });
    }
    let work = total_u64
        .checked_mul(2)
        .ok_or(DecodeError::MalformedInput {
            offset: 0,
            kind: MalformedKind::ArithmeticOverflow,
        })?;
    if work > limits.maximum_work_units() {
        return Err(DecodeError::LimitExceeded {
            resource: Resource::WorkUnits,
            limit: limits.maximum_work_units(),
            actual: work,
        });
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == crate::specs::part2_framing_is_raw_codestream(input@),
))]
fn is_raw_codestream(input: &[u8]) -> bool {
    input.len() >= 42
        && input[0] == 0xff
        && input[1] == 0x4f
        && input[2] == 0xff
        && input[3] == 0x51
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires input.len() >= 42,
    ensures result == crate::specs::part2_framing_single_tile_siz(input@),
))]
fn single_tile_siz(input: &[u8]) -> bool {
    let xsiz = read_u32([input[8], input[9], input[10], input[11]]);
    let ysiz = read_u32([input[12], input[13], input[14], input[15]]);
    let xosiz = read_u32([input[16], input[17], input[18], input[19]]);
    let yosiz = read_u32([input[20], input[21], input[22], input[23]]);
    let xtsiz = read_u32([input[24], input[25], input[26], input[27]]);
    let ytsiz = read_u32([input[28], input[29], input[30], input[31]]);
    let xtosiz = read_u32([input[32], input[33], input[34], input[35]]);
    let ytosiz = read_u32([input[36], input[37], input[38], input[39]]);
    xtsiz > 0
        && ytsiz > 0
        && xtosiz <= xosiz
        && ytosiz <= yosiz
        && xosiz < xsiz
        && yosiz < ysiz
        && u64::from(xsiz) <= u64::from(xtosiz) + u64::from(xtsiz)
        && u64::from(ysiz) <= u64::from(ytosiz) + u64::from(ytsiz)
}

#[allow(clippy::manual_range_contains)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires input.len() >= 42,
    ensures result == crate::specs::part2_framing_find_cod_mct(input@, 2),
        match result {
            Some(pos) => pos + 8 < input.len() && input@[pos as int + 8] == 1u8,
            None => true,
        },
))]
fn find_cod_mct_offset(input: &[u8]) -> Option<usize> {
    let mut pos = 2_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            2 <= pos <= input.len(),
            crate::specs::part2_framing_find_cod_mct(input@, 2)
                == crate::specs::part2_framing_find_cod_mct(input@, pos as nat),
        decreases input.len() as int - pos,
    ))]
    while input.len() - pos >= 4 {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(crate::specs::part2_framing_find_cod_mct, 1); }
        let m0 = input[pos];
        let m1 = input[pos + 1];
        if m0 != 0xff || m1 == 0x90 {
            return None;
        }
        if m1 < 0x50 || m1 > 0x8f {
            return None;
        }
        let length = usize::from(read_u16([input[pos + 2], input[pos + 3]]));
        if length < 2 {
            return None;
        }
        let next = match (pos + 2).checked_add(length) {
            Some(v) if v <= input.len() => v,
            _ => return None,
        };
        if m1 == 0x52 {
            if length >= 12 && pos + 8 < next && input[pos + 8] == 1 {
                return Some(pos);
            }
            return None;
        }
        pos = next;
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(crate::specs::part2_framing_find_cod_mct, 1); }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::specs::part2_framing_repair_result(
        input@, limits, error, crate::recovery::repair_outcome(result)),
        crate::recovery::repair_outcome(result) != Err(DecodeError::AllocationFailed) ==>
            crate::recovery::repair_outcome(result)
                == crate::specs::part2_framing_repair_value(input@, limits, error),
))]
pub(crate) fn recover_pdf_framing(
    input: &[u8],
    limits: &ResourceLimits,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    let out = recover_pdf_framing_inner(input, limits, error);
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
        crate::specs::part2_framing_repair_framed(input@, limits, error, crate::recovery::repair_outcome(out));
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_framing_repair_value(input@, limits, error)
        || (crate::specs::part2_framing_repair_value(input@, limits, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_pdf_framing_inner(
    input: &[u8],
    limits: &ResourceLimits,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
        reveal(crate::specs::raw_repair_result);
    }
    match error {
        DecodeError::MalformedInput {
            offset,
            kind: MalformedKind::InvalidBoxLength,
        } => {
            let Ok(pos) = usize::try_from(offset) else {
                return Err(error);
            };
            if pos > input.len() || input.len() - pos < 10 {
                return Err(error);
            }
            if input[pos + 4] != b'j'
                || input[pos + 5] != b'p'
                || input[pos + 6] != b'2'
                || input[pos + 7] != b'c'
                || input[pos + 8] != 0xff
                || input[pos + 9] != 0x4f
                || input[input.len() - 2] != 0xff
                || input[input.len() - 1] != 0xd9
            {
                return Err(error);
            }
            let declared = read_u32([input[pos], input[pos + 1], input[pos + 2], input[pos + 3]]);
            if u64::from(declared) <= (input.len() - pos) as u64 {
                return Err(error);
            }
            admit_framing_repair(input.len(), limits)?;
            let mut repaired = crate::allocation::copy_values(input)?;
            repaired[pos] = 0;
            repaired[pos + 1] = 0;
            repaired[pos + 2] = 0;
            repaired[pos + 3] = 0;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(repaired@ =~= crate::specs::part2_framing_zero4(input@, pos as int));
            }
            Ok(repaired)
        }
        DecodeError::MalformedInput {
            offset,
            kind: MalformedKind::InvalidTilePart,
        } => {
            if !is_raw_codestream(input) || !single_tile_siz(input) {
                return Err(error);
            }
            let Ok(pos) = usize::try_from(offset) else {
                return Err(error);
            };
            if pos > input.len() || input.len() - pos < 12 {
                return Err(error);
            }
            if input[pos] != 0xff
                || input[pos + 1] != 0x90
                || input[pos + 2] != 0x00
                || input[pos + 3] != 0x0a
                || input[pos + 4] != 0x00
                || input[pos + 5] != 0x00
                || input[pos + 10] != 0x00
                || input[pos + 11] > 1
                || (input[input.len() - 2] == 0xff && input[input.len() - 1] == 0xd9)
            {
                return Err(error);
            }
            let psot = read_u32([
                input[pos + 6],
                input[pos + 7],
                input[pos + 8],
                input[pos + 9],
            ]);
            if u64::from(psot) <= (input.len() - pos) as u64 {
                return Err(error);
            }
            admit_framing_repair(input.len(), limits)?;
            let mut repaired = crate::recovery::append_eoc(input)?;
            repaired[pos + 6] = 0;
            repaired[pos + 7] = 0;
            repaired[pos + 8] = 0;
            repaired[pos + 9] = 0;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(repaired@ =~= crate::specs::part2_framing_zero4(input@ + seq![0xffu8, 0xd9u8], pos as int + 6));
            }
            Ok(repaired)
        }
        DecodeError::MalformedInput {
            offset: 0,
            kind: MalformedKind::InvalidTransform,
        } => {
            if !is_raw_codestream(input) || input[40] != 0 || input[41] != 1 {
                return Err(error);
            }
            let Some(cod_pos) = find_cod_mct_offset(input) else {
                return Err(error);
            };
            admit_framing_repair(input.len(), limits)?;
            let mut repaired = crate::allocation::copy_values(input)?;
            repaired[cod_pos + 8] = 0;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(repaired@ =~= input@.update(cod_pos as int + 8, 0u8));
            }
            Ok(repaired)
        }
        _ => Err(error),
    }
}
