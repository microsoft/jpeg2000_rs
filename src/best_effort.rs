//! Bounded best-effort outer recovery on top of [`crate::decode_pdf_compatible`].
//!
//! Strictly separate from strict APIs and [`crate::decode_pdf_compatible`] so existing strict and
//! PDF-compatibility rejection contracts remain untouched. Recovers:
//! - Arbitrary trailing bytes after a complete `FF D9` EOC marker.
//! - Oversized SOT `Psot` extending past EOF with missing EOC (including truncated-layer streams).
//! - Truncated packet bodies at EOF (via packet-boundary trimming by default, or per-code-block
//!   partial packet decoding when the opt-in `best-effort-packet-recovery` feature is enabled).
//! - Code-blocks whose header `zero_bitplanes` exceeds subband bitplanes (when the opt-in
//!   `best-effort-packet-recovery` feature is enabled).

use crate::codestream::{read_u16, read_u32};
use crate::{
    DecodeError, DecodeOptions, DecodeSelection, DecodedImageOutput, MalformedKind,
    PdfDecodedImage, PdfReconstructedImage, Resource, ResourceLimits, codestream,
    decode_pdf_compatible, decode_pdf_compatible_compact, decode_pdf_reconstructed,
    inspect_pdf_compatible,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == crate::specs::part2_best_effort_admit(total_bytes, limits),
))]
fn admit_best_effort_repair(
    total_bytes: usize,
    limits: &ResourceLimits,
) -> Result<(), DecodeError> {
    let total_u64 = total_bytes as u64;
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
    ensures result == crate::specs::part2_best_effort_is_jp2_signature(input@),
))]
fn is_jp2_signature(input: &[u8]) -> bool {
    input.len() >= 12
        && input[0] == 0x00
        && input[1] == 0x00
        && input[2] == 0x00
        && input[3] == 0x0c
        && input[4] == b'j'
        && input[5] == b'P'
        && input[6] == b' '
        && input[7] == b' '
        && input[8] == 0x0d
        && input[9] == 0x0a
        && input[10] == 0x87
        && input[11] == 0x0a
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == crate::specs::part2_best_effort_is_jp2_or_raw(input@),
))]
fn is_jp2_or_raw(input: &[u8]) -> bool {
    (input.len() >= 4 && input[0] == 0xff && input[1] == 0x4f) || is_jp2_signature(input)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires input.len() >= 12,
    ensures result == crate::specs::part2_best_effort_find_jp2c(input@, 12),
        match result {
            Some((jp2c_pos, payload_start, lbox, jp2c_end)) =>
                12 <= jp2c_pos
                && jp2c_pos + 8 <= payload_start
                && payload_start <= jp2c_end
                && jp2c_end <= input.len()
                && (lbox == 1u32 ==> jp2c_pos + 16 == payload_start),
            None => true,
        },
))]
fn find_jp2c_box(input: &[u8]) -> Option<(usize, usize, u32, usize)> {
    let mut pos = 12_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            12 <= pos <= input.len(),
            crate::specs::part2_best_effort_find_jp2c(input@, 12)
                == crate::specs::part2_best_effort_find_jp2c(input@, pos as nat),
        decreases input.len() - pos,
    ))]
    while input.len() - pos >= 8 {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(crate::specs::part2_best_effort_find_jp2c, 1); }
        let lbox = read_u32([input[pos], input[pos + 1], input[pos + 2], input[pos + 3]]);
        let is_jp2c = input[pos + 4] == b'j'
            && input[pos + 5] == b'p'
            && input[pos + 6] == b'2'
            && input[pos + 7] == b'c';
        if lbox == 0 {
            if is_jp2c {
                return Some((pos, pos + 8, lbox, input.len()));
            }
            return None;
        }
        if lbox == 1 {
            if input.len() - pos < 16 {
                return None;
            }
            let hi = u64::from(read_u32([
                input[pos + 8],
                input[pos + 9],
                input[pos + 10],
                input[pos + 11],
            ]));
            let lo = u64::from(read_u32([
                input[pos + 12],
                input[pos + 13],
                input[pos + 14],
                input[pos + 15],
            ]));
            let xlbox = (hi << 32) | lo;
            if xlbox < 16 {
                return None;
            }
            let Ok(len) = usize::try_from(xlbox) else {
                return None;
            };
            let end = match pos.checked_add(len) {
                Some(v) if v <= input.len() => v,
                _ => return None,
            };
            if is_jp2c {
                return Some((pos, pos + 16, lbox, end));
            }
            pos = end;
        } else {
            if lbox < 8 {
                return None;
            }
            let Ok(len) = usize::try_from(lbox) else {
                return None;
            };
            let end = match pos.checked_add(len) {
                Some(v) if v <= input.len() => v,
                _ => return None,
            };
            if is_jp2c {
                return Some((pos, pos + 8, lbox, end));
            }
            pos = end;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(crate::specs::part2_best_effort_find_jp2c, 1); }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires pos + 8 <= buf.len(),
    ensures final(buf)@ == crate::specs::part2_best_effort_put8(old(buf)@, pos as int, value),
))]
fn put_u64_be(buf: &mut [u8], pos: usize, value: u64) {
    buf[pos] = ((value >> 56) & 0xff) as u8;
    buf[pos + 1] = ((value >> 48) & 0xff) as u8;
    buf[pos + 2] = ((value >> 40) & 0xff) as u8;
    buf[pos + 3] = ((value >> 32) & 0xff) as u8;
    buf[pos + 4] = ((value >> 24) & 0xff) as u8;
    buf[pos + 5] = ((value >> 16) & 0xff) as u8;
    buf[pos + 6] = ((value >> 8) & 0xff) as u8;
    buf[pos + 7] = (value & 0xff) as u8;
}

#[allow(clippy::manual_range_contains)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires input.len() >= 4 && input@[0] == 0xffu8 && input@[1] == 0x4fu8,
    ensures result == crate::specs::part2_best_effort_can_append_eoc(input@, 2, false),
))]
fn can_append_missing_eoc(input: &[u8]) -> bool {
    let mut pos = 2_usize;
    let mut saw_sot = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            2 <= pos <= input.len(),
            crate::specs::part2_best_effort_can_append_eoc(input@, 2, false)
                == crate::specs::part2_best_effort_can_append_eoc(input@, pos as nat, saw_sot),
        decreases input.len() - pos,
    ))]
    while pos < input.len() {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(crate::specs::part2_best_effort_can_append_eoc, 1); }
        if input.len() - pos < 4 {
            return false;
        }
        let m0 = input[pos];
        let m1 = input[pos + 1];
        if m0 != 0xff {
            return false;
        }
        if m1 == 0x90 {
            if input.len() - pos < 12 {
                return false;
            }
            let lsot = read_u16([input[pos + 2], input[pos + 3]]);
            if lsot != 10 {
                return false;
            }
            let psot = read_u32([
                input[pos + 6],
                input[pos + 7],
                input[pos + 8],
                input[pos + 9],
            ]);
            if psot == 0 {
                return find_sod_after_sot(input, pos + 12).is_some();
            }
            if psot < 14 {
                return false;
            }
            let Ok(step) = usize::try_from(psot) else {
                return false;
            };
            let next = match pos.checked_add(step) {
                Some(v) if v <= input.len() => v,
                _ => return false,
            };
            match find_sod_after_sot(input, pos + 12) {
                Some(sod_end) if sod_end <= next => {
                    pos = next;
                    saw_sot = true;
                }
                _ => return false,
            }
        } else if !saw_sot && m1 >= 0x50 && m1 <= 0x8f {
            let length = usize::from(read_u16([input[pos + 2], input[pos + 3]]));
            if length < 2 {
                return false;
            }
            let next = match (pos + 2).checked_add(length) {
                Some(v) if v <= input.len() => v,
                _ => return false,
            };
            pos = next;
        } else {
            return false;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(crate::specs::part2_best_effort_can_append_eoc, 1); }
    saw_sot
}

#[allow(clippy::manual_range_contains)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires input.len() >= 4 && input@[0] == 0xffu8 && input@[1] == 0x4fu8,
    ensures result == crate::specs::part2_best_effort_last_zero_sot_sod(input@, 2),
        match result {
            Some(sod_end) => sod_end <= input.len(),
            None => true,
        },
))]
fn find_last_zero_sot_sod_end(input: &[u8]) -> Option<usize> {
    let mut pos = 2_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            2 <= pos <= input.len(),
            crate::specs::part2_best_effort_last_zero_sot_sod(input@, 2)
                == crate::specs::part2_best_effort_last_zero_sot_sod(input@, pos as nat),
        decreases input.len() - pos,
    ))]
    while input.len() - pos >= 4 {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(crate::specs::part2_best_effort_last_zero_sot_sod, 1); }
        let m0 = input[pos];
        let m1 = input[pos + 1];
        if m0 != 0xff {
            return None;
        }
        if m1 == 0x90 {
            if input.len() - pos < 12 {
                return None;
            }
            let lsot = read_u16([input[pos + 2], input[pos + 3]]);
            if lsot != 10 {
                return None;
            }
            let psot = read_u32([
                input[pos + 6],
                input[pos + 7],
                input[pos + 8],
                input[pos + 9],
            ]);
            if psot == 0 {
                return find_sod_after_sot(input, pos + 12);
            }
            let Ok(step) = usize::try_from(psot) else {
                return None;
            };
            if step < 12 {
                return None;
            }
            let next = match pos.checked_add(step) {
                Some(v) if v <= input.len() => v,
                _ => return None,
            };
            pos = next;
        } else if m1 >= 0x50 && m1 <= 0x8f {
            let length = usize::from(read_u16([input[pos + 2], input[pos + 3]]));
            if length < 2 {
                return None;
            }
            let next = match (pos + 2).checked_add(length) {
                Some(v) if v <= input.len() => v,
                _ => return None,
            };
            pos = next;
        } else {
            return None;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(crate::specs::part2_best_effort_last_zero_sot_sod, 1); }
    None
}

#[allow(clippy::manual_range_contains)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires start <= input.len(),
    ensures result == crate::specs::part2_best_effort_find_sod(input@, start as nat),
        match result {
            Some(sod_end) => sod_end <= input.len(),
            None => true,
        },
))]
fn find_sod_after_sot(input: &[u8], start: usize) -> Option<usize> {
    let mut pos = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= pos <= input.len(),
            crate::specs::part2_best_effort_find_sod(input@, start as nat)
                == crate::specs::part2_best_effort_find_sod(input@, pos as nat),
        decreases input.len() - pos,
    ))]
    while input.len() - pos >= 2 {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(crate::specs::part2_best_effort_find_sod, 1); }
        let m0 = input[pos];
        let m1 = input[pos + 1];
        if m0 != 0xff {
            return None;
        }
        if m1 == 0x93 {
            return Some(pos + 2);
        }
        if m1 < 0x50 || m1 > 0x8f || input.len() - pos < 4 {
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
        pos = next;
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(crate::specs::part2_best_effort_find_sod, 1); }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_best_effort_repair_trailing(input@, limits, offset, error)
        || (crate::specs::part2_best_effort_repair_trailing(input@, limits, offset, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_best_effort_trailing(
    input: &[u8],
    limits: &ResourceLimits,
    offset: u64,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
        reveal(crate::specs::raw_repair_result);
    }
    let Ok(pos) = usize::try_from(offset) else {
        return Err(error);
    };
    if !is_jp2_or_raw(input) {
        return Err(error);
    }
    if pos >= 2 && pos < input.len() && input[pos - 2] == 0xff && input[pos - 1] == 0xd9 {
        admit_best_effort_repair(pos, limits)?;
        let repaired = crate::allocation::copy_values(&input[..pos])?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(repaired@ =~= input@.subrange(0, pos as int));
        }
        return Ok(repaired);
    }
    if !is_jp2_signature(input) {
        return Err(error);
    }
    let Some((jp2c_pos, payload_start, lbox, _jp2c_end)) = find_jp2c_box(input) else {
        return Err(error);
    };
    let Some(abs_pos) = payload_start.checked_add(pos) else {
        return Err(error);
    };
    if pos < 2 || abs_pos >= input.len() || input[abs_pos - 2] != 0xff || input[abs_pos - 1] != 0xd9
    {
        return Err(error);
    }
    admit_best_effort_repair(abs_pos, limits)?;
    let mut repaired = crate::allocation::copy_values(&input[..abs_pos])?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(repaired@ =~= input@.subrange(0, abs_pos as int));
    }
    if lbox >= 8 {
        repaired[jp2c_pos] = 0;
        repaired[jp2c_pos + 1] = 0;
        repaired[jp2c_pos + 2] = 0;
        repaired[jp2c_pos + 3] = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(repaired@ =~= crate::specs::part2_best_effort_zero4(
                input@.subrange(0, abs_pos as int),
                jp2c_pos as int,
            ));
        }
    } else if lbox == 1 {
        put_u64_be(&mut repaired, jp2c_pos + 8, (abs_pos - jp2c_pos) as u64);
    }
    Ok(repaired)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_best_effort_repair_missing_eoc(input@, limits, error)
        || (crate::specs::part2_best_effort_repair_missing_eoc(input@, limits, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_best_effort_missing_eoc(
    input: &[u8],
    limits: &ResourceLimits,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
        reveal(crate::specs::raw_repair_result);
    }
    if input.len() < 14 || (input[input.len() - 2] == 0xff && input[input.len() - 1] == 0xd9) {
        return Err(error);
    }
    if input[0] == 0xff && input[1] == 0x4f {
        if !can_append_missing_eoc(input) {
            return Err(error);
        }
        let total = input
            .len()
            .checked_add(2)
            .ok_or(DecodeError::MalformedInput {
                offset: 0,
                kind: MalformedKind::ArithmeticOverflow,
            })?;
        admit_best_effort_repair(total, limits)?;
        let repaired = crate::recovery::append_eoc(input)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(repaired@ =~= input@ + seq![0xffu8, 0xd9u8]);
        }
        return Ok(repaired);
    }
    if !is_jp2_signature(input) {
        return Err(error);
    }
    let Some((jp2c_pos, payload_start, lbox, jp2c_end)) = find_jp2c_box(input) else {
        return Err(error);
    };
    if jp2c_end != input.len()
        || input.len() - payload_start < 14
        || input[payload_start] != 0xff
        || input[payload_start + 1] != 0x4f
        || !can_append_missing_eoc(&input[payload_start..])
    {
        return Err(error);
    }
    let total = input
        .len()
        .checked_add(2)
        .ok_or(DecodeError::MalformedInput {
            offset: 0,
            kind: MalformedKind::ArithmeticOverflow,
        })?;
    admit_best_effort_repair(total, limits)?;
    let mut repaired = crate::recovery::append_eoc(input)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(repaired@ =~= input@ + seq![0xffu8, 0xd9u8]);
    }
    if lbox >= 8 {
        repaired[jp2c_pos] = 0;
        repaired[jp2c_pos + 1] = 0;
        repaired[jp2c_pos + 2] = 0;
        repaired[jp2c_pos + 3] = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(repaired@ =~= crate::specs::part2_best_effort_zero4(
                input@ + seq![0xffu8, 0xd9u8],
                jp2c_pos as int,
            ));
        }
    } else if lbox == 1 {
        put_u64_be(&mut repaired, jp2c_pos + 8, (total - jp2c_pos) as u64);
    }
    Ok(repaired)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_best_effort_repair_value(input@, limits, error)
        || (crate::specs::part2_best_effort_repair_value(input@, limits, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_best_effort_framing(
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
            kind: MalformedKind::TrailingData,
        } => recover_best_effort_trailing(input, limits, offset, error),
        DecodeError::MalformedInput {
            kind: MalformedKind::Truncated,
            ..
        } => recover_best_effort_missing_eoc(input, limits, error),
        DecodeError::MalformedInput {
            offset,
            kind: MalformedKind::InvalidTilePart,
        } => {
            if input.len() < 14 || input[0] != 0xff || input[1] != 0x4f {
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
            let total = input
                .len()
                .checked_add(2)
                .ok_or(DecodeError::MalformedInput {
                    offset: 0,
                    kind: MalformedKind::ArithmeticOverflow,
                })?;
            admit_best_effort_repair(total, limits)?;
            let mut repaired = crate::recovery::append_eoc(input)?;
            repaired[pos + 6] = 0;
            repaired[pos + 7] = 0;
            repaired[pos + 8] = 0;
            repaired[pos + 9] = 0;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(repaired@ =~= crate::specs::part2_best_effort_zero4(
                    input@ + seq![0xffu8, 0xd9u8],
                    pos as int + 6,
                ));
            }
            Ok(repaired)
        }
        _ => Err(error),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_best_effort_truncate_value(input@, limits, error)
        || (crate::specs::part2_best_effort_truncate_value(input@, limits, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_best_effort_truncated_packet(
    input: &[u8],
    limits: &ResourceLimits,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
        reveal(crate::specs::raw_repair_result);
    }
    let DecodeError::MalformedInput {
        offset,
        kind: MalformedKind::Truncated,
    } = error
    else {
        return Err(error);
    };
    if input.len() < 16
        || input[0] != 0xff
        || input[1] != 0x4f
        || input[input.len() - 2] != 0xff
        || input[input.len() - 1] != 0xd9
    {
        return Err(error);
    }
    let Ok(pkt_offset) = usize::try_from(offset) else {
        return Err(error);
    };
    let Some(sod_end) = find_last_zero_sot_sod_end(input) else {
        return Err(error);
    };
    let Some(cut) = sod_end.checked_add(pkt_offset) else {
        return Err(error);
    };
    if cut >= input.len() - 2 {
        return Err(error);
    }
    let total = cut.checked_add(2).ok_or(DecodeError::MalformedInput {
        offset: 0,
        kind: MalformedKind::ArithmeticOverflow,
    })?;
    admit_best_effort_repair(total, limits)?;
    let repaired = crate::recovery::append_eoc(&input[..cut])?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(repaired@ =~= input@.subrange(0, cut as int) + seq![0xffu8, 0xd9u8]);
    }
    Ok(repaired)
}

fn decode_best_effort_inner(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> Result<PdfDecodedImage, DecodeError> {
    let error = match decode_pdf_compatible(input, options, requested) {
        Err(
            error @ DecodeError::MalformedInput {
                kind:
                    MalformedKind::TrailingData
                    | MalformedKind::InvalidTilePart
                    | MalformedKind::Truncated,
                ..
            },
        ) => error,
        other => return other,
    };
    let repaired = match recover_best_effort_framing(input, options.limits(), error) {
        Ok(repaired) => repaired,
        Err(err) => {
            let trimmed = recover_best_effort_truncated_packet(input, options.limits(), err)?;
            return decode_pdf_compatible(&trimmed, options, requested);
        }
    };
    match decode_pdf_compatible(&repaired, options, requested) {
        Err(
            trunc @ DecodeError::MalformedInput {
                kind: MalformedKind::Truncated,
                ..
            },
        ) => {
            let trimmed = recover_best_effort_truncated_packet(&repaired, options.limits(), trunc)?;
            decode_pdf_compatible(&trimmed, options, requested)
        }
        other => other,
    }
}

fn decode_best_effort_reconstructed_inner(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> Result<PdfReconstructedImage, DecodeError> {
    let error = match decode_pdf_reconstructed(input, options, requested) {
        Err(
            error @ DecodeError::MalformedInput {
                kind:
                    MalformedKind::TrailingData
                    | MalformedKind::InvalidTilePart
                    | MalformedKind::Truncated,
                ..
            },
        ) => error,
        other => return other,
    };
    let repaired = match recover_best_effort_framing(input, options.limits(), error) {
        Ok(repaired) => repaired,
        Err(err) => {
            let trimmed = recover_best_effort_truncated_packet(input, options.limits(), err)?;
            return decode_pdf_reconstructed(&trimmed, options, requested);
        }
    };
    match decode_pdf_reconstructed(&repaired, options, requested) {
        Err(
            trunc @ DecodeError::MalformedInput {
                kind: MalformedKind::Truncated,
                ..
            },
        ) => {
            let trimmed = recover_best_effort_truncated_packet(&repaired, options.limits(), trunc)?;
            decode_pdf_reconstructed(&trimmed, options, requested)
        }
        other => other,
    }
}

fn decode_best_effort_compact_inner(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> Result<DecodedImageOutput, DecodeError> {
    let error = match decode_pdf_compatible_compact(input, options, requested) {
        Err(
            error @ DecodeError::MalformedInput {
                kind:
                    MalformedKind::TrailingData
                    | MalformedKind::InvalidTilePart
                    | MalformedKind::Truncated,
                ..
            },
        ) => error,
        other => return other,
    };
    let repaired = match recover_best_effort_framing(input, options.limits(), error) {
        Ok(repaired) => repaired,
        Err(err) => {
            let trimmed = recover_best_effort_truncated_packet(input, options.limits(), err)?;
            return decode_pdf_compatible_compact(&trimmed, options, requested);
        }
    };
    match decode_pdf_compatible_compact(&repaired, options, requested) {
        Err(
            trunc @ DecodeError::MalformedInput {
                kind: MalformedKind::Truncated,
                ..
            },
        ) => {
            let trimmed = recover_best_effort_truncated_packet(&repaired, options.limits(), trunc)?;
            decode_pdf_compatible_compact(&trimmed, options, requested)
        }
        other => other,
    }
}

/// Decode with bounded best-effort recovery on top of [`crate::decode_pdf_compatible`].
pub fn decode_best_effort(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> Result<PdfDecodedImage, DecodeError> {
    #[cfg(all(feature = "best-effort-packet-recovery", not(verus_keep_ghost)))]
    {
        crate::best_effort_packet::with_policy(|| {
            decode_best_effort_inner(input, options, requested)
        })
    }
    #[cfg(any(not(feature = "best-effort-packet-recovery"), verus_keep_ghost))]
    {
        decode_best_effort_inner(input, options, requested)
    }
}

/// Reconstructed-sample counterpart of [`decode_best_effort`].
pub fn decode_best_effort_reconstructed(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> Result<PdfReconstructedImage, DecodeError> {
    #[cfg(all(feature = "best-effort-packet-recovery", not(verus_keep_ghost)))]
    {
        crate::best_effort_packet::with_policy(|| {
            decode_best_effort_reconstructed_inner(input, options, requested)
        })
    }
    #[cfg(any(not(feature = "best-effort-packet-recovery"), verus_keep_ghost))]
    {
        decode_best_effort_reconstructed_inner(input, options, requested)
    }
}

/// Compact `i32` counterpart of [`decode_best_effort`].
pub fn decode_best_effort_compact(
    input: &[u8],
    options: &DecodeOptions,
    requested: &DecodeSelection,
) -> Result<DecodedImageOutput, DecodeError> {
    #[cfg(all(feature = "best-effort-packet-recovery", not(verus_keep_ghost)))]
    {
        crate::best_effort_packet::with_policy(|| {
            decode_best_effort_compact_inner(input, options, requested)
        })
    }
    #[cfg(any(not(feature = "best-effort-packet-recovery"), verus_keep_ghost))]
    {
        decode_best_effort_compact_inner(input, options, requested)
    }
}

/// Inspect with bounded best-effort framing recovery on top of [`crate::inspect_pdf_compatible`].
pub fn inspect_best_effort(
    input: &[u8],
    options: &DecodeOptions,
) -> Result<codestream::CodestreamInfo, DecodeError> {
    let error = match inspect_pdf_compatible(input, options) {
        Err(
            error @ DecodeError::MalformedInput {
                kind:
                    MalformedKind::TrailingData
                    | MalformedKind::InvalidTilePart
                    | MalformedKind::Truncated,
                ..
            },
        ) => error,
        other => return other,
    };
    let repaired = recover_best_effort_framing(input, options.limits(), error)?;
    inspect_pdf_compatible(&repaired, options)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    #[cfg(feature = "best-effort-packet-recovery")]
    use crate::TypedSamples;
    use crate::decode_codestream;

    const MINIMAL_1X1: &[u8] = &[
        0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
        0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
        0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x07, 0x01, 0x01,
        0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x04, 0x04, 0x00, 0x01, 0xff,
        0x5c, 0x00, 0x04, 0x40, 0x40, 0xff, 0x90, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0f,
        0x00, 0x01, 0xff, 0x93, 0x00, 0xff, 0xd9,
    ];

    #[test]
    fn best_effort_recovers_bytes_after_eoc_and_oversized_psot_while_pdf_compat_stays_strict() {
        let options = DecodeOptions::default();
        let selection = DecodeSelection::full_image();
        let expected = decode_codestream(MINIMAL_1X1, &options).unwrap();

        // 1. Trailing NUL byte after EOC: rejected by strict & pdf_compat, recovered by best_effort.
        let mut with_nul = MINIMAL_1X1.to_vec();
        with_nul.push(0x00);
        assert!(decode_codestream(&with_nul, &options).is_err());
        assert!(decode_pdf_compatible(&with_nul, &options, &selection).is_err());
        assert_eq!(
            inspect_best_effort(&with_nul, &options)
                .unwrap()
                .image_size
                .width,
            1
        );
        assert_eq!(
            decode_best_effort(&with_nul, &options, &selection)
                .unwrap()
                .image,
            expected
        );
        assert!(decode_best_effort_reconstructed(&with_nul, &options, &selection).is_ok());
        assert!(decode_best_effort_compact(&with_nul, &options, &selection).is_ok());

        // 2. Oversized Psot missing EOC: rejected by strict & pdf_compat, recovered by best_effort.
        let sot = MINIMAL_1X1
            .windows(2)
            .position(|w| w == [0xff, 0x90])
            .unwrap();
        let mut oversized_psot = MINIMAL_1X1[..MINIMAL_1X1.len() - 2].to_vec();
        let psot = u32::from_be_bytes(oversized_psot[sot + 6..sot + 10].try_into().unwrap());
        oversized_psot[sot + 6..sot + 10].copy_from_slice(&(psot + 100).to_be_bytes());
        assert!(decode_codestream(&oversized_psot, &options).is_err());
        assert!(decode_pdf_compatible(&oversized_psot, &options, &selection).is_err());
        assert_eq!(
            inspect_best_effort(&oversized_psot, &options)
                .unwrap()
                .image_size
                .width,
            1
        );
        assert_eq!(
            decode_best_effort(&oversized_psot, &options, &selection)
                .unwrap()
                .image,
            expected
        );
        assert!(decode_best_effort_reconstructed(&oversized_psot, &options, &selection).is_ok());
        assert!(decode_best_effort_compact(&oversized_psot, &options, &selection).is_ok());

        // Resource limits remain enforced on repair copy.
        let tight = DecodeOptions::new(
            ResourceLimits::default()
                .with_maximum_decoded_bytes(1)
                .unwrap(),
        );
        assert!(matches!(
            decode_best_effort(&oversized_psot, &tight, &selection),
            Err(DecodeError::LimitExceeded {
                resource: Resource::DecodedBytes,
                ..
            })
        ));
    }

    #[cfg(feature = "best-effort-packet-recovery")]
    #[test]
    fn best_effort_packet_recovery_handles_exceeding_zero_bitplanes_and_restores_policy() {
        let options = DecodeOptions::default();
        let selection = DecodeSelection::full_image();
        // 1x1 8-bit stream with QCD G=0, exp=1 (Mb=0? use G=0, exp=2 => Mb=1) and packet header
        // encoding zero_bitplanes = 2 (>= Mb = 1) with 1 coding pass.
        // Header bits: present=1, incl=1 (value 0 < layer+1), zbp=0,0,1 (value 2 >= 1),
        // passes=0 (1 pass), lblock_inc=0, len_bits(3)=001 (1 byte body = 0x00).
        // Bits: 1 1 0 0 1 0 0 0 | 0 1 000000 = 0xc8, 0x40
        let exceeding_zbp: &[u8] = &[
            0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
            0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
            0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
            0x07, 0x01, 0x01, 0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x04,
            0x04, 0x00, 0x01, 0xff, 0x5c, 0x00, 0x04, 0x00, 0x10, 0xff, 0x90, 0x00, 0x0a, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x11, 0x00, 0x01, 0xff, 0x93, 0xc8, 0x40, 0x00, 0xff, 0xd9,
        ];
        assert!(decode_codestream(exceeding_zbp, &options).is_err());
        assert!(decode_pdf_compatible(exceeding_zbp, &options, &selection).is_err());
        let decoded = decode_best_effort(exceeding_zbp, &options, &selection).unwrap();
        assert_eq!(
            decoded.image.component(0).unwrap().samples(),
            &TypedSamples::Unsigned(vec![128])
        );
        assert!(decode_best_effort_compact(exceeding_zbp, &options, &selection).is_ok());
        // Strict and pdf_compat remain strict after best_effort returns.
        assert!(!crate::best_effort_packet::active());
        assert!(decode_codestream(exceeding_zbp, &options).is_err());
    }

    #[cfg(feature = "best-effort-packet-recovery")]
    #[test]
    fn best_effort_exceeds_bitplanes_preserves_subsequent_layers_after_initial_inclusion() {
        let mut decoder = crate::tier1::Tier1CodeBlockDecoder::new(
            4,
            4,
            10,
            crate::tier1::SubbandOrientation::Ll,
            crate::tier1::Tier1CodingStyle::default(),
        )
        .unwrap();
        // Before first inclusion: zero_bitplanes=6 <= bitplane=10 -> allowed; 11 -> exceeds.
        assert!(!decoder.exceeds_bitplanes(6));
        assert!(decoder.exceeds_bitplanes(11));
        decoder.set_zero_bitplanes(6).unwrap();
        // After set_zero_bitplanes(6), bitplane is 4, but subsequent quality layers report
        // the same zero_bitplanes=6 and must NOT be dropped.
        assert!(!decoder.exceeds_bitplanes(6));
        assert!(!decoder.exceeds_bitplanes(11));

        // End-to-end 2-layer codestream with Mb=8 (G=1, exp=8 -> Mb=8), zero_bitplanes=5:
        // Layer 0 contributes 1 pass (bitplane drops 8->3->2), Layer 1 contributes 3 more passes.
        // Header L0 (zbp=5, 1 pass, 1 byte): present=1, incl=1, zbp=000001 | passes=0, lblock_inc=0, len(3)=001, pad=000 -> 0xc1, 0x08
        // Header L1 (included=1, 3 passes, 1 byte): present=1, incl=1, passes=1100, lblock_inc=0, len(4)=0001, pad=00000 -> 0xf0, 0x20
        let two_layer: &[u8] = &[
            0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00,
            0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
            0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
            0x07, 0x01, 0x01, 0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x04,
            0x04, 0x00, 0x01, 0xff, 0x5c, 0x00, 0x04, 0x40, 0x40, 0xff, 0x90, 0x00, 0x0a, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x14, 0x00, 0x01, 0xff, 0x93, 0xc1, 0x08, 0x00, 0xf0, 0x20,
            0x00, 0xff, 0xd9,
        ];
        let options = DecodeOptions::default();
        let selection = DecodeSelection::full_image();
        let expected = decode_pdf_compatible(two_layer, &options, &selection)
            .unwrap()
            .image;
        let actual = decode_best_effort(two_layer, &options, &selection)
            .unwrap()
            .image;
        assert_eq!(actual, expected);
        assert!(decode_best_effort_compact(two_layer, &options, &selection).is_ok());
    }

    #[test]
    fn best_effort_trims_trailing_data_inside_jp2c_payload_and_recovers_missing_eoc() {
        let options = DecodeOptions::default();
        let selection = DecodeSelection::full_image();
        let expected = decode_codestream(MINIMAL_1X1, &options).unwrap();

        let make_box = |tag: &[u8; 4], payload: &[u8], to_eof: bool| -> Vec<u8> {
            let mut out = Vec::new();
            let len: u32 = if to_eof {
                0
            } else {
                (8 + payload.len()) as u32
            };
            out.extend_from_slice(&len.to_be_bytes());
            out.extend_from_slice(tag);
            out.extend_from_slice(payload);
            out
        };

        // #582: JP2-wrapped codestream with 22 trailing bytes (ZIP EOCD) inside jp2c after FF D9.
        let mut ihdr = Vec::new();
        ihdr.extend_from_slice(&1_u32.to_be_bytes());
        ihdr.extend_from_slice(&1_u32.to_be_bytes());
        ihdr.extend_from_slice(&1_u16.to_be_bytes());
        ihdr.extend_from_slice(&[7, 7, 0, 0]);
        let mut jp2h = make_box(b"ihdr", &ihdr, false);
        jp2h.extend(make_box(b"colr", &[1, 0, 0, 0, 0, 0, 17], false));
        let mut jp2_prefix = make_box(b"jP  ", &[0x0d, 0x0a, 0x87, 0x0a], false);
        jp2_prefix.extend(make_box(b"ftyp", b"jp2 \0\0\0\0jp2 ", false));
        jp2_prefix.extend(make_box(b"jp2h", &jp2h, false));

        let mut stream_with_zip = MINIMAL_1X1.to_vec();
        stream_with_zip.extend_from_slice(&[
            0x50, 0x4b, 0x05, 0x06, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ]);
        for to_eof in [true, false] {
            let mut jp2 = jp2_prefix.clone();
            jp2.extend(make_box(b"jp2c", &stream_with_zip, to_eof));
            assert!(decode_pdf_compatible(&jp2, &options, &selection).is_err());
            assert_eq!(
                inspect_best_effort(&jp2, &options)
                    .unwrap()
                    .image_size
                    .width,
                1
            );
            assert_eq!(
                decode_best_effort(&jp2, &options, &selection)
                    .unwrap()
                    .image,
                expected
            );
            assert!(decode_best_effort_reconstructed(&jp2, &options, &selection).is_ok());
            assert!(decode_best_effort_compact(&jp2, &options, &selection).is_ok());
        }

        // #580 Case 1: Sized single-tile codestream with TNsot=0 and Psot == remaining, missing EOC.
        let sot = MINIMAL_1X1
            .windows(2)
            .position(|w| w == [0xff, 0x90])
            .unwrap();
        let mut sized_tnsot0 = MINIMAL_1X1[..MINIMAL_1X1.len() - 2].to_vec();
        sized_tnsot0[sot + 11] = 0; // TNsot = 0
        assert!(decode_codestream(&sized_tnsot0, &options).is_err());
        assert!(crate::decode_codestream_recover_missing_eoc(&sized_tnsot0, &options).is_err());
        assert_eq!(
            inspect_best_effort(&sized_tnsot0, &options)
                .unwrap()
                .image_size
                .width,
            1
        );
        assert_eq!(
            decode_best_effort(&sized_tnsot0, &options, &selection)
                .unwrap()
                .image,
            expected
        );
        assert!(decode_best_effort_reconstructed(&sized_tnsot0, &options, &selection).is_ok());
        assert!(decode_best_effort_compact(&sized_tnsot0, &options, &selection).is_ok());

        // Also JP2-wrapped missing EOC with TNsot=0.
        let mut jp2_missing_eoc = jp2_prefix.clone();
        jp2_missing_eoc.extend(make_box(b"jp2c", &sized_tnsot0, false));
        assert!(decode_pdf_compatible(&jp2_missing_eoc, &options, &selection).is_err());
        assert_eq!(
            decode_best_effort(&jp2_missing_eoc, &options, &selection)
                .unwrap()
                .image,
            expected
        );

        // #580 Case 2: Multi-tile sole-present-tile stream (2x1 tiles, Psot=0, TNsot=1) missing EOC
        // with an in-body 0xff 0xa1 byte sequence.
        let mut sole_tile = MINIMAL_1X1[..MINIMAL_1X1.len() - 2].to_vec();
        sole_tile[8..12].copy_from_slice(&2_u32.to_be_bytes()); // Xs = 2 (2 tiles of width 1)
        sole_tile[sot + 6..sot + 10].copy_from_slice(&0_u32.to_be_bytes()); // Psot = 0
        sole_tile.extend_from_slice(&[0xff, 0xa1]);
        assert!(decode_codestream(&sole_tile, &options).is_err());
        assert!(decode_pdf_compatible(&sole_tile, &options, &selection).is_err());
        assert_eq!(
            inspect_best_effort(&sole_tile, &options)
                .unwrap()
                .image_size
                .width,
            2
        );
        let sole_decoded = decode_best_effort(&sole_tile, &options, &selection).unwrap();
        assert_eq!(sole_decoded.recovery.selected_present_tile, Some(0));
        assert_eq!(sole_decoded.image, expected);
        assert!(decode_best_effort_reconstructed(&sole_tile, &options, &selection).is_ok());
        assert!(decode_best_effort_compact(&sole_tile, &options, &selection).is_ok());

        // Truncated main header without SOT/SOD must still fail.
        assert!(inspect_best_effort(&MINIMAL_1X1[..20], &options).is_err());
    }
}
