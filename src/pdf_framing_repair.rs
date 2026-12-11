//! Bounded outer framing repairs for real-world malformed PDF streams.
//!
//! Strictly gated on the original failure error and existing resource limits:
//! - Oversized `jp2c` box length whose payload is a complete codestream ending in EOC.
//! - Oversized trailing non-`jp2c` box immediately after a complete codestream ending in EOC.
//! - Root-level `cmap` box immediately following `jp2h` when `jp2h` lacks `cmap` (including
//!   normalizing uninitialized trailing entries for 1-component palettized images).
//! - JP2 `jp2h` missing a `colr` box in PDF DeviceN images (populated with an unspecified
//!   placeholder `colr` box during PDF-compatible decoding, leaving strict `jp2::parse` unchanged).
//! - JP2 `pclr` palette with fewer entries than the component bit-depth range (padded by repeating
//!   the last entry, matching OpenJPEG2/Hayro clamping).
//! - 1-component codestream whose main-header `COD` sets `mct = 1`.

use crate::codestream::{read_u16, read_u32};
use crate::{DecodeError, MalformedKind, Resource, ResourceLimits};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == crate::specs::part2_framing_admit(input_bytes, limits),
))]
fn admit_framing_repair(input_bytes: usize, limits: &ResourceLimits) -> Result<(), DecodeError> {
    let total_u64 = input_bytes as u64;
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
    ensures result == crate::specs::part2_framing_is_jp2_signature(input@),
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
    requires start <= end && end <= input.len(),
    ensures result == crate::specs::part2_framing_find_box(input@, start as nat, end as nat, b0, b1, b2, b3),
        match result {
            Some((p, n)) => start <= p && p + 8 <= n && n <= end,
            None => true,
        },
))]
fn find_jp2_box(
    input: &[u8],
    start: usize,
    end: usize,
    b0: u8,
    b1: u8,
    b2: u8,
    b3: u8,
) -> Option<(usize, usize)> {
    let mut pos = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= pos <= end && end <= input.len(),
            crate::specs::part2_framing_find_box(input@, start as nat, end as nat, b0, b1, b2, b3)
                == crate::specs::part2_framing_find_box(input@, pos as nat, end as nat, b0, b1, b2, b3),
        decreases end - pos,
    ))]
    while end - pos >= 8 {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(crate::specs::part2_framing_find_box, 1); }
        let lbox = read_u32([input[pos], input[pos + 1], input[pos + 2], input[pos + 3]]);
        if lbox < 8 {
            return None;
        }
        let Ok(len) = usize::try_from(lbox) else {
            return None;
        };
        let next = match pos.checked_add(len) {
            Some(v) if v <= end => v,
            _ => return None,
        };
        if input[pos + 4] == b0
            && input[pos + 5] == b1
            && input[pos + 6] == b2
            && input[pos + 7] == b3
        {
            return Some((pos, next));
        }
        pos = next;
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(crate::specs::part2_framing_find_box, 1); }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == crate::specs::part2_framing_target_entries(bpc),
        match result {
            Some(t) => 2 <= t && t <= 1024,
            None => true,
        },
))]
fn target_entries_for_bpc(bpc: u8) -> Option<usize> {
    match bpc {
        0 => Some(2),
        1 => Some(4),
        2 => Some(8),
        3 => Some(16),
        4 => Some(32),
        5 => Some(64),
        6 => Some(128),
        7 => Some(256),
        8 => Some(512),
        9 => Some(1024),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires bi_start <= input.len() && (npc as usize) <= input.len() - bi_start,
    ensures result == crate::specs::part2_framing_pclr_entry_bytes(input@, bi_start as nat, npc as nat, 0),
        match result {
            Some(eb) => eb <= 2 * (npc as usize),
            None => true,
        },
))]
fn pclr_entry_bytes(input: &[u8], bi_start: usize, npc: u8) -> Option<usize> {
    let mut i = 0_usize;
    let count = usize::from(npc);
    let mut total = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= count && count == npc as usize,
            bi_start + count <= input.len(),
            total <= 2 * i,
            crate::specs::part2_framing_pclr_entry_bytes(input@, bi_start as nat, npc as nat, 0)
                == match crate::specs::part2_framing_pclr_entry_bytes(input@, (bi_start + i) as nat, (count - i) as nat, total) {
                    Some(v) => Some(v),
                    None => None,
                },
        decreases count - i,
    ))]
    while i < count {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(crate::specs::part2_framing_pclr_entry_bytes, 1); }
        let b = input[bi_start + i] & 0x7f;
        let width = if b <= 7 {
            1_usize
        } else if b <= 15 {
            2_usize
        } else {
            return None;
        };
        total += width;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(crate::specs::part2_framing_pclr_entry_bytes, 1); }
    Some(total)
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

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires pos + 4 <= buf.len(),
    ensures final(buf)@ == crate::specs::part2_framing_put4(old(buf)@, pos as int, value),
))]
fn put_u32_be(buf: &mut [u8], pos: usize, value: u32) {
    buf[pos] = ((value >> 24) & 0xff) as u8;
    buf[pos + 1] = ((value >> 16) & 0xff) as u8;
    buf[pos + 2] = ((value >> 8) & 0xff) as u8;
    buf[pos + 3] = (value & 0xff) as u8;
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires pos + 2 <= buf.len(),
    ensures final(buf)@ == crate::specs::part2_framing_put2(old(buf)@, pos as int, value),
))]
fn put_u16_be(buf: &mut [u8], pos: usize, value: u16) {
    buf[pos] = ((value >> 8) & 0xff) as u8;
    buf[pos + 1] = (value & 0xff) as u8;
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
            == crate::specs::part2_framing_repair_box_length(input@, limits, offset, error)
        || (crate::specs::part2_framing_repair_box_length(input@, limits, offset, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_invalid_box_length(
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
    if pos > input.len() || input.len() - pos < 8 {
        return Err(error);
    }
    let is_oversized_jp2c = input.len() - pos >= 10
        && input[pos + 4] == b'j'
        && input[pos + 5] == b'p'
        && input[pos + 6] == b'2'
        && input[pos + 7] == b'c'
        && input[pos + 8] == 0xff
        && input[pos + 9] == 0x4f
        && input[input.len() - 2] == 0xff
        && input[input.len() - 1] == 0xd9;
    let is_trailing_box = pos >= 20
        && is_jp2_signature(input)
        && input[pos - 2] == 0xff
        && input[pos - 1] == 0xd9
        && !(input[pos + 4] == b'j'
            && input[pos + 5] == b'p'
            && input[pos + 6] == b'2'
            && input[pos + 7] == b'c')
        && !(input[pos + 4] == b'j'
            && input[pos + 5] == b'p'
            && input[pos + 6] == b'2'
            && input[pos + 7] == b'h')
        && !(input[pos + 4] == b'j'
            && input[pos + 5] == b'P'
            && input[pos + 6] == b' '
            && input[pos + 7] == b' ')
        && !(input[pos + 4] == b'f'
            && input[pos + 5] == b't'
            && input[pos + 6] == b'y'
            && input[pos + 7] == b'p');
    if !is_oversized_jp2c && !is_trailing_box {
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

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires payload_pos + 4 * (npc as usize) <= input.len() && npc >= 2,
    ensures result == crate::specs::part2_framing_cmap_has_invalid_trailing(input@, payload_pos as nat, npc, 1),
))]
fn has_invalid_root_cmap_trailing_entry(input: &[u8], payload_pos: usize, npc: u8) -> bool {
    let mut idx = 1_usize;
    let count = usize::from(npc);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= idx <= count,
            count == npc as usize,
            payload_pos + 4 * count <= input.len(),
            crate::specs::part2_framing_cmap_has_invalid_trailing(input@, payload_pos as nat, npc, 1)
                == crate::specs::part2_framing_cmap_has_invalid_trailing(input@, payload_pos as nat, npc, idx as nat),
        decreases count - idx,
    ))]
    while idx < count {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(crate::specs::part2_framing_cmap_has_invalid_trailing, 1); }
        let entry_pos = payload_pos + 4 * idx;
        let valid = input[entry_pos] == 0
            && input[entry_pos + 1] == 0
            && input[entry_pos + 2] == 1
            && input[entry_pos + 3] < npc;
        if !valid {
            return true;
        }
        idx += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(crate::specs::part2_framing_cmap_has_invalid_trailing, 1); }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires jp2h_pos + 8 <= jp2h_end && jp2h_end <= input.len() && cmap_len >= 12 && cmap_len <= input.len() - jp2h_end,
    ensures result == crate::specs::part2_framing_root_cmap_normalize_npc(input@, jp2h_pos, jp2h_end, cmap_len),
        match result {
            Some(npc) => npc >= 2 && cmap_len == 8 + 4 * (npc as usize),
            None => true,
        },
))]
fn root_cmap_normalize_npc(
    input: &[u8],
    jp2h_pos: usize,
    jp2h_end: usize,
    cmap_len: usize,
) -> Option<u8> {
    let (ihdr_pos, ihdr_end) = find_jp2_box(input, jp2h_pos + 8, jp2h_end, b'i', b'h', b'd', b'r')?;
    if ihdr_end - ihdr_pos != 22 || read_u16([input[ihdr_pos + 16], input[ihdr_pos + 17]]) != 1 {
        return None;
    }
    let (pclr_pos, pclr_end) = find_jp2_box(input, jp2h_pos + 8, jp2h_end, b'p', b'c', b'l', b'r')?;
    if pclr_end - pclr_pos < 11 {
        return None;
    }
    let npc = input[pclr_pos + 10];
    if npc < 2
        || cmap_len != 8 + 4 * usize::from(npc)
        || input[jp2h_end + 8] != 0
        || input[jp2h_end + 9] != 0
        || input[jp2h_end + 10] != 1
        || input[jp2h_end + 11] != 0
    {
        return None;
    }
    if has_invalid_root_cmap_trailing_entry(input, jp2h_end + 8, npc) {
        Some(npc)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires payload_pos + 4 * (npc as usize) <= buf.len() && npc >= 2,
    ensures final(buf)@ == crate::specs::part2_framing_write_identity_cmap(old(buf)@, payload_pos as int, npc, 1),
))]
fn write_identity_cmap(buf: &mut [u8], payload_pos: usize, npc: u8) {
    let mut idx = 1_usize;
    let count = usize::from(npc);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= idx <= count,
            count == npc as usize,
            payload_pos + 4 * count <= buf.len(),
            crate::specs::part2_framing_write_identity_cmap(buf@, payload_pos as int, npc, idx as nat)
                == crate::specs::part2_framing_write_identity_cmap(old(buf)@, payload_pos as int, npc, 1),
        decreases count - idx,
    ))]
    while idx < count {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(crate::specs::part2_framing_write_identity_cmap, 1); }
        let pos = payload_pos + 4 * idx;
        buf[pos] = 0;
        buf[pos + 1] = 0;
        buf[pos + 2] = 1;
        buf[pos + 3] = idx as u8;
        idx += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(crate::specs::part2_framing_write_identity_cmap, 1); }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires jp2h_pos + 8 <= jp2h_end && jp2h_end <= input.len() && input.len() - jp2h_end >= 12,
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_framing_repair_root_cmap(input@, limits, jp2h_pos, jp2h_lbox, jp2h_end, error)
        || (crate::specs::part2_framing_repair_root_cmap(input@, limits, jp2h_pos, jp2h_lbox, jp2h_end, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_root_cmap(
    input: &[u8],
    limits: &ResourceLimits,
    jp2h_pos: usize,
    jp2h_lbox: u32,
    jp2h_end: usize,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
        reveal(crate::specs::raw_repair_result);
    }
    let cmap_lbox = read_u32([
        input[jp2h_end],
        input[jp2h_end + 1],
        input[jp2h_end + 2],
        input[jp2h_end + 3],
    ]);
    if cmap_lbox < 12 {
        return Err(error);
    }
    let Ok(cmap_len) = usize::try_from(cmap_lbox) else {
        return Err(error);
    };
    if cmap_len > input.len() - jp2h_end {
        return Err(error);
    }
    let Some(new_lbox) = jp2h_lbox.checked_add(cmap_lbox) else {
        return Err(error);
    };
    admit_framing_repair(input.len(), limits)?;
    let normalize_npc = root_cmap_normalize_npc(input, jp2h_pos, jp2h_end, cmap_len);
    let mut repaired = crate::allocation::copy_values(input)?;
    put_u32_be(&mut repaired, jp2h_pos, new_lbox);
    if let Some(npc) = normalize_npc {
        write_identity_cmap(&mut repaired, jp2h_end + 8, npc);
    }
    Ok(repaired)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires idx < 15,
    ensures result == crate::specs::part2_framing_synthetic_colr_byte(idx as int),
))]
fn synthetic_colr_byte(idx: usize) -> u8 {
    match idx {
        3 => 15,
        4 => b'c',
        5 => b'o',
        6 => b'l',
        7 => b'r',
        8 => 1,
        _ => 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        jp2h_end <= input.len(),
        new_len == input.len() + 15,
        jp2h_pos + 4 <= new_len,
    ensures
        crate::recovery::repair_outcome(result) == Ok(crate::specs::part2_framing_insert_colr_seq(
            input@, new_len, jp2h_pos, new_jp2h_lbox, jp2h_end,
        ))
        || crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed),
))]
fn build_inserted_colr(
    input: &[u8],
    new_len: usize,
    jp2h_pos: usize,
    new_jp2h_lbox: u32,
    jp2h_end: usize,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
    }
    let mut repaired = crate::allocation::filled_values(0_u8, new_len)?;
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= new_len,
            repaired@.len() == new_len as int,
            new_len == input.len() + 15,
            jp2h_end <= input.len(),
            forall|k: int| 0 <= k < i as int ==>
                repaired@[k] == crate::specs::part2_framing_insert_colr_byte(input@, jp2h_end as int, k),
        decreases new_len - i,
    ))]
    while i < new_len {
        if i < jp2h_end {
            repaired[i] = input[i];
        } else if i < jp2h_end + 15 {
            repaired[i] = synthetic_colr_byte(i - jp2h_end);
        } else {
            repaired[i] = input[i - 15];
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(repaired@ =~= Seq::new(new_len as nat, |k: int|
            crate::specs::part2_framing_insert_colr_byte(input@, jp2h_end as int, k)));
    }
    put_u32_be(&mut repaired, jp2h_pos, new_jp2h_lbox);
    Ok(repaired)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires jp2h_pos + 8 <= jp2h_end && jp2h_end <= input.len(),
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_framing_repair_missing_colr(input@, limits, jp2h_pos, jp2h_lbox, jp2h_end, error)
        || (crate::specs::part2_framing_repair_missing_colr(input@, limits, jp2h_pos, jp2h_lbox, jp2h_end, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_missing_colr(
    input: &[u8],
    limits: &ResourceLimits,
    jp2h_pos: usize,
    jp2h_lbox: u32,
    jp2h_end: usize,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
    }
    let Some((ihdr_pos, ihdr_end)) =
        find_jp2_box(input, jp2h_pos + 8, jp2h_end, b'i', b'h', b'd', b'r')
    else {
        return Err(error);
    };
    if ihdr_end - ihdr_pos != 22 {
        return Err(error);
    }
    if find_jp2_box(input, jp2h_pos + 8, jp2h_end, b'c', b'o', b'l', b'r').is_some() {
        return Err(error);
    }
    if input[ihdr_pos + 18] == 0xff
        && find_jp2_box(input, jp2h_pos + 8, jp2h_end, b'b', b'p', b'c', b'c').is_none()
    {
        return Err(error);
    }
    if find_jp2_box(input, jp2h_pos + 8, jp2h_end, b'p', b'c', b'l', b'r').is_some()
        && find_jp2_box(input, jp2h_pos + 8, jp2h_end, b'c', b'm', b'a', b'p').is_none()
    {
        return Err(error);
    }
    let Some(new_jp2h_lbox) = jp2h_lbox.checked_add(15) else {
        return Err(error);
    };
    let Some(new_len) = input.len().checked_add(15) else {
        return Err(error);
    };
    admit_framing_repair(new_len, limits)?;
    build_inserted_colr(input, new_len, jp2h_pos, new_jp2h_lbox, jp2h_end)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_framing_repair_cmap(input@, limits, offset, error)
        || (crate::specs::part2_framing_repair_cmap(input@, limits, offset, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_missing_structure(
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
    if !is_jp2_signature(input) {
        return Err(error);
    }
    let Ok(pos) = usize::try_from(offset) else {
        return Err(error);
    };
    if pos < 8 || pos > input.len() {
        return Err(error);
    }
    let jp2h_pos = pos - 8;
    if input[jp2h_pos + 4] != b'j'
        || input[jp2h_pos + 5] != b'p'
        || input[jp2h_pos + 6] != b'2'
        || input[jp2h_pos + 7] != b'h'
    {
        return Err(error);
    }
    let jp2h_lbox = read_u32([
        input[jp2h_pos],
        input[jp2h_pos + 1],
        input[jp2h_pos + 2],
        input[jp2h_pos + 3],
    ]);
    if jp2h_lbox < 8 {
        return Err(error);
    }
    let Ok(jp2h_len) = usize::try_from(jp2h_lbox) else {
        return Err(error);
    };
    let Some(jp2h_end) = jp2h_pos.checked_add(jp2h_len) else {
        return Err(error);
    };
    if jp2h_end > input.len() {
        return Err(error);
    }
    if input.len() - jp2h_end >= 12
        && input[jp2h_end + 4] == b'c'
        && input[jp2h_end + 5] == b'm'
        && input[jp2h_end + 6] == b'a'
        && input[jp2h_end + 7] == b'p'
    {
        recover_root_cmap(input, limits, jp2h_pos, jp2h_lbox, jp2h_end, error)
    } else {
        recover_missing_colr(input, limits, jp2h_pos, jp2h_lbox, jp2h_end, error)
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        entry_bytes > 0 && entry_bytes <= pclr_end && pclr_end <= input.len(),
        new_len == input.len() + extra_bytes,
        jp2h_pos + 4 <= new_len && pclr_pos + 10 <= new_len,
    ensures
        crate::recovery::repair_outcome(result) == Ok(crate::specs::part2_framing_pad_pclr_seq(
            input@, new_len, pclr_end, entry_bytes, extra_bytes, jp2h_pos, new_jp2h_lbox, pclr_pos, new_pclr_lbox, target,
        ))
        || crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed),
))]
fn build_padded_pclr(
    input: &[u8],
    new_len: usize,
    pclr_end: usize,
    entry_bytes: usize,
    extra_bytes: usize,
    jp2h_pos: usize,
    new_jp2h_lbox: u32,
    pclr_pos: usize,
    new_pclr_lbox: u32,
    target: u16,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
    }
    let mut repaired = crate::allocation::filled_values(0_u8, new_len)?;
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= new_len,
            repaired@.len() == new_len as int,
            new_len == input.len() + extra_bytes,
            entry_bytes > 0 && entry_bytes <= pclr_end && pclr_end <= input.len(),
            forall|k: int| 0 <= k < i as int ==>
                repaired@[k] == crate::specs::part2_framing_pad_pclr_byte(
                    input@, pclr_end as int, entry_bytes as int, extra_bytes as int, k),
        decreases new_len - i,
    ))]
    while i < new_len {
        if i < pclr_end {
            repaired[i] = input[i];
        } else if i < pclr_end + extra_bytes {
            let rel = (i - pclr_end) % entry_bytes;
            repaired[i] = input[pclr_end - entry_bytes + rel];
        } else {
            repaired[i] = input[i - extra_bytes];
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(repaired@ =~= Seq::new(new_len as nat, |k: int|
            crate::specs::part2_framing_pad_pclr_byte(
                input@, pclr_end as int, entry_bytes as int, extra_bytes as int, k)));
    }
    put_u32_be(&mut repaired, jp2h_pos, new_jp2h_lbox);
    put_u32_be(&mut repaired, pclr_pos, new_pclr_lbox);
    put_u16_be(&mut repaired, pclr_pos + 8, target);
    Ok(repaired)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_framing_repair_pclr(input@, limits, error)
        || (crate::specs::part2_framing_repair_pclr(input@, limits, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_short_palette(
    input: &[u8],
    limits: &ResourceLimits,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
    }
    if !is_jp2_signature(input) {
        return Err(error);
    }
    let Some((jp2h_pos, jp2h_end)) = find_jp2_box(input, 12, input.len(), b'j', b'p', b'2', b'h')
    else {
        return Err(error);
    };
    let Some((ihdr_pos, ihdr_end)) =
        find_jp2_box(input, jp2h_pos + 8, jp2h_end, b'i', b'h', b'd', b'r')
    else {
        return Err(error);
    };
    if ihdr_end - ihdr_pos != 22 {
        return Err(error);
    }
    let Some(target) = target_entries_for_bpc(input[ihdr_pos + 18]) else {
        return Err(error);
    };
    let Some((pclr_pos, pclr_end)) =
        find_jp2_box(input, jp2h_pos + 8, jp2h_end, b'p', b'c', b'l', b'r')
    else {
        return Err(error);
    };
    let pclr_len = pclr_end - pclr_pos;
    if pclr_len < 12 {
        return Err(error);
    }
    let ne = usize::from(read_u16([input[pclr_pos + 8], input[pclr_pos + 9]]));
    let npc = input[pclr_pos + 10];
    if ne == 0 || ne >= target || npc == 0 {
        return Err(error);
    }
    let header_size = 11 + usize::from(npc);
    if pclr_len <= header_size {
        return Err(error);
    }
    let Some(entry_bytes) = pclr_entry_bytes(input, pclr_pos + 11, npc) else {
        return Err(error);
    };
    if entry_bytes == 0 {
        return Err(error);
    }
    let Some(expected_table) = ne.checked_mul(entry_bytes) else {
        return Err(error);
    };
    if pclr_len - header_size != expected_table {
        return Err(error);
    }
    let extra_entries = target - ne;
    let Some(extra_bytes) = extra_entries.checked_mul(entry_bytes) else {
        return Err(error);
    };
    let Some(new_len) = input.len().checked_add(extra_bytes) else {
        return Err(error);
    };
    let jp2h_lbox = read_u32([
        input[jp2h_pos],
        input[jp2h_pos + 1],
        input[jp2h_pos + 2],
        input[jp2h_pos + 3],
    ]);
    let pclr_lbox = read_u32([
        input[pclr_pos],
        input[pclr_pos + 1],
        input[pclr_pos + 2],
        input[pclr_pos + 3],
    ]);
    let Ok(extra_u32) = u32::try_from(extra_bytes) else {
        return Err(error);
    };
    let Some(new_jp2h_lbox) = jp2h_lbox.checked_add(extra_u32) else {
        return Err(error);
    };
    let Some(new_pclr_lbox) = pclr_lbox.checked_add(extra_u32) else {
        return Err(error);
    };
    admit_framing_repair(new_len, limits)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(expected_table >= entry_bytes) by (nonlinear_arith)
            requires expected_table == ne * entry_bytes, ne >= 1, entry_bytes >= 1;
    }
    build_padded_pclr(
        input,
        new_len,
        pclr_end,
        entry_bytes,
        extra_bytes,
        jp2h_pos,
        new_jp2h_lbox,
        pclr_pos,
        new_pclr_lbox,
        target as u16,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_framing_repair_mct(input@, limits, error)
        || (crate::specs::part2_framing_repair_mct(input@, limits, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_mono_mct(
    input: &[u8],
    limits: &ResourceLimits,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
        reveal(crate::specs::raw_repair_result);
    }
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

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures crate::recovery::repair_outcome(result)
            == crate::specs::part2_framing_repair_trailing_eol(input@, limits, error)
        || (crate::specs::part2_framing_repair_trailing_eol(input@, limits, error).is_ok()
            && crate::recovery::repair_outcome(result) == Err(DecodeError::AllocationFailed)),
))]
fn recover_trailing_eol(
    input: &[u8],
    limits: &ResourceLimits,
    error: DecodeError,
) -> Result<Vec<u8>, DecodeError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::recovery::repair_outcome);
        reveal(crate::specs::raw_repair_result);
    }
    let end = if input.len() >= 4
        && input[input.len() - 4] == 0xff
        && input[input.len() - 3] == 0xd9
        && input[input.len() - 2] == 0x0d
        && input[input.len() - 1] == 0x0a
    {
        input.len() - 2
    } else if input.len() >= 3
        && input[input.len() - 3] == 0xff
        && input[input.len() - 2] == 0xd9
        && (input[input.len() - 1] == 0x0a || input[input.len() - 1] == 0x0d)
    {
        input.len() - 1
    } else {
        return Err(error);
    };
    admit_framing_repair(end, limits)?;
    let repaired = crate::allocation::copy_values(&input[..end])?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(repaired@ =~= input@.subrange(0, end as int));
    }
    Ok(repaired)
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
    }
    match error {
        DecodeError::MalformedInput {
            offset,
            kind: MalformedKind::InvalidBoxLength,
        } => recover_invalid_box_length(input, limits, offset, error),
        DecodeError::MalformedInput {
            offset,
            kind: MalformedKind::MissingRequiredStructure,
        } => recover_missing_structure(input, limits, offset, error),
        DecodeError::MalformedInput {
            kind: MalformedKind::InvalidTilePart,
            ..
        } => recover_trailing_eol(input, limits, error),
        DecodeError::MalformedInput {
            offset: 0,
            kind: MalformedKind::ContainerCodestreamMismatch,
        } => recover_short_palette(input, limits, error),
        DecodeError::MalformedInput {
            offset: 0,
            kind: MalformedKind::InvalidTransform,
        } => recover_mono_mct(input, limits, error),
        _ => Err(error),
    }
}
