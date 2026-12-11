//! Specifications for bounded best-effort outer recovery.
use super::*;
verus! {

pub(crate) open spec fn part2_best_effort_admit(
    total_bytes: usize, limits: &crate::ResourceLimits,
) -> Result<(), crate::DecodeError> {
    let total = total_bytes as u64;
    if total > crate::limits::resource_input_byte_limit(limits) {
        Err(crate::DecodeError::LimitExceeded {
            resource: crate::Resource::InputBytes,
            limit: crate::limits::resource_input_byte_limit(limits),
            actual: total,
        })
    } else if total > crate::limits::resource_decoded_bytes_limit(limits) {
        Err(crate::DecodeError::LimitExceeded {
            resource: crate::Resource::DecodedBytes,
            limit: crate::limits::resource_decoded_bytes_limit(limits),
            actual: total,
        })
    } else if total as int * 2 > u64::MAX {
        Err(crate::DecodeError::MalformedInput {
            offset: 0, kind: crate::MalformedKind::ArithmeticOverflow,
        })
    } else if (total * 2) as u64 > crate::limits::resource_work_limit(limits) {
        Err(crate::DecodeError::LimitExceeded {
            resource: crate::Resource::WorkUnits,
            limit: crate::limits::resource_work_limit(limits),
            actual: (total * 2) as u64,
        })
    } else {
        Ok(())
    }
}

pub(crate) open spec fn part2_best_effort_is_jp2_signature(input: Seq<u8>) -> bool {
    input.len() >= 12
        && input[0] == 0x00u8 && input[1] == 0x00u8 && input[2] == 0x00u8 && input[3] == 0x0cu8
        && input[4] == 0x6au8 && input[5] == 0x50u8 && input[6] == 0x20u8 && input[7] == 0x20u8
        && input[8] == 0x0du8 && input[9] == 0x0au8 && input[10] == 0x87u8 && input[11] == 0x0au8
}

pub(crate) open spec fn part2_best_effort_is_jp2_or_raw(input: Seq<u8>) -> bool {
    (input.len() >= 4 && input[0] == 0xffu8 && input[1] == 0x4fu8)
        || part2_best_effort_is_jp2_signature(input)
}

pub(crate) open spec fn part2_best_effort_find_jp2c(
    input: Seq<u8>, pos: nat,
) -> Option<(usize, usize, u32, usize)>
    decreases input.len() - pos,
{
    if pos > input.len() || input.len() - pos < 8 {
        None
    } else {
        let lbox = part1_codestream_u32(
            input[pos as int], input[pos as int + 1],
            input[pos as int + 2], input[pos as int + 3],
        );
        let is_jp2c = input[pos as int + 4] == 0x6au8
            && input[pos as int + 5] == 0x70u8
            && input[pos as int + 6] == 0x32u8
            && input[pos as int + 7] == 0x63u8;
        if lbox == 0u32 {
            if is_jp2c {
                Some((pos as usize, (pos + 8) as usize, lbox, input.len() as usize))
            } else {
                None
            }
        } else if lbox == 1u32 {
            if input.len() - pos < 16 {
                None
            } else {
                let hi = part1_codestream_u32(
                    input[pos as int + 8], input[pos as int + 9],
                    input[pos as int + 10], input[pos as int + 11],
                ) as u64;
                let lo = part1_codestream_u32(
                    input[pos as int + 12], input[pos as int + 13],
                    input[pos as int + 14], input[pos as int + 15],
                ) as u64;
                let xlbox = (hi << 32u64) | lo;
                if xlbox < 16u64 || (xlbox as nat) > usize::MAX as nat
                    || pos + (xlbox as nat) > input.len() || pos + (xlbox as nat) > usize::MAX as nat
                {
                    None
                } else {
                    let end = (pos + (xlbox as nat)) as usize;
                    if is_jp2c {
                        Some((pos as usize, (pos + 16) as usize, lbox, end))
                    } else {
                        part2_best_effort_find_jp2c(input, end as nat)
                    }
                }
            }
        } else if lbox < 8u32 || (lbox as nat) > usize::MAX as nat
            || pos + (lbox as nat) > input.len() || pos + (lbox as nat) > usize::MAX as nat
        {
            None
        } else {
            let end = (pos + (lbox as nat)) as usize;
            if is_jp2c {
                Some((pos as usize, (pos + 8) as usize, lbox, end))
            } else {
                part2_best_effort_find_jp2c(input, end as nat)
            }
        }
    }
}

pub(crate) open spec fn part2_best_effort_put8(bytes: Seq<u8>, pos: int, value: u64) -> Seq<u8> {
    bytes
        .update(pos, ((value >> 56u64) & 0xffu64) as u8)
        .update(pos + 1, ((value >> 48u64) & 0xffu64) as u8)
        .update(pos + 2, ((value >> 40u64) & 0xffu64) as u8)
        .update(pos + 3, ((value >> 32u64) & 0xffu64) as u8)
        .update(pos + 4, ((value >> 24u64) & 0xffu64) as u8)
        .update(pos + 5, ((value >> 16u64) & 0xffu64) as u8)
        .update(pos + 6, ((value >> 8u64) & 0xffu64) as u8)
        .update(pos + 7, (value & 0xffu64) as u8)
}

pub(crate) open spec fn part2_best_effort_can_append_eoc(
    input: Seq<u8>, pos: nat, saw_sot: bool,
) -> bool
    decreases input.len() - pos,
{
    if pos == input.len() {
        saw_sot
    } else if pos > input.len() || input.len() - pos < 4 {
        false
    } else {
        let m0 = input[pos as int];
        let m1 = input[pos as int + 1];
        if m0 != 0xffu8 {
            false
        } else if m1 == 0x90u8 {
            if input.len() - pos < 12 {
                false
            } else {
                let lsot = part1_marker_value(input[pos as int + 2], input[pos as int + 3]);
                if lsot != 10u16 {
                    false
                } else {
                    let psot = part1_codestream_u32(
                        input[pos as int + 6], input[pos as int + 7],
                        input[pos as int + 8], input[pos as int + 9],
                    );
                    if psot == 0u32 {
                        part2_best_effort_find_sod(input, pos + 12).is_some()
                    } else if (psot as nat) > usize::MAX as nat || psot < 14u32
                        || pos + (psot as nat) > usize::MAX as nat
                        || pos + (psot as nat) > input.len()
                    {
                        false
                    } else {
                        let next = (pos + (psot as nat)) as usize;
                        match part2_best_effort_find_sod(input, pos + 12) {
                            Some(sod_end) if sod_end <= next =>
                                part2_best_effort_can_append_eoc(input, next as nat, true),
                            _ => false,
                        }
                    }
                }
            }
        } else if !saw_sot && m1 >= 0x50u8 && m1 <= 0x8fu8 {
            let length = part1_marker_value(input[pos as int + 2], input[pos as int + 3]) as nat;
            if length < 2 || pos + 2 + length > input.len() || pos + 2 + length > usize::MAX as nat {
                false
            } else {
                part2_best_effort_can_append_eoc(input, pos + 2 + length, false)
            }
        } else {
            false
        }
    }
}

pub(crate) open spec fn part2_best_effort_find_sod(input: Seq<u8>, pos: nat) -> Option<usize>
    decreases input.len() - pos,
{
    if pos > input.len() || input.len() - pos < 2 {
        None
    } else {
        let m0 = input[pos as int];
        let m1 = input[pos as int + 1];
        if m0 != 0xffu8 {
            None
        } else if m1 == 0x93u8 {
            Some((pos + 2) as usize)
        } else if m1 < 0x50u8 || m1 > 0x8fu8 || input.len() - pos < 4 {
            None
        } else {
            let length = part1_marker_value(input[pos as int + 2], input[pos as int + 3]) as nat;
            if length < 2 || pos + 2 + length > input.len() || pos + 2 + length > usize::MAX as nat {
                None
            } else {
                part2_best_effort_find_sod(input, pos + 2 + length)
            }
        }
    }
}

pub(crate) open spec fn part2_best_effort_last_zero_sot_sod(input: Seq<u8>, pos: nat) -> Option<usize>
    decreases input.len() - pos,
{
    if pos > input.len() || input.len() - pos < 4 {
        None
    } else {
        let m0 = input[pos as int];
        let m1 = input[pos as int + 1];
        if m0 != 0xffu8 {
            None
        } else if m1 == 0x90u8 {
            if input.len() - pos < 12 {
                None
            } else {
                let lsot = part1_marker_value(input[pos as int + 2], input[pos as int + 3]);
                if lsot != 10u16 {
                    None
                } else {
                    let psot = part1_codestream_u32(
                        input[pos as int + 6], input[pos as int + 7],
                        input[pos as int + 8], input[pos as int + 9],
                    );
                    if psot == 0u32 {
                        part2_best_effort_find_sod(input, pos + 12)
                    } else if (psot as nat) > usize::MAX as nat || psot < 12u32
                        || pos + (psot as nat) > usize::MAX as nat
                        || pos + (psot as nat) > input.len()
                    {
                        None
                    } else {
                        part2_best_effort_last_zero_sot_sod(input, pos + (psot as nat))
                    }
                }
            }
        } else if m1 >= 0x50u8 && m1 <= 0x8fu8 {
            let length = part1_marker_value(input[pos as int + 2], input[pos as int + 3]) as nat;
            if length < 2 || pos + 2 + length > input.len() || pos + 2 + length > usize::MAX as nat {
                None
            } else {
                part2_best_effort_last_zero_sot_sod(input, pos + 2 + length)
            }
        } else {
            None
        }
    }
}

pub(crate) open spec fn part2_best_effort_zero4(bytes: Seq<u8>, pos: int) -> Seq<u8> {
    bytes.update(pos, 0u8).update(pos + 1, 0u8).update(pos + 2, 0u8).update(pos + 3, 0u8)
}

pub(crate) open spec fn part2_best_effort_repair_trailing(
    input: Seq<u8>, limits: &crate::ResourceLimits, offset: u64, error: crate::DecodeError,
) -> Result<Seq<u8>, crate::DecodeError> {
    if offset > usize::MAX as u64 || !part2_best_effort_is_jp2_or_raw(input) {
        Err(error)
    } else {
        let pos = offset as usize;
        if pos >= 2 && pos < input.len()
            && input[pos as int - 2] == 0xffu8
            && input[pos as int - 1] == 0xd9u8
        {
            match part2_best_effort_admit(pos, limits) {
                Err(failure) => Err(failure),
                Ok(()) => Ok(input.subrange(0, pos as int)),
            }
        } else if part2_best_effort_is_jp2_signature(input) {
            match part2_best_effort_find_jp2c(input, 12) {
                None => Err(error),
                Some((jp2c_pos, payload_start, lbox, _jp2c_end)) => {
                    if (payload_start as nat) + (pos as nat) > usize::MAX as nat {
                        Err(error)
                    } else {
                        let abs_pos = (payload_start + pos) as usize;
                        if abs_pos < payload_start + 2 || abs_pos >= input.len()
                            || input[abs_pos as int - 2] != 0xffu8
                            || input[abs_pos as int - 1] != 0xd9u8
                        {
                            Err(error)
                        } else {
                            match part2_best_effort_admit(abs_pos, limits) {
                                Err(failure) => Err(failure),
                                Ok(()) => {
                                    let prefix = input.subrange(0, abs_pos as int);
                                    if lbox >= 8u32 {
                                        Ok(part2_best_effort_zero4(prefix, jp2c_pos as int))
                                    } else if lbox == 1u32 {
                                        Ok(part2_best_effort_put8(prefix, jp2c_pos as int + 8, (abs_pos - jp2c_pos) as u64))
                                    } else {
                                        Ok(prefix)
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else {
            Err(error)
        }
    }
}

pub(crate) open spec fn part2_best_effort_repair_missing_eoc(
    input: Seq<u8>, limits: &crate::ResourceLimits, error: crate::DecodeError,
) -> Result<Seq<u8>, crate::DecodeError> {
    if input.len() < 14
        || (input[input.len() - 2] == 0xffu8 && input[input.len() - 1] == 0xd9u8)
    {
        Err(error)
    } else if input[0] == 0xffu8 && input[1] == 0x4fu8 {
        if !part2_best_effort_can_append_eoc(input, 2, false) {
            Err(error)
        } else if input.len() + 2 > usize::MAX as nat {
            Err(crate::DecodeError::MalformedInput {
                offset: 0, kind: crate::MalformedKind::ArithmeticOverflow,
            })
        } else {
            match part2_best_effort_admit((input.len() + 2) as usize, limits) {
                Err(failure) => Err(failure),
                Ok(()) => Ok(input + seq![0xffu8, 0xd9u8]),
            }
        }
    } else if part2_best_effort_is_jp2_signature(input) {
        match part2_best_effort_find_jp2c(input, 12) {
            None => Err(error),
            Some((jp2c_pos, payload_start, lbox, jp2c_end)) => {
                if jp2c_end != input.len()
                    || input.len() - payload_start < 14
                    || input[payload_start as int] != 0xffu8
                    || input[payload_start as int + 1] != 0x4fu8
                    || !part2_best_effort_can_append_eoc(input.subrange(payload_start as int, input.len() as int), 2, false)
                {
                    Err(error)
                } else if input.len() + 2 > usize::MAX as nat {
                    Err(crate::DecodeError::MalformedInput {
                        offset: 0, kind: crate::MalformedKind::ArithmeticOverflow,
                    })
                } else {
                    let total = (input.len() + 2) as usize;
                    match part2_best_effort_admit(total, limits) {
                        Err(failure) => Err(failure),
                        Ok(()) => {
                            let extended = input + seq![0xffu8, 0xd9u8];
                            if lbox >= 8u32 {
                                Ok(part2_best_effort_zero4(extended, jp2c_pos as int))
                            } else if lbox == 1u32 {
                                Ok(part2_best_effort_put8(extended, jp2c_pos as int + 8, (total - jp2c_pos) as u64))
                            } else {
                                Ok(extended)
                            }
                        }
                    }
                }
            }
        }
    } else {
        Err(error)
    }
}

pub(crate) open spec fn part2_best_effort_repair_value(
    input: Seq<u8>, limits: &crate::ResourceLimits, error: crate::DecodeError,
) -> Result<Seq<u8>, crate::DecodeError> {
    match error {
        crate::DecodeError::MalformedInput { offset, kind: crate::MalformedKind::TrailingData } =>
            part2_best_effort_repair_trailing(input, limits, offset, error),
        crate::DecodeError::MalformedInput { kind: crate::MalformedKind::Truncated, .. } =>
            part2_best_effort_repair_missing_eoc(input, limits, error),
        crate::DecodeError::MalformedInput { offset, kind: crate::MalformedKind::InvalidTilePart } => {
            if input.len() < 14 || input[0] != 0xffu8 || input[1] != 0x4fu8 || offset > usize::MAX as u64 {
                Err(error)
            } else {
                let pos = offset as usize;
                if pos > input.len() || input.len() - pos < 12 {
                    Err(error)
                } else if input[pos as int] != 0xffu8
                    || input[pos as int + 1] != 0x90u8
                    || input[pos as int + 2] != 0x00u8
                    || input[pos as int + 3] != 0x0au8
                    || (input[input.len() - 2] == 0xffu8 && input[input.len() - 1] == 0xd9u8)
                {
                    Err(error)
                } else {
                    let psot = part1_codestream_u32(
                        input[pos as int + 6], input[pos as int + 7],
                        input[pos as int + 8], input[pos as int + 9],
                    );
                    if (psot as u64) <= (input.len() - pos) as u64 {
                        Err(error)
                    } else if input.len() + 2 > usize::MAX as nat {
                        Err(crate::DecodeError::MalformedInput {
                            offset: 0, kind: crate::MalformedKind::ArithmeticOverflow,
                        })
                    } else {
                        match part2_best_effort_admit((input.len() + 2) as usize, limits) {
                            Err(failure) => Err(failure),
                            Ok(()) => Ok(part2_best_effort_zero4(
                                input + seq![0xffu8, 0xd9u8],
                                pos as int + 6,
                            )),
                        }
                    }
                }
            }
        }
        _ => Err(error),
    }
}

pub(crate) open spec fn part2_best_effort_truncate_value(
    input: Seq<u8>, limits: &crate::ResourceLimits, error: crate::DecodeError,
) -> Result<Seq<u8>, crate::DecodeError> {
    match error {
        crate::DecodeError::MalformedInput { offset, kind: crate::MalformedKind::Truncated } => {
            if input.len() < 16
                || input[0] != 0xffu8
                || input[1] != 0x4fu8
                || input[input.len() - 2] != 0xffu8
                || input[input.len() - 1] != 0xd9u8
                || offset > usize::MAX as u64
            {
                Err(error)
            } else {
                let pkt_offset = offset as usize;
                match part2_best_effort_last_zero_sot_sod(input, 2) {
                    None => Err(error),
                    Some(sod_end) => if (sod_end as nat) + (pkt_offset as nat) > usize::MAX as nat {
                        Err(error)
                    } else {
                        let cut = (sod_end + pkt_offset) as usize;
                        if cut >= input.len() - 2 {
                            Err(error)
                        } else if (cut as nat) + 2 > usize::MAX as nat {
                            Err(crate::DecodeError::MalformedInput {
                                offset: 0, kind: crate::MalformedKind::ArithmeticOverflow,
                            })
                        } else {
                            match part2_best_effort_admit((cut + 2) as usize, limits) {
                                Err(failure) => Err(failure),
                                Ok(()) => Ok(input.subrange(0, cut as int) + seq![0xffu8, 0xd9u8]),
                            }
                        }
                    },
                }
            }
        }
        _ => Err(error),
    }
}

}
