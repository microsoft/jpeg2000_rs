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

pub(crate) open spec fn part2_best_effort_is_jp2_or_raw(input: Seq<u8>) -> bool {
    (input.len() >= 4 && input[0] == 0xffu8 && input[1] == 0x4fu8)
        || (input.len() >= 12
            && input[0] == 0x00u8 && input[1] == 0x00u8 && input[2] == 0x00u8 && input[3] == 0x0cu8
            && input[4] == 0x6au8 && input[5] == 0x50u8 && input[6] == 0x20u8 && input[7] == 0x20u8
            && input[8] == 0x0du8 && input[9] == 0x0au8 && input[10] == 0x87u8 && input[11] == 0x0au8)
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

pub(crate) open spec fn part2_best_effort_repair_value(
    input: Seq<u8>, limits: &crate::ResourceLimits, error: crate::DecodeError,
) -> Result<Seq<u8>, crate::DecodeError> {
    match error {
        crate::DecodeError::MalformedInput { offset, kind: crate::MalformedKind::TrailingData } => {
            if offset > usize::MAX as u64 {
                Err(error)
            } else {
                let pos = offset as usize;
                if pos < 2 || pos >= input.len() || !part2_best_effort_is_jp2_or_raw(input) {
                    Err(error)
                } else if input[pos as int - 2] != 0xffu8 || input[pos as int - 1] != 0xd9u8 {
                    Err(error)
                } else {
                    match part2_best_effort_admit(pos, limits) {
                        Err(failure) => Err(failure),
                        Ok(()) => Ok(input.subrange(0, pos as int)),
                    }
                }
            }
        }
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
