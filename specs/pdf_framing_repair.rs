//! Bounded outer framing repairs for real-world malformed PDF streams.
use super::*;
verus! {

pub(crate) open spec fn part2_framing_retry(error: crate::DecodeError) -> bool {
    match error {
        crate::DecodeError::MalformedInput { kind: crate::MalformedKind::InvalidBoxLength, .. } => true,
        crate::DecodeError::MalformedInput { kind: crate::MalformedKind::InvalidTilePart, .. } => true,
        crate::DecodeError::MalformedInput { offset: 0, kind: crate::MalformedKind::InvalidTransform } => true,
        _ => false,
    }
}

pub(crate) open spec fn part2_framing_admit(
    input_bytes: usize, limits: &crate::ResourceLimits,
) -> Result<(), crate::DecodeError> {
    if input_bytes as int + 2 > usize::MAX {
        Err(crate::DecodeError::MalformedInput {
            offset: 0, kind: crate::MalformedKind::ArithmeticOverflow,
        })
    } else {
        let total = (input_bytes as int + 2) as u64;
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
}

pub(crate) open spec fn part2_framing_is_raw_codestream(input: Seq<u8>) -> bool {
    input.len() >= 42
        && input[0] == 0xffu8 && input[1] == 0x4fu8
        && input[2] == 0xffu8 && input[3] == 0x51u8
}

pub(crate) open spec fn part2_framing_single_tile_siz(input: Seq<u8>) -> bool {
    let xsiz = part1_codestream_u32(input[8], input[9], input[10], input[11]);
    let ysiz = part1_codestream_u32(input[12], input[13], input[14], input[15]);
    let xosiz = part1_codestream_u32(input[16], input[17], input[18], input[19]);
    let yosiz = part1_codestream_u32(input[20], input[21], input[22], input[23]);
    let xtsiz = part1_codestream_u32(input[24], input[25], input[26], input[27]);
    let ytsiz = part1_codestream_u32(input[28], input[29], input[30], input[31]);
    let xtosiz = part1_codestream_u32(input[32], input[33], input[34], input[35]);
    let ytosiz = part1_codestream_u32(input[36], input[37], input[38], input[39]);
    xtsiz > 0 && ytsiz > 0
        && xtosiz <= xosiz && ytosiz <= yosiz
        && xosiz < xsiz && yosiz < ysiz
        && (xsiz as u64) <= (xtosiz as u64) + (xtsiz as u64)
        && (ysiz as u64) <= (ytosiz as u64) + (ytsiz as u64)
}

pub(crate) open spec fn part2_framing_find_cod_mct(input: Seq<u8>, pos: nat) -> Option<usize>
    decreases input.len() - pos,
{
    if pos > input.len() || input.len() - pos < 4 {
        None
    } else {
        let m0 = input[pos as int];
        let m1 = input[pos as int + 1];
        if m0 != 0xffu8 || m1 == 0x90u8 || m1 < 0x50u8 || m1 > 0x8fu8 {
            None
        } else {
            let length = part1_marker_value(input[pos as int + 2], input[pos as int + 3]) as nat;
            if length < 2 || pos + 2 + length > input.len() || pos + 2 + length > usize::MAX {
                None
            } else if m1 == 0x52u8 {
                if length >= 12 && pos + 8 < pos + 2 + length && input[pos as int + 8] == 1u8 {
                    Some(pos as usize)
                } else {
                    None
                }
            } else {
                part2_framing_find_cod_mct(input, pos + 2 + length)
            }
        }
    }
}

pub(crate) open spec fn part2_framing_zero4(bytes: Seq<u8>, pos: int) -> Seq<u8> {
    bytes.update(pos, 0u8).update(pos + 1, 0u8).update(pos + 2, 0u8).update(pos + 3, 0u8)
}

pub(crate) open spec fn part2_framing_repair_value(
    input: Seq<u8>, limits: &crate::ResourceLimits, error: crate::DecodeError,
) -> Result<Seq<u8>, crate::DecodeError> {
    match error {
        crate::DecodeError::MalformedInput { offset, kind: crate::MalformedKind::InvalidBoxLength } => {
            if offset > usize::MAX as u64 {
                Err(error)
            } else {
                let pos = offset as usize;
                if pos > input.len() || input.len() - pos < 10 {
                    Err(error)
                } else if input[pos as int + 4] != 0x6au8
                    || input[pos as int + 5] != 0x70u8
                    || input[pos as int + 6] != 0x32u8
                    || input[pos as int + 7] != 0x63u8
                    || input[pos as int + 8] != 0xffu8
                    || input[pos as int + 9] != 0x4fu8
                    || input[input.len() - 2] != 0xffu8
                    || input[input.len() - 1] != 0xd9u8
                {
                    Err(error)
                } else {
                    let declared = part1_codestream_u32(
                        input[pos as int], input[pos as int + 1],
                        input[pos as int + 2], input[pos as int + 3],
                    );
                    if (declared as u64) <= (input.len() - pos) as u64 {
                        Err(error)
                    } else {
                        match part2_framing_admit(input.len() as usize, limits) {
                            Err(failure) => Err(failure),
                            Ok(()) => Ok(part2_framing_zero4(input, pos as int)),
                        }
                    }
                }
            }
        }
        crate::DecodeError::MalformedInput { offset, kind: crate::MalformedKind::InvalidTilePart } => {
            if !part2_framing_is_raw_codestream(input) || !part2_framing_single_tile_siz(input) {
                Err(error)
            } else if offset > usize::MAX as u64 {
                Err(error)
            } else {
                let pos = offset as usize;
                if pos > input.len() || input.len() - pos < 12 {
                    Err(error)
                } else if input[pos as int] != 0xffu8
                    || input[pos as int + 1] != 0x90u8
                    || input[pos as int + 2] != 0x00u8
                    || input[pos as int + 3] != 0x0au8
                    || input[pos as int + 4] != 0x00u8
                    || input[pos as int + 5] != 0x00u8
                    || input[pos as int + 10] != 0x00u8
                    || input[pos as int + 11] > 1u8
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
                    } else {
                        match part2_framing_admit(input.len() as usize, limits) {
                            Err(failure) => Err(failure),
                            Ok(()) => Ok(part2_framing_zero4(input + seq![0xffu8, 0xd9u8], pos as int + 6)),
                        }
                    }
                }
            }
        }
        crate::DecodeError::MalformedInput { offset: 0, kind: crate::MalformedKind::InvalidTransform } => {
            if !part2_framing_is_raw_codestream(input) || input[40] != 0u8 || input[41] != 1u8 {
                Err(error)
            } else {
                match part2_framing_find_cod_mct(input, 2) {
                    None => Err(error),
                    Some(cod_pos) => match part2_framing_admit(input.len() as usize, limits) {
                        Err(failure) => Err(failure),
                        Ok(()) => Ok(input.update(cod_pos as int + 8, 0u8)),
                    },
                }
            }
        }
        _ => Err(error),
    }
}

pub(crate) closed spec fn part2_framing_repair_result(
    input: Seq<u8>, limits: &crate::ResourceLimits, error: crate::DecodeError,
    result: Result<Seq<u8>, crate::DecodeError>,
) -> bool {
    part2_cold_framed(|events| part2_framing_repair_run(input, limits, error, events), result)
}

pub(crate) proof fn part2_framing_repair_framed(
    input: Seq<u8>, limits: &crate::ResourceLimits, error: crate::DecodeError,
    result: Result<Seq<u8>, crate::DecodeError>,
)
    requires result == part2_framing_repair_value(input, limits, error)
        || (part2_framing_repair_value(input, limits, error).is_ok()
            && result == Err(crate::DecodeError::AllocationFailed)),
    ensures part2_framing_repair_result(input, limits, error, result),
{
    match part2_framing_repair_value(input, limits, error) {
        Err(failure) => {
            let prefix = Seq::<Part2JpipSnapshotEvent>::empty();
            assert forall|tail| #[trigger] part2_framing_repair_run(input, limits, error, prefix + tail)
                == Some((Err(failure), tail)) by {
                assert(prefix + tail =~= tail);
            }
            assert(part2_cold_prefix(|events| part2_framing_repair_run(input, limits, error, events), prefix, Err(failure)));
        }
        Ok(repaired) => {
            let succeeded = result.is_ok();
            let ev = Part2JpipSnapshotEvent::PdfEocCopy {
                input,
                elements: repaired.len() as usize,
                succeeded,
            };
            let prefix = seq![ev];
            assert forall|tail| #[trigger] part2_framing_repair_run(input, limits, error, prefix + tail)
                == Some((result, tail)) by {
                assert((prefix + tail).drop_first() =~= tail);
            }
            assert(part2_cold_prefix(|events| part2_framing_repair_run(input, limits, error, events), prefix, result));
        }
    }
}

pub(crate) open spec fn part2_framing_repair_run(
    input: Seq<u8>, limits: &crate::ResourceLimits, error: crate::DecodeError,
    events: Seq<Part2JpipSnapshotEvent>,
) -> Part2ColdRun<Seq<u8>> {
    match part2_framing_repair_value(input, limits, error) {
        Err(failure) => Some((Err(failure), events)),
        Ok(repaired) => if events.len() == 0 {
            None
        } else {
            match events[0] {
                Part2JpipSnapshotEvent::PdfEocCopy {
                    input: ev_in,
                    elements,
                    succeeded,
                } if ev_in == input && elements == repaired.len() as usize => {
                    if !succeeded {
                        Some((Err(crate::DecodeError::AllocationFailed), events.drop_first()))
                    } else {
                        Some((Ok(repaired), events.drop_first()))
                    }
                }
                _ => None,
            }
        },
    }
}

pub(crate) open spec fn part2_pdf_framing_run<T>(
    input: Seq<u8>, limits: &crate::ResourceLimits,
    base: spec_fn(Seq<u8>, Seq<Part2JpipSnapshotEvent>) -> Part2ColdRun<T>,
    events: Seq<Part2JpipSnapshotEvent>,
) -> Part2ColdRun<T> {
    match base(input, events) {
        Some((Err(error), rest)) => if !part2_framing_retry(error) {
            Some((Err(error), rest))
        } else {
            match part2_framing_repair_value(input, limits, error) {
                Err(failure) => Some((Err(failure), rest)),
                Ok(repaired) => if rest.len() == 0 {
                    None
                } else {
                    match rest[0] {
                        Part2JpipSnapshotEvent::PdfEocCopy {
                            input: ev_in,
                            elements,
                            succeeded,
                        } if ev_in == input && elements == repaired.len() as usize => {
                            if !succeeded {
                                Some((Err(crate::DecodeError::AllocationFailed), rest.drop_first()))
                            } else {
                                base(repaired, rest.drop_first())
                            }
                        }
                        _ => None,
                    }
                },
            }
        },
        other => other,
    }
}

pub(crate) proof fn part2_framing_passthrough<T>(
    input: Seq<u8>, limits: &crate::ResourceLimits,
    base: spec_fn(Seq<u8>, Seq<Part2JpipSnapshotEvent>) -> Part2ColdRun<T>,
    first: Result<T, crate::DecodeError>,
)
    requires part2_cold_framed(|events| base(input, events), first),
        match first { Err(error) => !part2_framing_retry(error), Ok(_) => true },
    ensures part2_cold_framed(|events| part2_pdf_framing_run(input, limits, base, events), first),
        forall|other: spec_fn(Seq<Part2JpipSnapshotEvent>) -> Part2ColdRun<T>|
            (forall|events| #[trigger] other(events) == part2_pdf_framing_run(input, limits, base, events))
                ==> #[trigger] part2_cold_framed(other, first),
{
    let prefix = part2_cold_witness(|events| base(input, events), first);
    assert forall|tail| #[trigger] part2_pdf_framing_run(input, limits, base, prefix + tail)
        == Some((first, tail)) by {
        part2_cold_prefix_at(|events| base(input, events), prefix, first, tail);
    }
    assert(part2_cold_prefix(|events| part2_pdf_framing_run(input, limits, base, events), prefix, first));
    part2_decode_eta(|events| part2_pdf_framing_run(input, limits, base, events), first);
}

pub(crate) proof fn part2_framing_repair_failed<T>(
    input: Seq<u8>, limits: &crate::ResourceLimits,
    base: spec_fn(Seq<u8>, Seq<Part2JpipSnapshotEvent>) -> Part2ColdRun<T>,
    error: crate::DecodeError, failure: crate::DecodeError,
)
    requires part2_framing_retry(error),
        part2_cold_framed(|events| base(input, events), Err(error)),
        part2_framing_repair_result(input, limits, error, Err(failure)),
    ensures part2_cold_framed(|events| part2_pdf_framing_run(input, limits, base, events), Err(failure)),
        forall|other: spec_fn(Seq<Part2JpipSnapshotEvent>) -> Part2ColdRun<T>|
            (forall|events| #[trigger] other(events) == part2_pdf_framing_run(input, limits, base, events))
                ==> #[trigger] part2_cold_framed(other, Err(failure)),
{
    let first_prefix = part2_cold_witness(|events| base(input, events), Err(error));
    let repair_prefix = part2_cold_witness(|events| part2_framing_repair_run(input, limits, error, events), Err(failure));
    let prefix = first_prefix + repair_prefix;
    assert forall|tail| #[trigger] part2_pdf_framing_run(input, limits, base, prefix + tail)
        == Some((Err(failure), tail)) by {
        assert(prefix + tail =~= first_prefix + (repair_prefix + tail));
        part2_cold_prefix_at(|events| base(input, events), first_prefix, Err(error), repair_prefix + tail);
        part2_cold_prefix_at(|events| part2_framing_repair_run(input, limits, error, events), repair_prefix, Err(failure), tail);
    }
    assert(part2_cold_prefix(|events| part2_pdf_framing_run(input, limits, base, events), prefix, Err(failure)));
    part2_decode_eta(|events| part2_pdf_framing_run(input, limits, base, events), Err(failure));
}

pub(crate) proof fn part2_framing_retried<T>(
    input: Seq<u8>, limits: &crate::ResourceLimits,
    base: spec_fn(Seq<u8>, Seq<Part2JpipSnapshotEvent>) -> Part2ColdRun<T>,
    error: crate::DecodeError, repaired: Seq<u8>, second: Result<T, crate::DecodeError>,
)
    requires part2_framing_retry(error),
        part2_cold_framed(|events| base(input, events), Err(error)),
        part2_framing_repair_value(input, limits, error) == Ok(repaired),
        part2_cold_framed(|events| base(repaired, events), second),
    ensures part2_cold_framed(|events| part2_pdf_framing_run(input, limits, base, events), second),
        forall|other: spec_fn(Seq<Part2JpipSnapshotEvent>) -> Part2ColdRun<T>|
            (forall|events| #[trigger] other(events) == part2_pdf_framing_run(input, limits, base, events))
                ==> #[trigger] part2_cold_framed(other, second),
{
    let first_prefix = part2_cold_witness(|events| base(input, events), Err(error));
    let second_prefix = part2_cold_witness(|events| base(repaired, events), second);
    let ev = Part2JpipSnapshotEvent::PdfEocCopy {
        input,
        elements: repaired.len() as usize,
        succeeded: true,
    };
    let prefix = first_prefix + seq![ev] + second_prefix;
    assert forall|tail| #[trigger] part2_pdf_framing_run(input, limits, base, prefix + tail)
        == Some((second, tail)) by {
        let rest = seq![ev] + (second_prefix + tail);
        assert(prefix + tail =~= first_prefix + rest);
        part2_cold_prefix_at(|events| base(input, events), first_prefix, Err(error), rest);
        assert(rest.drop_first() =~= second_prefix + tail);
        part2_cold_prefix_at(|events| base(repaired, events), second_prefix, second, tail);
    }
    assert(part2_cold_prefix(|events| part2_pdf_framing_run(input, limits, base, events), prefix, second));
    part2_decode_eta(|events| part2_pdf_framing_run(input, limits, base, events), second);
}

pub(crate) open spec fn part2_pdf_framing_typed_run(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
    events: Seq<Part2JpipSnapshotEvent>,
) -> Part2ColdRun<Part2PdfTyped> {
    part2_pdf_framing_run(input, limits,
        |bytes, calls| part2_pdf_count_typed_run(bytes, requested, limits, calls), events)
}

pub(crate) open spec fn part2_pdf_framing_reconstructed_run(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
    events: Seq<Part2JpipSnapshotEvent>,
) -> Part2ColdRun<Part2PdfReconstructed> {
    part2_pdf_framing_run(input, limits,
        |bytes, calls| part2_pdf_count_reconstructed_run(bytes, requested, limits, calls), events)
}

pub(crate) open spec fn part2_pdf_framing_inspect_run(
    input: Seq<u8>, limits: &crate::ResourceLimits,
    events: Seq<Part2JpipSnapshotEvent>,
) -> Part2ColdRun<Part2RawCodestreamInfo> {
    part2_pdf_framing_run(input, limits,
        |bytes, calls| part2_pdf_count_inspect_run(bytes, limits, calls), events)
}

pub closed spec fn part2_pdf_framing_typed_result(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
    result: Result<Part2PdfTyped, crate::DecodeError>,
) -> bool {
    part2_cold_framed(|events| part2_pdf_framing_typed_run(input, requested, limits, events), result)
}

pub closed spec fn part2_pdf_framing_reconstructed_result(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
    result: Result<Part2PdfReconstructed, crate::DecodeError>,
) -> bool {
    part2_cold_framed(|events| part2_pdf_framing_reconstructed_run(input, requested, limits, events), result)
}

pub closed spec fn part2_pdf_framing_inspect_result(
    input: Seq<u8>, limits: &crate::ResourceLimits,
    result: Result<Part2RawCodestreamInfo, crate::DecodeError>,
) -> bool {
    part2_cold_framed(|events| part2_pdf_framing_inspect_run(input, limits, events), result)
}

pub closed spec fn part2_pdf_framing_typed_value(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
) -> Result<Part2PdfTyped, crate::DecodeError> {
    match part2_pdf_count_typed_value(input, requested, limits) {
        Err(error) => if !part2_framing_retry(error) { Err(error) } else {
            match part2_framing_repair_value(input, limits, error) {
                Err(failure) => Err(failure),
                Ok(repaired) => part2_pdf_count_typed_value(repaired, requested, limits),
            }
        },
        Ok(value) => Ok(value),
    }
}

pub closed spec fn part2_pdf_framing_reconstructed_value(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
) -> Result<Part2PdfReconstructed, crate::DecodeError> {
    match part2_pdf_count_reconstructed_value(input, requested, limits) {
        Err(error) => if !part2_framing_retry(error) { Err(error) } else {
            match part2_framing_repair_value(input, limits, error) {
                Err(failure) => Err(failure),
                Ok(repaired) => part2_pdf_count_reconstructed_value(repaired, requested, limits),
            }
        },
        Ok(value) => Ok(value),
    }
}

pub closed spec fn part2_pdf_framing_inspect_value(
    input: Seq<u8>, limits: &crate::ResourceLimits,
) -> Result<Part2RawCodestreamInfo, crate::DecodeError> {
    match part2_pdf_count_inspect_value(input, limits) {
        Err(error) => if !part2_framing_retry(error) { Err(error) } else {
            match part2_framing_repair_value(input, limits, error) {
                Err(failure) => Err(failure),
                Ok(repaired) => part2_pdf_count_inspect_value(repaired, limits),
            }
        },
        Ok(value) => Ok(value),
    }
}

pub(crate) proof fn part2_pdf_framing_contracts_unfold(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
)
    ensures
        forall|result| #[trigger] part2_pdf_framing_typed_result(input, requested, limits, result)
            == part2_cold_framed(|events| part2_pdf_framing_typed_run(input, requested, limits, events), result),
        forall|result| #[trigger] part2_pdf_framing_reconstructed_result(input, requested, limits, result)
            == part2_cold_framed(|events| part2_pdf_framing_reconstructed_run(input, requested, limits, events), result),
        forall|result| #[trigger] part2_pdf_framing_inspect_result(input, limits, result)
            == part2_cold_framed(|events| part2_pdf_framing_inspect_run(input, limits, events), result),
        part2_pdf_framing_typed_value(input, requested, limits) == match part2_pdf_count_typed_value(input, requested, limits) {
            Err(error) => if !part2_framing_retry(error) { Err(error) } else {
                match part2_framing_repair_value(input, limits, error) {
                    Err(failure) => Err(failure),
                    Ok(repaired) => part2_pdf_count_typed_value(repaired, requested, limits),
                }
            },
            Ok(value) => Ok(value),
        },
        part2_pdf_framing_reconstructed_value(input, requested, limits) == match part2_pdf_count_reconstructed_value(input, requested, limits) {
            Err(error) => if !part2_framing_retry(error) { Err(error) } else {
                match part2_framing_repair_value(input, limits, error) {
                    Err(failure) => Err(failure),
                    Ok(repaired) => part2_pdf_count_reconstructed_value(repaired, requested, limits),
                }
            },
            Ok(value) => Ok(value),
        },
        part2_pdf_framing_inspect_value(input, limits) == match part2_pdf_count_inspect_value(input, limits) {
            Err(error) => if !part2_framing_retry(error) { Err(error) } else {
                match part2_framing_repair_value(input, limits, error) {
                    Err(failure) => Err(failure),
                    Ok(repaired) => part2_pdf_count_inspect_value(repaired, limits),
                }
            },
            Ok(value) => Ok(value),
        },
{}

pub(crate) proof fn part2_pdf_count_frames_unfold(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
)
    ensures
        forall|result| #[trigger] part2_pdf_count_typed_result(input, requested, limits, result)
            ==> part2_cold_framed(|events| part2_pdf_count_typed_run(input, requested, limits, events), result),
        forall|result| #[trigger] part2_pdf_count_reconstructed_result(input, requested, limits, result)
            ==> part2_cold_framed(|events| part2_pdf_count_reconstructed_run(input, requested, limits, events), result),
        forall|result| #[trigger] part2_pdf_count_inspect_result(input, limits, result)
            ==> part2_cold_framed(|events| part2_pdf_count_inspect_run(input, limits, events), result),
{
    part2_pdf_count_contracts_unfold(input, requested, limits);
}

pub(crate) proof fn part2_framing_repair_normal(
    input: Seq<u8>, limits: &crate::ResourceLimits, error: crate::DecodeError,
)
    ensures part2_framing_repair_result(input, limits, error, part2_framing_repair_value(input, limits, error)),
{
    part2_framing_repair_framed(input, limits, error, part2_framing_repair_value(input, limits, error));
}

pub(crate) proof fn part2_pdf_framing_typed_normal(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
)
    ensures part2_pdf_framing_typed_result(input, requested, limits,
        part2_pdf_framing_typed_value(input, requested, limits)),
{
    let base = |bytes, calls| part2_pdf_count_typed_run(bytes, requested, limits, calls);
    part2_pdf_count_typed_normal(input, requested, limits);
    part2_pdf_count_frames_unfold(input, requested, limits);
    part2_pdf_framing_contracts_unfold(input, requested, limits);
    let first = part2_pdf_count_typed_value(input, requested, limits);
    part2_decode_eta(|events| part2_pdf_count_typed_run(input, requested, limits, events), first);
    match first {
        Err(error) => if !part2_framing_retry(error) {
            part2_framing_passthrough(input, limits, base, Err(error));
        } else {
            match part2_framing_repair_value(input, limits, error) {
                Err(failure) => {
                    part2_framing_repair_normal(input, limits, error);
                    part2_framing_repair_failed(input, limits, base, error, failure);
                }
                Ok(repaired) => {
                    part2_pdf_count_typed_normal(repaired, requested, limits);
                    part2_pdf_count_frames_unfold(repaired, requested, limits);
                    let second = part2_pdf_count_typed_value(repaired, requested, limits);
                    part2_decode_eta(|events| part2_pdf_count_typed_run(repaired, requested, limits, events), second);
                    part2_framing_retried(input, limits, base, error, repaired, second);
                }
            }
        },
        Ok(value) => part2_framing_passthrough(input, limits, base, Ok(value)),
    }
}

pub(crate) proof fn part2_pdf_framing_reconstructed_normal(
    input: Seq<u8>, requested: Part2DecodeSelection, limits: &crate::ResourceLimits,
)
    ensures part2_pdf_framing_reconstructed_result(input, requested, limits,
        part2_pdf_framing_reconstructed_value(input, requested, limits)),
{
    let base = |bytes, calls| part2_pdf_count_reconstructed_run(bytes, requested, limits, calls);
    part2_pdf_count_reconstructed_normal(input, requested, limits);
    part2_pdf_count_frames_unfold(input, requested, limits);
    part2_pdf_framing_contracts_unfold(input, requested, limits);
    let first = part2_pdf_count_reconstructed_value(input, requested, limits);
    part2_decode_eta(|events| part2_pdf_count_reconstructed_run(input, requested, limits, events), first);
    match first {
        Err(error) => if !part2_framing_retry(error) {
            part2_framing_passthrough(input, limits, base, Err(error));
        } else {
            match part2_framing_repair_value(input, limits, error) {
                Err(failure) => {
                    part2_framing_repair_normal(input, limits, error);
                    part2_framing_repair_failed(input, limits, base, error, failure);
                }
                Ok(repaired) => {
                    part2_pdf_count_reconstructed_normal(repaired, requested, limits);
                    part2_pdf_count_frames_unfold(repaired, requested, limits);
                    let second = part2_pdf_count_reconstructed_value(repaired, requested, limits);
                    part2_decode_eta(|events| part2_pdf_count_reconstructed_run(repaired, requested, limits, events), second);
                    part2_framing_retried(input, limits, base, error, repaired, second);
                }
            }
        },
        Ok(value) => part2_framing_passthrough(input, limits, base, Ok(value)),
    }
}

pub(crate) proof fn part2_pdf_framing_inspect_normal(
    input: Seq<u8>, limits: &crate::ResourceLimits,
)
    ensures part2_pdf_framing_inspect_result(input, limits,
        part2_pdf_framing_inspect_value(input, limits)),
{
    let base = |bytes, calls| part2_pdf_count_inspect_run(bytes, limits, calls);
    let req = (Part2TileSelection::All, None, 0u8);
    part2_pdf_count_inspect_normal(input, limits);
    part2_pdf_count_frames_unfold(input, req, limits);
    part2_pdf_framing_contracts_unfold(input, req, limits);
    let first = part2_pdf_count_inspect_value(input, limits);
    part2_decode_eta(|events| part2_pdf_count_inspect_run(input, limits, events), first);
    match first {
        Err(error) => if !part2_framing_retry(error) {
            part2_framing_passthrough(input, limits, base, Err(error));
        } else {
            match part2_framing_repair_value(input, limits, error) {
                Err(failure) => {
                    part2_framing_repair_normal(input, limits, error);
                    part2_framing_repair_failed(input, limits, base, error, failure);
                }
                Ok(repaired) => {
                    part2_pdf_count_inspect_normal(repaired, limits);
                    part2_pdf_count_frames_unfold(repaired, req, limits);
                    let second = part2_pdf_count_inspect_value(repaired, limits);
                    part2_decode_eta(|events| part2_pdf_count_inspect_run(repaired, limits, events), second);
                    part2_framing_retried(input, limits, base, error, repaired, second);
                }
            }
        },
        Ok(value) => part2_framing_passthrough(input, limits, base, Ok(value)),
    }
}

}
