//! Verified single-contribution collapse and logical-state equivalence for private legacy tiles.
use super::*;

verus! {

pub(crate) open spec fn private_legacy_style_ok(style: crate::tier1::Tier1CodingStyle) -> bool {
    matches!(style.block_coding, crate::tier1::Tier1BlockCoding::Legacy)
        && !style.force_high_throughput
        && !style.selective_arithmetic_coding_bypass
        && !style.reset_contexts
        && !style.terminate_all_passes
        && !style.segmentation_symbols
        && !style.predictable_termination
}

pub(crate) open spec fn private_ht_style_ok(style: crate::tier1::Tier1CodingStyle) -> bool {
    matches!(style.block_coding, crate::tier1::Tier1BlockCoding::HighThroughput)
        && style.force_high_throughput
}

pub(crate) open spec fn private_lazy_style_ok(style: crate::tier1::Tier1CodingStyle) -> bool {
    private_legacy_style_ok(style) || private_ht_style_ok(style)
}

pub(crate) proof fn private_legacy_segment_passes_all(
    style: crate::tier1::Tier1CodingStyle,
    first: u32,
    count: u32,
)
    requires
        private_legacy_style_ok(style),
        count > 0,
        first as nat + count as nat <= u32::MAX,
    ensures
        part1_legacy_segment_passes(style, first, count) == count,
    decreases count,
{
    if count > 1 {
        assert(!part1_legacy_plan(style, first).terminates_segment);
        private_legacy_segment_passes_all(style, (first + 1) as u32, (count - 1) as u32);
    }
}

pub(crate) open spec fn private_legacy_with_work(s: Tier1DecoderState, work: u64) -> Tier1DecoderState {
    Tier1DecoderState { legacy_decode_work: work, ..s }
}

#[verifier::spinoff_prover]
proof fn private_legacy_ensure_bitplane_work_indep(
    s: Tier1DecoderState,
    work: u64,
)
    ensures
        ({
            let a = part1_legacy_ensure_bitplane(s);
            let b = part1_legacy_ensure_bitplane(private_legacy_with_work(s, work));
            a.0 == b.0 && b.1 == private_legacy_with_work(a.1, work)
        }),
{
    hide(part1_legacy_bitplane_initial);
}

#[verifier::spinoff_prover]
proof fn with_work_plane_bp(
    s: Tier1DecoderState,
    work: u64,
    plane: Tier1RawPlane,
    bp: Part1LegacyBitplane,
)
    ensures
        (Tier1DecoderState { plane, bitplane_state: Some(bp), ..private_legacy_with_work(s, work) })
            == private_legacy_with_work(Tier1DecoderState { plane, bitplane_state: Some(bp), ..s }, work),
{
}

#[verifier::spinoff_prover]
proof fn private_legacy_decode_pass_cleanup_work_indep(
    s: Tier1DecoderState,
    work: u64,
    symbols: Part1LegacySymbols,
)
    ensures
        ({
            let a = part1_legacy_decode_pass(s, symbols, crate::tier1::Tier1PassKind::Cleanup);
            let b = part1_legacy_decode_pass(private_legacy_with_work(s, work), symbols, crate::tier1::Tier1PassKind::Cleanup);
            a.0 == b.0 && b.1 == private_legacy_with_work(a.1, work) && a.2 == b.2
        }),
{
    hide(part1_legacy_cleanup_pass);
    hide(part1_legacy_pass);
    hide(part1_legacy_ensure_bitplane);
    reveal(part1_legacy_decode_pass);
    private_legacy_ensure_bitplane_work_indep(s, work);
    let r1 = part1_legacy_ensure_bitplane(s);
    if r1.0.is_ok() {
        if let Some(st) = r1.1.bitplane_state {
            if !(symbols is Raw) {
                let pass = part1_legacy_cleanup_pass(
                    r1.1.plane, st, symbols, r1.1.orientation,
                    r1.1.style.vertical_causal_context, r1.1.style.segmentation_symbols,
                );
                with_work_plane_bp(r1.1, work, pass.1, pass.2);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_decode_pass_sigprop_work_indep(
    s: Tier1DecoderState,
    work: u64,
    symbols: Part1LegacySymbols,
)
    ensures
        ({
            let a = part1_legacy_decode_pass(s, symbols, crate::tier1::Tier1PassKind::SignificancePropagation);
            let b = part1_legacy_decode_pass(private_legacy_with_work(s, work), symbols, crate::tier1::Tier1PassKind::SignificancePropagation);
            a.0 == b.0 && b.1 == private_legacy_with_work(a.1, work) && a.2 == b.2
        }),
{
    hide(part1_legacy_cleanup_pass);
    hide(part1_legacy_pass);
    hide(part1_legacy_ensure_bitplane);
    reveal(part1_legacy_decode_pass);
    private_legacy_ensure_bitplane_work_indep(s, work);
    let r1 = part1_legacy_ensure_bitplane(s);
    if r1.0.is_ok() {
        if let Some(st) = r1.1.bitplane_state {
            let pass = part1_legacy_pass(
                r1.1.plane, st, symbols, r1.1.orientation, r1.1.style.vertical_causal_context, 0u8,
            );
            with_work_plane_bp(r1.1, work, pass.1, pass.2);
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_decode_pass_magref_work_indep(
    s: Tier1DecoderState,
    work: u64,
    symbols: Part1LegacySymbols,
)
    ensures
        ({
            let a = part1_legacy_decode_pass(s, symbols, crate::tier1::Tier1PassKind::MagnitudeRefinement);
            let b = part1_legacy_decode_pass(private_legacy_with_work(s, work), symbols, crate::tier1::Tier1PassKind::MagnitudeRefinement);
            a.0 == b.0 && b.1 == private_legacy_with_work(a.1, work) && a.2 == b.2
        }),
{
    hide(part1_legacy_cleanup_pass);
    hide(part1_legacy_pass);
    hide(part1_legacy_ensure_bitplane);
    reveal(part1_legacy_decode_pass);
    private_legacy_ensure_bitplane_work_indep(s, work);
    let r1 = part1_legacy_ensure_bitplane(s);
    if r1.0.is_ok() {
        if let Some(st) = r1.1.bitplane_state {
            let pass = part1_legacy_pass(
                r1.1.plane, st, symbols, crate::tier1::SubbandOrientation::Ll, r1.1.style.vertical_causal_context, 1u8,
            );
            with_work_plane_bp(r1.1, work, pass.1, pass.2);
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_decode_pass_work_indep(
    s: Tier1DecoderState,
    work: u64,
    symbols: Part1LegacySymbols,
    kind: crate::tier1::Tier1PassKind,
)
    ensures
        ({
            let a = part1_legacy_decode_pass(s, symbols, kind);
            let b = part1_legacy_decode_pass(private_legacy_with_work(s, work), symbols, kind);
            a.0 == b.0 && b.1 == private_legacy_with_work(a.1, work) && a.2 == b.2
        }),
{
    match kind {
        crate::tier1::Tier1PassKind::Cleanup => private_legacy_decode_pass_cleanup_work_indep(s, work, symbols),
        crate::tier1::Tier1PassKind::SignificancePropagation => private_legacy_decode_pass_sigprop_work_indep(s, work, symbols),
        crate::tier1::Tier1PassKind::MagnitudeRefinement => private_legacy_decode_pass_magref_work_indep(s, work, symbols),
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_advance_work_indep(
    s: Tier1DecoderState,
    work: u64,
    kind: crate::tier1::Tier1PassKind,
)
    ensures
        ({
            let a = part1_legacy_advance(s, kind);
            let b = part1_legacy_advance(private_legacy_with_work(s, work), kind);
            a.0 == b.0 && b.1 == private_legacy_with_work(a.1, work)
        }),
{
}

#[verifier::spinoff_prover]
proof fn private_legacy_segment_step_work_indep(
    s: Part1LegacySegmentRun,
    work: u64,
)
    ensures
        ({
            let a = part1_legacy_segment_step(s);
            let s2 = Part1LegacySegmentRun {
                decoder: private_legacy_with_work(s.decoder, work),
                ..s
            };
            let b = part1_legacy_segment_step(s2);
            a.0 == b.0
                && b.1 == (Part1LegacySegmentRun {
                    decoder: private_legacy_with_work(a.1.decoder, work),
                    ..a.1
                })
        }),
{
    hide(part1_legacy_initialized);
    hide(tier1_statistics_merge);
    hide(part1_legacy_plan);
    hide(part1_legacy_advance);
    reveal(part1_legacy_segment_step);
    let plan = part1_legacy_plan(s.decoder.style, s.decoder.next_pass);
    private_legacy_decode_pass_work_indep(s.decoder, work, s.symbols, plan.kind);
    let dec1 = part1_legacy_decode_pass(s.decoder, s.symbols, plan.kind);
    if dec1.0.is_ok() {
        private_legacy_advance_work_indep(dec1.1, work, plan.kind);
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_segment_run_work_indep(
    s: Part1LegacySegmentRun,
    work: u64,
    remaining: nat,
)
    ensures
        ({
            let a = part1_legacy_segment_run(s, remaining);
            let s2 = Part1LegacySegmentRun {
                decoder: Tier1DecoderState { legacy_decode_work: work, ..s.decoder },
                ..s
            };
            let b = part1_legacy_segment_run(s2, remaining);
            a.0 == b.0
                && b.1 == (Part1LegacySegmentRun {
                    decoder: Tier1DecoderState { legacy_decode_work: work, ..a.1.decoder },
                    ..a.1
                })
        }),
    decreases remaining,
{
    if remaining > 0 {
        private_legacy_segment_step_work_indep(s, work);
        let step1 = part1_legacy_segment_step(s);
        if step1.0.is_ok() {
            private_legacy_segment_run_work_indep(step1.1, work, (remaining - 1) as nat);
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_segment_account_work_indep(
    s: Tier1DecoderState,
    work: u64,
    bytes: nat,
    count: u32,
    statistics: crate::tier1::Tier1PassStatistics,
)
    ensures
        ({
            let s2 = Tier1DecoderState { legacy_decode_work: work, ..s };
            let a = part1_legacy_segment_account(s, bytes, count, statistics);
            let b = part1_legacy_segment_account(s2, bytes, count, statistics);
            a.0 == b.0 && b.1 == (Tier1DecoderState { legacy_decode_work: work, ..a.1 })
        }),
{
    reveal(part1_legacy_segment_account);
}

#[verifier::spinoff_prover]
proof fn private_legacy_segment_mq_finish_work_indep(
    run1: Part1LegacySegmentEffect,
    work: u64,
    bytes: nat,
    count: u32,
)
    ensures
        ({
            let run2 = (
                run1.0,
                Part1LegacySegmentRun {
                    decoder: Tier1DecoderState { legacy_decode_work: work, ..run1.1.decoder },
                    ..run1.1
                },
            );
            let a = part1_legacy_segment_mq_finish(part1_legacy_segment_finish(run1), bytes, count);
            let b = part1_legacy_segment_mq_finish(part1_legacy_segment_finish(run2), bytes, count);
            a.0 == b.0 && b.1 == (Tier1DecoderState { legacy_decode_work: work, ..a.1 })
        }),
{
    hide(part1_mq_termination);
    if run1.0.is_ok() {
        if let Part1LegacySymbols::Mq(mq) = run1.1.symbols {
            private_legacy_segment_account_work_indep(
                Tier1DecoderState { mq_context_state: Some(mq.contexts), ..run1.1.decoder },
                work,
                bytes,
                count,
                run1.1.statistics,
            );
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_segment_raw_finish_work_indep(
    run1: Part1LegacySegmentEffect,
    work: u64,
    bytes: nat,
    count: u32,
)
    ensures
        ({
            let run2 = (
                run1.0,
                Part1LegacySegmentRun {
                    decoder: Tier1DecoderState { legacy_decode_work: work, ..run1.1.decoder },
                    ..run1.1
                },
            );
            let a = part1_legacy_segment_raw_finish(part1_legacy_segment_finish(run1), bytes, count);
            let b = part1_legacy_segment_raw_finish(part1_legacy_segment_finish(run2), bytes, count);
            a.0 == b.0 && b.1 == (Tier1DecoderState { legacy_decode_work: work, ..a.1 })
        }),
{
    hide(part1_raw_reader_termination);
    if run1.0.is_ok() {
        if let Part1LegacySymbols::Raw(_) = run1.1.symbols {
            private_legacy_segment_account_work_indep(
                run1.1.decoder,
                work,
                bytes,
                count,
                run1.1.statistics,
            );
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_segment_work_indep(
    s: Tier1DecoderState,
    work: u64,
    input: Seq<u8>,
    count: u32,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    ensures
        ({
            let a = part1_legacy_segment(s, input, count, pass_limit, byte_limit, input_limit, work_limit);
            let s2 = Tier1DecoderState { legacy_decode_work: work, ..s };
            let b = part1_legacy_segment(s2, input, count, pass_limit, byte_limit, input_limit, work_limit);
            a.0 == b.0 && b.1 == (Tier1DecoderState { legacy_decode_work: work, ..a.1 })
        }),
{
    reveal(part1_legacy_segment);
    reveal(part1_legacy_segment_admission);
    let s2 = Tier1DecoderState { legacy_decode_work: work, ..s };
    if part1_legacy_segment_admission(s, input, count, pass_limit, byte_limit).is_ok() {
        if part1_legacy_plan(s.style, s.next_pass).coding_mode is Mq {
            if let Ok(mq) = part1_mq_initial(input, input_limit, work_limit) {
                let r1 = part1_legacy_segment_setup(s, mq);
                let r2 = part1_legacy_segment_setup(s2, mq);
                assert(r2.0 == (Tier1DecoderState { legacy_decode_work: work, ..r1.0 }) && r2.1 == r1.1);
                let init_run = Part1LegacySegmentRun {
                    decoder: r1.0,
                    symbols: Part1LegacySymbols::Mq(r1.1),
                    statistics: tier1_statistics_zero(),
                };
                private_legacy_segment_run_work_indep(init_run, work, count as nat);
                let run1 = part1_legacy_segment_run(init_run, count as nat);
                private_legacy_segment_mq_finish_work_indep(run1, work, input.len(), count);
            }
        } else if let Ok(raw) = part1_raw_reader_initial(input, input_limit, work_limit) {
            let init_run = Part1LegacySegmentRun {
                decoder: s,
                symbols: Part1LegacySymbols::Raw(raw),
                statistics: tier1_statistics_zero(),
            };
            private_legacy_segment_run_work_indep(init_run, work, count as nat);
            let run1 = part1_legacy_segment_run(init_run, count as nat);
            private_legacy_segment_raw_finish_work_indep(run1, work, input.len(), count);
        }
    }
}

pub struct PrivateLegacyBlockSpec {
    pub width: u16,
    pub height: u16,
    pub significant_bitplanes: u16,
    pub orientation: crate::tier1::SubbandOrientation,
    pub style: crate::tier1::Tier1CodingStyle,
    pub allow_multiple_ht_sets: bool,
    pub ht_magnitude_bound: u8,
    pub contributions: Seq<(Part1CodeBlockContribution, Seq<u8>)>,
}

pub(crate) open spec fn private_legacy_concat_body(
    contribs: Seq<(Part1CodeBlockContribution, Seq<u8>)>,
) -> Seq<u8>
    decreases contribs.len(),
{
    if contribs.len() == 0 {
        Seq::empty()
    } else {
        private_legacy_concat_body(contribs.drop_last()) + contribs.last().1
    }
}

pub(crate) open spec fn private_legacy_total_passes(
    contribs: Seq<(Part1CodeBlockContribution, Seq<u8>)>,
) -> nat
    decreases contribs.len(),
{
    if contribs.len() == 0 {
        0nat
    } else {
        private_legacy_total_passes(contribs.drop_last()) + contribs.last().0.new_passes as nat
    }
}

pub(crate) open spec fn private_legacy_total_work(
    samples: nat,
    contribs: Seq<(Part1CodeBlockContribution, Seq<u8>)>,
) -> nat
    decreases contribs.len(),
{
    if contribs.len() == 0 {
        0nat
    } else {
        private_legacy_total_work(samples, contribs.drop_last())
            + samples * private_legacy_total_passes(contribs)
            + private_legacy_concat_body(contribs).len()
    }
}

pub(crate) open spec fn private_legacy_block_extends(
    b0: PrivateLegacyBlockSpec,
    b1: PrivateLegacyBlockSpec,
) -> bool {
    b0.width == b1.width
        && b0.height == b1.height
        && b0.significant_bitplanes == b1.significant_bitplanes
        && b0.orientation == b1.orientation
        && b0.style == b1.style
        && b0.allow_multiple_ht_sets == b1.allow_multiple_ht_sets
        && b0.ht_magnitude_bound == b1.ht_magnitude_bound
        && b0.contributions.len() <= b1.contributions.len()
        && b1.contributions.take(b0.contributions.len() as int) == b0.contributions
}

pub(crate) open spec fn private_legacy_empty_plane(width: u16, height: u16) -> Tier1RawPlane {
    Tier1RawPlane {
        width,
        height,
        coefficients: Seq::new((width as nat) * (height as nat), |_: int| tier1_empty_coefficient()),
    }
}

pub(crate) open spec fn private_legacy_compact_plane(
    width: u16,
    height: u16,
    words: Seq<u64>,
) -> Tier1RawPlane {
    Tier1RawPlane {
        width,
        height,
        coefficients: words.map_values(|word: u64| compact_coefficient(word)),
    }
}

pub(crate) open spec fn private_legacy_block_initial(b: PrivateLegacyBlockSpec) -> Tier1DecoderState {
    Tier1DecoderState {
        plane: private_legacy_empty_plane(b.width, b.height),
        private_plan: ht_block_coding_enabled(b.style.block_coding),
        orientation: b.orientation,
        style: b.style,
        maximum_passes: (b.significant_bitplanes as int * 3 - 2) as u32,
        next_pass: 0,
        bitplane: (b.significant_bitplanes - 1) as u16,
        zero_bitplanes: None,
        bitplane_state: None,
        mq_context_state: None,
        reset_contexts_before_mq: false,
        decoded_segments: 0,
        decoded_bytes: 0,
        legacy_segment: None,
        legacy_decode_work: 0,
        ht_cleanup_plane: None,
        ht_refinement_data: Seq::empty(),
        ht_refinement_passes: 0,
        ht_decoded_bitplanes: 0,
        ht_current_set_has_cleanup: false,
        ht_sets_seen: 0,
        allow_multiple_ht_sets: b.allow_multiple_ht_sets,
        ht_magnitude_bound: b.ht_magnitude_bound,
    }
}

pub(crate) open spec fn private_legacy_block_zero_state(
    b: PrivateLegacyBlockSpec,
    zero_bitplanes: u16,
) -> Tier1DecoderState {
    let eff = (b.significant_bitplanes - zero_bitplanes) as u16;
    Tier1DecoderState {
        bitplane: (eff - 1) as u16,
        maximum_passes: (3 * (eff as nat) - 2) as u32,
        zero_bitplanes: Some(zero_bitplanes),
        ..private_legacy_block_initial(b)
    }
}

pub(crate) open spec fn private_legacy_contrib_shape_ok(
    c: Part1CodeBlockContribution,
    body: Seq<u8>,
    z0: u16,
) -> bool {
    !c.high_throughput
        && c.new_passes > 0
        && c.segment_count == 1
        && c.segment_passes.len() >= 1
        && c.segment_lengths.len() >= 1
        && c.segment_passes[0] == c.new_passes
        && c.segment_lengths[0] == c.data_length
        && body.len() == c.data_length as nat
        && body.len() <= u32::MAX
        && c.zero_bitplanes == z0
}

pub(crate) open spec fn private_legacy_block_valid(
    b: PrivateLegacyBlockSpec,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
) -> bool {
    let samples = (b.width as nat) * (b.height as nat);
    let cs = b.contributions;
    b.width > 0
        && b.height > 0
        && samples <= 4096
        && b.significant_bitplanes > 0
        && b.significant_bitplanes <= 31
        && b.significant_bitplanes <= crate::tier1::MAX_TIER1_BITPLANES
        && b.ht_magnitude_bound > 0
        && b.ht_magnitude_bound <= crate::tier1::tier1_max_ht_magnitude_bits()
        && private_lazy_style_ok(b.style)
        && (cs.len() > 0 ==> if private_ht_style_ok(b.style) {
            let (c, c_body) = cs[0];
            cs.len() == 1
                && c.high_throughput
                && c.new_passes == 1
                && c.segment_count == 1
                && c.segment_passes.len() >= 1
                && c.segment_lengths.len() >= 1
                && c.segment_passes[0] == 1
                && c.segment_lengths[0] == c.data_length
                && c_body.len() == c.data_length as nat
                && c_body.len() > 0
                && c_body.len() <= u32::MAX
                && c_body.len() <= byte_limit as nat
                && c.zero_bitplanes < b.significant_bitplanes
                && 1 <= pass_limit
                && samples + c_body.len() + 1 <= work_limit as nat
        } else {
            let z0 = cs[0].0.zero_bitplanes;
            let body = private_legacy_concat_body(cs);
            let passes = private_legacy_total_passes(cs);
            let work = private_legacy_total_work(samples, cs);
            let max_passes = 3 * ((b.significant_bitplanes - z0) as nat) - 2;
            z0 < b.significant_bitplanes
                && cs[0].1.len() > 0
                && (forall|i: int| 0 <= i < cs.len() ==> private_legacy_contrib_shape_ok(#[trigger] cs[i].0, cs[i].1, z0))
                && passes > 0
                && passes <= max_passes
                && passes <= pass_limit as nat
                && body.len() > 0
                && body.len() <= u32::MAX
                && body.len() <= byte_limit as nat
                && body.len() <= input_limit as nat
                && work <= work_limit as nat
        })
}

pub(crate) open spec fn private_legacy_block_prefix_spec(
    b: PrivateLegacyBlockSpec,
    k: int,
) -> PrivateLegacyBlockSpec {
    PrivateLegacyBlockSpec { contributions: b.contributions.take(k), ..b }
}

pub(crate) open spec fn private_legacy_block_final_segment_ok(
    b: PrivateLegacyBlockSpec,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
) -> bool {
    if b.contributions.len() == 0 {
        true
    } else if private_ht_style_ok(b.style) {
        let (c, body) = b.contributions[0];
        let z0 = c.zero_bitplanes;
        let init_z = private_legacy_block_zero_state(b, z0);
        let max_u = part15_cleanup_u_bound(z0 as nat, 0, b.ht_magnitude_bound as nat) as u8;
        let seg = ht_parse_block_segments(body, None, byte_limit);
        seg.is_ok()
            && seg.get_Ok_0().refinement.is_none()
            && ht_cleanup_prepare(init_z.plane, seg.get_Ok_0().cleanup, init_z.maximum_passes, max_u, 0, work_limit).is_ok()
    } else {
        let z0 = b.contributions[0].0.zero_bitplanes;
        part1_legacy_segment(
            private_legacy_block_zero_state(b, z0),
            private_legacy_concat_body(b.contributions),
            private_legacy_total_passes(b.contributions) as u32,
            pass_limit,
            byte_limit,
            input_limit,
            work_limit,
        ).0.is_ok()
    }
}

pub(crate) open spec fn private_legacy_block_prefix_segment_ok(
    b: PrivateLegacyBlockSpec,
    k: int,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
) -> bool {
    private_legacy_block_final_segment_ok(
        private_legacy_block_prefix_spec(b, k),
        pass_limit,
        byte_limit,
        input_limit,
        work_limit,
    )
}

pub(crate) open spec fn private_legacy_block_segment_ok(
    b: PrivateLegacyBlockSpec,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
) -> bool {
    if b.contributions.len() == 0 || private_ht_style_ok(b.style) {
        private_legacy_block_final_segment_ok(b, pass_limit, byte_limit, input_limit, work_limit)
    } else {
        forall|k: int| 1 <= k <= b.contributions.len() ==>
            #[trigger] private_legacy_block_prefix_segment_ok(b, k, pass_limit, byte_limit, input_limit, work_limit)
    }
}

pub(crate) open spec fn private_legacy_block_logical_at(
    b: PrivateLegacyBlockSpec,
    count: nat,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
) -> Tier1DecoderState
    decreases count,
{
    if count == 0 {
        private_legacy_block_initial(b)
    } else {
        let prev = private_legacy_block_logical_at(b, (count - 1) as nat, pass_limit, byte_limit, input_limit, work_limit);
        let (c, body) = b.contributions[(count - 1) as int];
        part1_code_block_body_transaction(prev, c, body, pass_limit, byte_limit, input_limit, work_limit).1
    }
}

pub(crate) open spec fn private_legacy_block_logical(
    b: PrivateLegacyBlockSpec,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
) -> Tier1DecoderState {
    private_legacy_block_logical_at(b, b.contributions.len(), pass_limit, byte_limit, input_limit, work_limit)
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_concat_body_prefix(
    cs: Seq<(Part1CodeBlockContribution, Seq<u8>)>,
    n: nat,
)
    requires
        n <= cs.len(),
    ensures
        exists|tail: Seq<u8>| private_legacy_concat_body(cs) == private_legacy_concat_body(cs.take(n as int)) + tail,
        private_legacy_concat_body(cs.take(n as int)).len() <= private_legacy_concat_body(cs).len(),
        private_legacy_total_passes(cs.take(n as int)) <= private_legacy_total_passes(cs),
    decreases cs.len() - n,
{
    if n == cs.len() {
        assert(cs.take(n as int) =~= cs);
        assert(private_legacy_concat_body(cs) + Seq::<u8>::empty() =~= private_legacy_concat_body(cs));
    } else {
        let prev = cs.drop_last();
        assert(prev.take(n as int) =~= cs.take(n as int));
        private_legacy_concat_body_prefix(prev, n);
        let tail0 = choose|t: Seq<u8>| private_legacy_concat_body(prev) == private_legacy_concat_body(cs.take(n as int)) + t;
        let tail1 = tail0 + cs.last().1;
        assert(private_legacy_concat_body(cs) =~= private_legacy_concat_body(cs.take(n as int)) + tail1);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_total_work_mono(
    samples: nat,
    cs: Seq<(Part1CodeBlockContribution, Seq<u8>)>,
    n: nat,
)
    requires
        n <= cs.len(),
    ensures
        private_legacy_total_work(samples, cs.take(n as int)) <= private_legacy_total_work(samples, cs),
    decreases cs.len() - n,
{
    if n == cs.len() {
        assert(cs.take(n as int) =~= cs);
    } else {
        let prev = cs.drop_last();
        assert(prev.take(n as int) =~= cs.take(n as int));
        private_legacy_total_work_mono(samples, prev, n);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_block_prefix_valid(
    b: PrivateLegacyBlockSpec,
    n: nat,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        n <= b.contributions.len(),
        private_legacy_block_valid(b, pass_limit, byte_limit, input_limit, work_limit),
    ensures
        ({
            let bn = PrivateLegacyBlockSpec { contributions: b.contributions.take(n as int), ..b };
            private_legacy_block_valid(bn, pass_limit, byte_limit, input_limit, work_limit)
        }),
{
    let bn = PrivateLegacyBlockSpec { contributions: b.contributions.take(n as int), ..b };
    if n > 0 && private_ht_style_ok(b.style) {
        assert(bn.contributions =~= b.contributions);
        assert(bn == b);
    } else if n > 0 {
        let samples = (b.width as nat) * (b.height as nat);
        private_legacy_concat_body_prefix(b.contributions, n);
        private_legacy_total_work_mono(samples, b.contributions, n);
        assert(bn.contributions[0] == b.contributions[0]);
        assert(private_legacy_total_passes(bn.contributions) >= bn.contributions[0].0.new_passes as nat) by {
            reveal_with_fuel(private_legacy_total_passes, 2);
            reveal_with_fuel(private_legacy_concat_body, 2);
            private_legacy_concat_body_prefix(bn.contributions, 1);
            assert(bn.contributions.take(1).drop_last() =~= Seq::<(Part1CodeBlockContribution, Seq<u8>)>::empty());
            assert(private_legacy_total_passes(bn.contributions.take(1)) == bn.contributions[0].0.new_passes as nat);
            assert(private_legacy_concat_body(bn.contributions.take(1)) =~= bn.contributions[0].1);
        }
        assert(private_legacy_concat_body(bn.contributions).len() >= bn.contributions[0].1.len()) by {
            reveal_with_fuel(private_legacy_concat_body, 2);
            private_legacy_concat_body_prefix(bn.contributions, 1);
            assert(bn.contributions.take(1).drop_last() =~= Seq::<(Part1CodeBlockContribution, Seq<u8>)>::empty());
            assert(private_legacy_concat_body(bn.contributions.take(1)) =~= bn.contributions[0].1);
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_prefix_no_ff_ok(
    b: PrivateLegacyBlockSpec,
    safe_prefix_len: nat,
    k: nat,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        private_legacy_style_ok(b.style),
        1 <= k && k <= safe_prefix_len && safe_prefix_len <= b.contributions.len(),
        private_legacy_block_valid(b, pass_limit, byte_limit, input_limit, work_limit),
        private_legacy_no_invalid_ff_pair(private_legacy_concat_body(b.contributions.take(safe_prefix_len as int))),
        40 * ((b.width as nat) * (b.height as nat))
            * private_legacy_total_passes(b.contributions.take(k as int)) <= work_limit as nat,
        work_limit <= u64::MAX / 2,
    ensures
        private_legacy_block_prefix_segment_ok(b, k as int, pass_limit, byte_limit, input_limit, work_limit),
{
    let bp_cs = b.contributions.take(safe_prefix_len as int);
    let bk = private_legacy_block_prefix_spec(b, k as int);
    private_legacy_block_prefix_valid(b, k, pass_limit, byte_limit, input_limit, work_limit);
    assert(bp_cs.take(k as int) =~= bk.contributions);
    private_legacy_concat_body_prefix(bp_cs, k);
    let tail = choose|t: Seq<u8>| private_legacy_concat_body(bp_cs) == private_legacy_concat_body(bk.contributions) + t;
    private_legacy_no_invalid_ff_pair_prefix(private_legacy_concat_body(bk.contributions), tail);
    let z0 = bk.contributions[0].0.zero_bitplanes;
    private_legacy_segment_total_no_ff(
        bk,
        z0,
        private_legacy_concat_body(bk.contributions),
        private_legacy_total_passes(bk.contributions) as u32,
        pass_limit,
        byte_limit,
        input_limit,
        work_limit,
    );
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_block_extend_segment_ok(
    b: PrivateLegacyBlockSpec,
    end_b: PrivateLegacyBlockSpec,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        private_legacy_block_extends(b, end_b),
        private_legacy_block_valid(end_b, pass_limit, byte_limit, input_limit, work_limit),
        private_legacy_block_segment_ok(end_b, pass_limit, byte_limit, input_limit, work_limit),
    ensures
        private_legacy_block_segment_ok(b, pass_limit, byte_limit, input_limit, work_limit),
{
    if b.contributions.len() == 0 {
    } else if b.contributions.len() == end_b.contributions.len() {
        assert(b.contributions =~= end_b.contributions);
        assert(b == end_b);
    } else {
        assert(!private_ht_style_ok(end_b.style));
        assert forall|k: int| 1 <= k <= b.contributions.len() implies
            #[trigger] private_legacy_block_prefix_segment_ok(b, k, pass_limit, byte_limit, input_limit, work_limit) by {
            assert(private_legacy_block_prefix_segment_ok(end_b, k, pass_limit, byte_limit, input_limit, work_limit));
            assert(b.contributions.take(k) =~= end_b.contributions.take(k));
            assert(private_legacy_block_prefix_spec(b, k) == private_legacy_block_prefix_spec(end_b, k));
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_block_initial_matches_configured(b: PrivateLegacyBlockSpec)
    requires
        b.width > 0 && b.height > 0 && (b.width as nat) * (b.height as nat) <= 4096,
        b.significant_bitplanes > 0
            && b.significant_bitplanes <= 31
            && b.significant_bitplanes <= crate::tier1::MAX_TIER1_BITPLANES,
        b.ht_magnitude_bound > 0 && b.ht_magnitude_bound <= crate::tier1::tier1_max_ht_magnitude_bits(),
        private_lazy_style_ok(b.style),
    ensures
        part2_configured_checkpoint(
            b.width,
            b.height,
            b.significant_bitplanes,
            b.orientation,
            b.style,
            b.allow_multiple_ht_sets,
            b.ht_magnitude_bound,
            true,
        ) == Ok::<Tier1DecoderState, crate::DecodeError>(private_legacy_block_initial(b)),
{
    assert(tier1_empty_plane(b.width, b.height) == Ok::<Tier1RawPlane, crate::DecodeError>(private_legacy_empty_plane(b.width, b.height))) by {
        assert(tier1_empty_plane(b.width, b.height).get_Ok_0().coefficients
            =~= private_legacy_empty_plane(b.width, b.height).coefficients);
    };
    let init = part2_tier1_initial_decoder(b.width, b.height, b.significant_bitplanes, b.orientation, b.style);
    assert(init.is_ok());
    let cfg = part2_tier1_configured_decoder(
        b.width, b.height, b.significant_bitplanes, b.orientation, b.style,
        b.allow_multiple_ht_sets, b.ht_magnitude_bound,
    );
    assert(cfg.is_ok());
    assert(part2_with_ht_checkpoint(cfg, true).get_Ok_0() == private_legacy_block_initial(b));
}

#[verifier::spinoff_prover]
proof fn private_legacy_segment_run_fields(
    s: Part1LegacySegmentRun,
    remaining: nat,
)
    requires
        part1_legacy_segment_run(s, remaining).0.is_ok(),
        s.decoder.next_pass as nat + remaining <= u32::MAX,
    ensures
        ({
            let d = part1_legacy_segment_run(s, remaining).1.decoder;
            d.next_pass as nat == s.decoder.next_pass as nat + remaining
                && d.decoded_bytes == s.decoder.decoded_bytes
                && d.decoded_segments == s.decoder.decoded_segments
                && d.zero_bitplanes == s.decoder.zero_bitplanes
                && d.maximum_passes == s.decoder.maximum_passes
                && d.legacy_decode_work == s.decoder.legacy_decode_work
                && d.legacy_segment == s.decoder.legacy_segment
                && d.style == s.decoder.style
                && d.plane.coefficients.len() == s.decoder.plane.coefficients.len()
                && part1_legacy_restore(d, part1_legacy_snapshot(s.decoder)) == s.decoder
        }),
    decreases remaining,
{
    if remaining > 0 {
        reveal(part1_legacy_segment_step);
        reveal(part1_legacy_decode_pass);
        let plan = part1_legacy_plan(s.decoder.style, s.decoder.next_pass);
        let step = part1_legacy_segment_step(s);
        assert(step.0.is_ok());
        assert(step.1.decoder.plane.coefficients.len() == s.decoder.plane.coefficients.len()) by {
            let dec = part1_legacy_decode_pass(s.decoder, s.symbols, plan.kind);
            private_legacy_decode_pass_plane_len(s.decoder, s.symbols, plan.kind);
        }
        private_legacy_segment_run_fields(step.1, (remaining - 1) as nat);
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_decode_pass_plane_len(
    s: Tier1DecoderState,
    symbols: Part1LegacySymbols,
    kind: crate::tier1::Tier1PassKind,
)
    ensures
        part1_legacy_decode_pass(s, symbols, kind).1.plane.coefficients.len() == s.plane.coefficients.len(),
{
    reveal(part1_legacy_decode_pass);
    reveal(part1_legacy_segsym);
    let ready = part1_legacy_ensure_bitplane(s);
    if ready.0.is_ok() {
        if let Some(st) = ready.1.bitplane_state {
            if !(symbols is Raw && kind is Cleanup) {
                let k = if kind is Cleanup { 2u8 } else if kind is MagnitudeRefinement { 1u8 } else { 0u8 };
                let ori = if kind is MagnitudeRefinement { crate::tier1::SubbandOrientation::Ll } else { ready.1.orientation };
                let f = Part1LegacyFrame { plane: ready.1.plane, state: st, symbols, statistics: tier1_statistics_zero() };
                private_legacy_stripes_plane_len(f, 0, ready.1.plane.width, ready.1.plane.height, ori, ready.1.style.vertical_causal_context, k);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_cell_plane_len(
    f: Part1LegacyFrame,
    x: u16,
    y: u16,
    ori: crate::tier1::SubbandOrientation,
    causal: bool,
    kind: u8,
)
    ensures
        part1_legacy_cell(f, x, y, ori, causal, kind).1.plane.coefficients.len() == f.plane.coefficients.len(),
{
    if kind == 0 {
        reveal(part1_legacy_sig_cell);
        reveal(part1_legacy_sign_mark);
    } else if kind == 1 {
        reveal(part1_legacy_mag_cell);
    } else {
        reveal(part1_legacy_cleanup_cell);
        reveal(part1_legacy_sign_mark);
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_cleanup_rows_plane_len(
    f: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    row: nat,
    rows: nat,
    ori: crate::tier1::SubbandOrientation,
    causal: bool,
)
    ensures
        part1_legacy_cleanup_rows(f, x, stripe, row, rows, ori, causal).1.plane.coefficients.len() == f.plane.coefficients.len(),
    decreases if row < rows { (rows - row) as nat } else { 0nat },
{
    if row < rows && stripe as nat + row <= u16::MAX {
        reveal(part1_legacy_cleanup_cell);
        reveal(part1_legacy_sign_mark);
        let step = part1_legacy_cleanup_cell(f, x, (stripe as nat + row) as u16, ori, causal);
        if step.0.is_ok() {
            private_legacy_cleanup_rows_plane_len(step.1, x, stripe, row + 1, rows, ori, causal);
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_rows_plane_len(
    f: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    row: nat,
    rows: nat,
    ori: crate::tier1::SubbandOrientation,
    causal: bool,
    kind: u8,
)
    ensures
        part1_legacy_rows(f, x, stripe, row, rows, ori, causal, kind).1.plane.coefficients.len() == f.plane.coefficients.len(),
    decreases if row < rows { (rows - row) as nat } else { 0nat },
{
    if row < rows && stripe as nat + row <= u16::MAX {
        private_legacy_cell_plane_len(f, x, (stripe as nat + row) as u16, ori, causal, kind);
        let step = part1_legacy_cell(f, x, (stripe as nat + row) as u16, ori, causal, kind);
        if step.0.is_ok() {
            private_legacy_rows_plane_len(step.1, x, stripe, row + 1, rows, ori, causal, kind);
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_cleanup_column_plane_len(
    f: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    rows: u16,
    ori: crate::tier1::SubbandOrientation,
    causal: bool,
)
    ensures
        part1_legacy_cleanup_column(f, x, stripe, rows, ori, causal).1.plane.coefficients.len() == f.plane.coefficients.len(),
{
    reveal(part1_legacy_cleanup_column);
    reveal(part1_legacy_cleanup_run);
    reveal(part1_legacy_cleanup_interrupt);
    reveal(part1_legacy_sign_mark);
    private_legacy_rows_plane_len(f, x, stripe, 0, rows as nat, ori, causal, 2);
    if part1_legacy_cleanup_run(f.plane, f.state, x, stripe, rows, causal) == Ok::<bool, crate::DecodeError>(true) {
        let c1 = part1_legacy_stat_then(part1_legacy_stat(f, 0, 4), 4, 1);
        if c1.0.is_ok() {
            let inter = part1_legacy_symbol(c1.1.symbols, 17);
            let c2 = part1_legacy_stat(Part1LegacyFrame { symbols: inter.1, ..c1.1 }, 1, 1);
            if inter.0 == Ok::<bool, crate::DecodeError>(true) && c2.0.is_ok() {
                let s0 = c2.1;
                let hbit = part1_legacy_symbol(s0.symbols, 18);
                let s1 = Part1LegacyFrame { symbols: hbit.1, ..s0 };
                let lbit = part1_legacy_symbol(s1.symbols, 18);
                let s2 = part1_legacy_stat(Part1LegacyFrame { symbols: lbit.1, ..s1 }, 1, 2);
                if hbit.0.is_ok() && lbit.0.is_ok() && s2.0.is_ok() {
                    let run: nat = if hbit.0.get_Ok_0() { if lbit.0.get_Ok_0() { 3nat } else { 2nat } }
                        else if lbit.0.get_Ok_0() { 1nat } else { 0nat };
                    if stripe as nat + run <= u16::MAX {
                        let y = (stripe as nat + run) as u16;
                        if let Ok(summary) = ht_neighbors(s2.1.plane, x, y, causal) {
                            let marked = part1_legacy_sign_mark_stat(s2.1, x, y, summary);
                            assert(marked.1.plane.coefficients.len() == f.plane.coefficients.len());
                            if marked.0.is_ok() {
                                private_legacy_cleanup_rows_plane_len(marked.1, x, stripe, run + 1, 4, ori, causal);
                            }
                        }
                    }
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_columns_plane_len(
    f: Part1LegacyFrame,
    x: nat,
    stripe: u16,
    rows: nat,
    width: u16,
    ori: crate::tier1::SubbandOrientation,
    causal: bool,
    kind: u8,
)
    ensures
        part1_legacy_columns(f, x, stripe, rows, width, ori, causal, kind).1.plane.coefficients.len() == f.plane.coefficients.len(),
    decreases if x < width { (width - x) as nat } else { 0nat },
{
    if x < width {
        let step = if kind == 2 {
            private_legacy_cleanup_column_plane_len(f, x as u16, stripe, rows as u16, ori, causal);
            part1_legacy_cleanup_column(f, x as u16, stripe, rows as u16, ori, causal)
        } else {
            private_legacy_rows_plane_len(f, x as u16, stripe, 0, rows, ori, causal, kind);
            part1_legacy_rows(f, x as u16, stripe, 0, rows, ori, causal, kind)
        };
        if step.0.is_ok() {
            private_legacy_columns_plane_len(step.1, x + 1, stripe, rows, width, ori, causal, kind);
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_stripes_plane_len(
    f: Part1LegacyFrame,
    stripe: nat,
    width: u16,
    height: u16,
    ori: crate::tier1::SubbandOrientation,
    causal: bool,
    kind: u8,
)
    ensures
        part1_legacy_stripes(f, stripe, width, height, ori, causal, kind).1.plane.coefficients.len() == f.plane.coefficients.len(),
    decreases if stripe < height { (height - stripe) as nat } else { 0nat },
{
    if stripe < height {
        let rows = if height - stripe < 4 { (height - stripe) as nat } else { 4nat };
        private_legacy_columns_plane_len(f, 0, stripe as u16, rows, width, ori, causal, kind);
        let step = part1_legacy_columns(f, 0, stripe as u16, rows, width, ori, causal, kind);
        if step.0.is_ok() {
            private_legacy_stripes_plane_len(step.1, stripe + rows, width, height, ori, causal, kind);
        }
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_segment_fields(
    s: Tier1DecoderState,
    input: Seq<u8>,
    count: u32,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        count > 0,
        s.next_pass == 0,
        s.decoded_bytes == 0,
        part1_legacy_segment(s, input, count, pass_limit, byte_limit, input_limit, work_limit).0.is_ok(),
    ensures
        ({
            let d = part1_legacy_segment(s, input, count, pass_limit, byte_limit, input_limit, work_limit).1;
            d.next_pass == count
                && d.decoded_bytes == input.len() as u64
                && d.zero_bitplanes == s.zero_bitplanes
                && d.maximum_passes == s.maximum_passes
                && d.legacy_decode_work == s.legacy_decode_work
                && d.legacy_segment == s.legacy_segment
                && d.style == s.style
                && d.plane.coefficients.len() == s.plane.coefficients.len()
                && part1_legacy_restore(d, part1_legacy_snapshot(s)) == s
        }),
{
    reveal(part1_legacy_segment);
    reveal(part1_legacy_segment_admission);
    reveal(part1_legacy_segment_account);
    if part1_legacy_plan(s.style, s.next_pass).coding_mode is Mq {
        let mq = part1_mq_initial(input, input_limit, work_limit).get_Ok_0();
        let ready = part1_legacy_segment_setup(s, mq);
        private_legacy_segment_run_fields(
            Part1LegacySegmentRun {
                decoder: ready.0,
                symbols: Part1LegacySymbols::Mq(ready.1),
                statistics: tier1_statistics_zero(),
            },
            count as nat,
        );
    } else {
        let raw = part1_raw_reader_initial(input, input_limit, work_limit).get_Ok_0();
        private_legacy_segment_run_fields(
            Part1LegacySegmentRun {
                decoder: s,
                symbols: Part1LegacySymbols::Raw(raw),
                statistics: tier1_statistics_zero(),
            },
            count as nat,
        );
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_block_characterize_single(
    b: PrivateLegacyBlockSpec,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        private_legacy_style_ok(b.style),
        b.contributions.len() == 1,
        private_legacy_block_valid(b, pass_limit, byte_limit, input_limit, work_limit),
        private_legacy_block_segment_ok(b, pass_limit, byte_limit, input_limit, work_limit),
    ensures
        ({
            let cs = b.contributions;
            let z0 = cs[0].0.zero_bitplanes;
            let init_z = private_legacy_block_zero_state(b, z0);
            let body = private_legacy_concat_body(cs);
            let passes = private_legacy_total_passes(cs) as u32;
            let samples = (b.width as nat) * (b.height as nat);
            let work = private_legacy_total_work(samples, cs) as u64;
            let prev = private_legacy_block_logical_at(b, 0, pass_limit, byte_limit, input_limit, work_limit);
            let (c, c_body) = cs.last();
            let tx = part1_legacy_code_block_transaction(prev, c, c_body, pass_limit, byte_limit, input_limit, work_limit);
            let seg = part1_legacy_segment(init_z, body, passes, pass_limit, byte_limit, input_limit, work_limit);
            let snap = Tier1LegacyFrame { input: body, passes, ..part1_legacy_snapshot(init_z) };
            tx.0 == Ok::<crate::packet::CodeBlockBodyDecode, crate::DecodeError>(
                crate::packet::CodeBlockBodyDecode {
                    segments: 1,
                    passes: c.new_passes as u32,
                    bytes: c.data_length,
                },
            )
                && tx.1.plane == seg.1.plane
                && tx.1.plane.coefficients.len() == samples
                && tx.1.next_pass == passes
                && tx.1.decoded_bytes == body.len() as u64
                && tx.1.zero_bitplanes == Some(z0)
                && tx.1.maximum_passes == init_z.maximum_passes
                && tx.1.legacy_decode_work == work
                && tx.1.style == b.style
                && part1_legacy_restore(Tier1DecoderState { legacy_decode_work: 0, legacy_segment: None, ..tx.1 }, part1_legacy_snapshot(init_z)) == init_z
                && (passes < init_z.maximum_passes ==> tx.1.legacy_segment == Some(snap))
        }),
{
    let cs = b.contributions;
    let z0 = cs[0].0.zero_bitplanes;
    let init_z = private_legacy_block_zero_state(b, z0);
    let body = private_legacy_concat_body(cs);
    let passes = private_legacy_total_passes(cs) as u32;
    let samples = (b.width as nat) * (b.height as nat);
    let work = private_legacy_total_work(samples, cs) as u64;
    let (c, c_body) = cs.last();
    let prev = private_legacy_block_logical_at(b, 0, pass_limit, byte_limit, input_limit, work_limit);

    reveal_with_fuel(private_legacy_concat_body, 2);
    reveal_with_fuel(private_legacy_total_passes, 2);
    reveal_with_fuel(private_legacy_total_work, 2);
    reveal(part1_legacy_code_block_staged);
    reveal(part1_legacy_code_block_body);
    reveal(part1_legacy_code_block_segment);
    reveal_with_fuel(part1_legacy_code_block_run, 2);
    reveal(part1_legacy_contribution);
    reveal(part1_legacy_contribution_admission);
    reveal(part1_legacy_contribution_work);
    reveal(part1_legacy_replay);
    reveal(part1_legacy_replay_commit);

    assert(c_body.subrange(0, c_body.len() as int) =~= c_body);
    assert(cs.drop_last() =~= Seq::<(Part1CodeBlockContribution, Seq<u8>)>::empty());
    assert(body =~= c_body);
    assert(passes == c.new_passes as u32);
    assert(work == (samples * (passes as nat) + body.len()) as u64);
    assert(prev == private_legacy_block_initial(b));
    assert(part1_code_block_body_prepare(prev, c, c_body) == (Ok::<(), crate::DecodeError>(()), init_z)) by {
        assert((((b.significant_bitplanes - 1) - z0) as nat) * 3 + 1
            == 3 * ((b.significant_bitplanes - z0) as nat) - 2);
    }
    assert(part1_legacy_contribution_work(samples, passes, body.len() as u64, 0, work_limit) == Ok::<u64, crate::DecodeError>(work));
    assert(private_legacy_block_prefix_segment_ok(b, 1, pass_limit, byte_limit, input_limit, work_limit));
    assert(cs.take(1) =~= cs);
    assert(private_legacy_block_prefix_spec(b, 1) == b);
    let s1 = Tier1DecoderState { legacy_decode_work: work, ..init_z };
    private_legacy_segment_work_indep(init_z, work, body, passes, pass_limit, byte_limit, input_limit, work_limit);
    let seg0 = part1_legacy_segment(init_z, body, passes, pass_limit, byte_limit, input_limit, work_limit);
    let seg1 = part1_legacy_segment(s1, body, passes, pass_limit, byte_limit, input_limit, work_limit);
    assert(seg1.0 == seg0.0 && seg1.1.plane == seg0.1.plane);
    assert(seg1.0.is_ok());
    private_legacy_segment_fields(s1, body, passes, pass_limit, byte_limit, input_limit, work_limit);

    if passes == init_z.maximum_passes || part1_legacy_plan(init_z.style, (passes - 1) as u32).terminates_segment {
        assert(passes == init_z.maximum_passes);
        assert(part1_legacy_contribution(init_z, c_body, c.new_passes, pass_limit, byte_limit, input_limit, work_limit)
            == (Ok::<(), crate::DecodeError>(()), seg1.1));
    } else {
        let snap = part1_legacy_snapshot(s1);
        let seg_frame = part1_legacy_append(snap, c_body, passes);
        assert(seg_frame.input =~= body);
        assert(seg_frame == Tier1LegacyFrame { input: body, passes, ..part1_legacy_snapshot(init_z) });
        assert(part1_legacy_restore(s1, seg_frame) == s1);
        let rep = part1_legacy_replay(s1, c_body, passes, pass_limit, byte_limit, input_limit, work_limit);
        assert(rep.0 == Ok::<(), crate::DecodeError>(()));
        assert(rep.1 == Tier1DecoderState { legacy_segment: Some(seg_frame), ..seg1.1 });
    }
}

#[verifier::spinoff_prover]
proof fn private_legacy_block_characterize_step(
    b: PrivateLegacyBlockSpec,
    prev: Tier1DecoderState,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        private_legacy_style_ok(b.style),
        b.contributions.len() >= 2,
        private_legacy_block_valid(b, pass_limit, byte_limit, input_limit, work_limit),
        private_legacy_block_segment_ok(b, pass_limit, byte_limit, input_limit, work_limit),
        ({
            let cs = b.contributions;
            let prev_cs = cs.drop_last();
            let z0 = cs[0].0.zero_bitplanes;
            let init_z = private_legacy_block_zero_state(b, z0);
            let samples = (b.width as nat) * (b.height as nat);
            let prev_passes = private_legacy_total_passes(prev_cs) as u32;
            let prev_body = private_legacy_concat_body(prev_cs);
            let prev_work = private_legacy_total_work(samples, prev_cs) as u64;
            let prev_snap = Tier1LegacyFrame { input: prev_body, passes: prev_passes, ..part1_legacy_snapshot(init_z) };
            prev == private_legacy_block_logical_at(b, (cs.len() - 1) as nat, pass_limit, byte_limit, input_limit, work_limit)
                && prev.next_pass == prev_passes
                && prev.decoded_bytes == prev_body.len() as u64
                && prev.zero_bitplanes == Some(z0)
                && prev.maximum_passes == init_z.maximum_passes
                && prev.legacy_decode_work == prev_work
                && prev.style == b.style
                && prev.plane.coefficients.len() == samples
                && prev.legacy_segment == Some(prev_snap)
                && part1_legacy_restore(Tier1DecoderState { legacy_decode_work: 0, legacy_segment: None, ..prev }, part1_legacy_snapshot(init_z)) == init_z
        }),
    ensures
        ({
            let cs = b.contributions;
            let z0 = cs[0].0.zero_bitplanes;
            let init_z = private_legacy_block_zero_state(b, z0);
            let body = private_legacy_concat_body(cs);
            let passes = private_legacy_total_passes(cs) as u32;
            let samples = (b.width as nat) * (b.height as nat);
            let work = private_legacy_total_work(samples, cs) as u64;
            let (c, c_body) = cs.last();
            let tx = part1_legacy_code_block_transaction(prev, c, c_body, pass_limit, byte_limit, input_limit, work_limit);
            let seg = part1_legacy_segment(init_z, body, passes, pass_limit, byte_limit, input_limit, work_limit);
            let snap = Tier1LegacyFrame { input: body, passes, ..part1_legacy_snapshot(init_z) };
            tx.0 == Ok::<crate::packet::CodeBlockBodyDecode, crate::DecodeError>(
                crate::packet::CodeBlockBodyDecode {
                    segments: 1,
                    passes: c.new_passes as u32,
                    bytes: c.data_length,
                },
            )
                && tx.1.plane == seg.1.plane
                && tx.1.plane.coefficients.len() == samples
                && tx.1.next_pass == passes
                && tx.1.decoded_bytes == body.len() as u64
                && tx.1.zero_bitplanes == Some(z0)
                && tx.1.maximum_passes == init_z.maximum_passes
                && tx.1.legacy_decode_work == work
                && tx.1.style == b.style
                && part1_legacy_restore(Tier1DecoderState { legacy_decode_work: 0, legacy_segment: None, ..tx.1 }, part1_legacy_snapshot(init_z)) == init_z
                && (passes < init_z.maximum_passes ==> tx.1.legacy_segment == Some(snap))
        }),
{
    let cs = b.contributions;
    let prev_cs = cs.drop_last();
    let z0 = cs[0].0.zero_bitplanes;
    let init_z = private_legacy_block_zero_state(b, z0);
    let body = private_legacy_concat_body(cs);
    let passes = private_legacy_total_passes(cs) as u32;
    let samples = (b.width as nat) * (b.height as nat);
    let work = private_legacy_total_work(samples, cs) as u64;
    let (c, c_body) = cs.last();
    let prev_passes = private_legacy_total_passes(prev_cs) as u32;
    let prev_body = private_legacy_concat_body(prev_cs);
    let prev_work = private_legacy_total_work(samples, prev_cs) as u64;
    let prev_snap = Tier1LegacyFrame { input: prev_body, passes: prev_passes, ..part1_legacy_snapshot(init_z) };

    reveal(part1_legacy_code_block_staged);
    reveal(part1_legacy_code_block_body);
    reveal(part1_legacy_code_block_segment);
    reveal_with_fuel(part1_legacy_code_block_run, 2);
    reveal(part1_legacy_contribution);
    reveal(part1_legacy_contribution_admission);
    reveal(part1_legacy_contribution_work);
    reveal(part1_legacy_replay);
    reveal(part1_legacy_replay_commit);

    assert(c_body.subrange(0, c_body.len() as int) =~= c_body);
    assert(part1_code_block_body_prepare(prev, c, c_body) == (Ok::<(), crate::DecodeError>(()), prev));
    assert(prev_body.len() + c_body.len() == body.len());
    assert(prev_passes + c.new_passes as u32 == passes);
    assert(part1_legacy_contribution_work(samples, passes, body.len() as u64, prev_work, work_limit) == Ok::<u64, crate::DecodeError>(work));
    let s_adm = Tier1DecoderState { legacy_decode_work: work, ..prev };
    let seg_frame = part1_legacy_append(prev_snap, c_body, passes);
    assert(seg_frame.input =~= body);
    assert(seg_frame == Tier1LegacyFrame { input: body, passes, ..part1_legacy_snapshot(init_z) });
    assert(private_legacy_block_prefix_segment_ok(b, cs.len() as int, pass_limit, byte_limit, input_limit, work_limit));
    assert(cs.take(cs.len() as int) =~= cs);
    assert(private_legacy_block_prefix_spec(b, cs.len() as int) == b);
    let s1 = Tier1DecoderState { legacy_decode_work: work, ..init_z };
    assert(part1_legacy_restore(Tier1DecoderState { legacy_segment: None, ..s_adm }, seg_frame) == s1);
    private_legacy_segment_work_indep(init_z, work, body, passes, pass_limit, byte_limit, input_limit, work_limit);
    let seg0 = part1_legacy_segment(init_z, body, passes, pass_limit, byte_limit, input_limit, work_limit);
    let seg1 = part1_legacy_segment(s1, body, passes, pass_limit, byte_limit, input_limit, work_limit);
    assert(seg1.0 == seg0.0 && seg1.1.plane == seg0.1.plane);
    assert(seg1.0.is_ok());
    private_legacy_segment_fields(s1, body, passes, pass_limit, byte_limit, input_limit, work_limit);
    let rep = part1_legacy_replay(s_adm, c_body, passes, pass_limit, byte_limit, input_limit, work_limit);
    assert(rep.0 == Ok::<(), crate::DecodeError>(()));
    assert(rep.1.plane == seg1.1.plane);
    assert(rep.1.next_pass == passes);
    assert(rep.1.decoded_bytes == body.len() as u64);
    assert(rep.1.zero_bitplanes == Some(z0));
    assert(rep.1.maximum_passes == init_z.maximum_passes);
    assert(rep.1.legacy_decode_work == work);
    assert(rep.1.style == b.style);
    if passes < init_z.maximum_passes {
        assert(!part1_legacy_plan(b.style, (passes - 1) as u32).terminates_segment);
        assert(rep.1.legacy_segment == Some(seg_frame));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_block_characterize(
    b: PrivateLegacyBlockSpec,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        private_legacy_style_ok(b.style),
        b.contributions.len() >= 1,
        private_legacy_block_valid(b, pass_limit, byte_limit, input_limit, work_limit),
        private_legacy_block_segment_ok(b, pass_limit, byte_limit, input_limit, work_limit),
    ensures
        ({
            let cs = b.contributions;
            let z0 = cs[0].0.zero_bitplanes;
            let init_z = private_legacy_block_zero_state(b, z0);
            let body = private_legacy_concat_body(cs);
            let passes = private_legacy_total_passes(cs) as u32;
            let samples = (b.width as nat) * (b.height as nat);
            let work = private_legacy_total_work(samples, cs) as u64;
            let prev = private_legacy_block_logical_at(b, (cs.len() - 1) as nat, pass_limit, byte_limit, input_limit, work_limit);
            let (c, c_body) = cs.last();
            let tx = part1_legacy_code_block_transaction(prev, c, c_body, pass_limit, byte_limit, input_limit, work_limit);
            let seg = part1_legacy_segment(init_z, body, passes, pass_limit, byte_limit, input_limit, work_limit);
            let snap = Tier1LegacyFrame { input: body, passes, ..part1_legacy_snapshot(init_z) };
            tx.0 == Ok::<crate::packet::CodeBlockBodyDecode, crate::DecodeError>(
                crate::packet::CodeBlockBodyDecode {
                    segments: 1,
                    passes: c.new_passes as u32,
                    bytes: c.data_length,
                },
            )
                && tx.1.plane == seg.1.plane
                && tx.1.plane.coefficients.len() == samples
                && tx.1.next_pass == passes
                && tx.1.decoded_bytes == body.len() as u64
                && tx.1.zero_bitplanes == Some(z0)
                && tx.1.maximum_passes == init_z.maximum_passes
                && tx.1.legacy_decode_work == work
                && tx.1.style == b.style
                && part1_legacy_restore(Tier1DecoderState { legacy_decode_work: 0, legacy_segment: None, ..tx.1 }, part1_legacy_snapshot(init_z)) == init_z
                && (passes < init_z.maximum_passes ==> tx.1.legacy_segment == Some(snap))
                && private_legacy_block_logical(b, pass_limit, byte_limit, input_limit, work_limit) == tx.1
        }),
    decreases b.contributions.len(),
{
    let cs = b.contributions;
    if cs.len() == 1 {
        private_legacy_block_characterize_single(b, pass_limit, byte_limit, input_limit, work_limit);
        reveal(part1_legacy_code_block_staged);
        let (c, c_body) = cs.last();
        assert(!c.high_throughput);
        assert(part1_code_block_body_transaction(
            private_legacy_block_initial(b), c, c_body, pass_limit, byte_limit, input_limit, work_limit,
        ) == part1_legacy_code_block_transaction(
            private_legacy_block_initial(b), c, c_body, pass_limit, byte_limit, input_limit, work_limit,
        ));
    } else {
        let prev_b = PrivateLegacyBlockSpec { contributions: cs.drop_last(), ..b };
        assert(cs.take((cs.len() - 1) as int) =~= cs.drop_last());
        assert(private_legacy_block_extends(prev_b, b));
        private_legacy_block_prefix_valid(b, (cs.len() - 1) as nat, pass_limit, byte_limit, input_limit, work_limit);
        private_legacy_block_extend_segment_ok(prev_b, b, pass_limit, byte_limit, input_limit, work_limit);
        private_legacy_block_characterize(prev_b, pass_limit, byte_limit, input_limit, work_limit);
        private_legacy_block_logical_at_prefix(b, prev_b, (cs.len() - 1) as nat, pass_limit, byte_limit, input_limit, work_limit);
        let prev = private_legacy_block_logical_at(b, (cs.len() - 1) as nat, pass_limit, byte_limit, input_limit, work_limit);
        private_legacy_block_characterize_step(b, prev, pass_limit, byte_limit, input_limit, work_limit);
        reveal(part1_legacy_code_block_staged);
        let (c, c_body) = cs.last();
        assert(!c.high_throughput);
        assert(part1_code_block_body_transaction(
            prev, c, c_body, pass_limit, byte_limit, input_limit, work_limit,
        ) == part1_legacy_code_block_transaction(
            prev, c, c_body, pass_limit, byte_limit, input_limit, work_limit,
        ));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_block_logical_at_prefix(
    b: PrivateLegacyBlockSpec,
    b0: PrivateLegacyBlockSpec,
    k: nat,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        private_legacy_block_extends(b0, b),
        k <= b0.contributions.len(),
    ensures
        private_legacy_block_logical_at(b, k, pass_limit, byte_limit, input_limit, work_limit)
            == private_legacy_block_logical_at(b0, k, pass_limit, byte_limit, input_limit, work_limit),
    decreases k,
{
    if k == 0 {
    } else {
        private_legacy_block_logical_at_prefix(b, b0, (k - 1) as nat, pass_limit, byte_limit, input_limit, work_limit);
        assert(b.contributions[(k - 1) as int] == b0.contributions[(k - 1) as int]);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_ht_block_characterize(
    b: PrivateLegacyBlockSpec,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        private_ht_style_ok(b.style),
        b.contributions.len() == 1,
        private_legacy_block_valid(b, pass_limit, byte_limit, input_limit, work_limit),
        private_legacy_block_segment_ok(b, pass_limit, byte_limit, input_limit, work_limit),
    ensures
        ({
            let (c, c_body) = b.contributions[0];
            let z0 = c.zero_bitplanes;
            let init = private_legacy_block_initial(b);
            let init_z = private_legacy_block_zero_state(b, z0);
            let max_u = part15_cleanup_u_bound(z0 as nat, 0, b.ht_magnitude_bound as nat) as u8;
            let seg = ht_parse_block_segments(c_body, None, byte_limit).get_Ok_0();
            let prep = ht_cleanup_prepare(init_z.plane, seg.cleanup, init_z.maximum_passes, max_u, 0, work_limit).get_Ok_0();
            let tx = part1_code_block_body_transaction(init, c, c_body, pass_limit, byte_limit, input_limit, work_limit);
            tx.0 == Ok::<crate::packet::CodeBlockBodyDecode, crate::DecodeError>(
                crate::packet::CodeBlockBodyDecode {
                    segments: 1,
                    passes: 1,
                    bytes: c.data_length,
                },
            )
                && tx.1.plane == prep.0
                && private_legacy_block_logical(b, pass_limit, byte_limit, input_limit, work_limit) == tx.1
        }),
{
    let (c, c_body) = b.contributions[0];
    let z0 = c.zero_bitplanes;
    let init = private_legacy_block_initial(b);
    let init_z = private_legacy_block_zero_state(b, z0);
    assert(c_body.subrange(0, c_body.len() as int) =~= c_body);
    assert(part1_code_block_body_prepare(init, c, c_body) == (Ok::<(), crate::DecodeError>(()), init_z)) by {
        assert((((b.significant_bitplanes - 1) - z0) as nat) * 3 + 1
            == 3 * ((b.significant_bitplanes - z0) as nat) - 2);
    }
    reveal_with_fuel(ht_packet_body_run, 3);
    assert(part1_code_block_segment(c, 0) == Ok::<crate::packet::CodeBlockSegmentContribution, crate::DecodeError>(
        crate::packet::CodeBlockSegmentContribution { passes: 1, data_length: c.data_length },
    ));
    let seg = ht_parse_block_segments(c_body, None, byte_limit).get_Ok_0();
    assert(seg.bytes == c_body.len() as u64);
    assert(ht_significant_bitplanes(init_z.maximum_passes) == Ok::<u16, crate::DecodeError>((b.significant_bitplanes - z0) as u16)) by {
        assert((init_z.maximum_passes as nat + 2) / 3 == (b.significant_bitplanes - z0) as nat);
    }
    let dec = ht_decode_segments(init_z, c_body, 1, None, 0, pass_limit, byte_limit, work_limit);
    assert(dec.0.is_ok());
    let max_u = part15_cleanup_u_bound(z0 as nat, 0, b.ht_magnitude_bound as nat) as u8;
    let prep = ht_cleanup_prepare(init_z.plane, seg.cleanup, init_z.maximum_passes, max_u, 0, work_limit).get_Ok_0();
    assert(dec.1.plane == prep.0);
    assert(private_legacy_block_logical_at(b, 0, pass_limit, byte_limit, input_limit, work_limit) == init);
    assert(private_legacy_block_logical_at(b, 1, pass_limit, byte_limit, input_limit, work_limit)
        == part1_code_block_body_transaction(init, c, c_body, pass_limit, byte_limit, input_limit, work_limit).1);
}

}
