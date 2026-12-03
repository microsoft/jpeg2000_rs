#[cfg(verus_keep_ghost)]
use super::DecodeError;
use super::body::preflight_packet_body_ranges;
use super::precinct::{
    decode_precinct_contribution_headers, decode_precinct_packet_payload_prefix,
    prepare_precinct_contexts,
};
use super::tag_tree::tag_tree_new;
use super::tile::{
    account_progression_packet, advance_progression_tile_part, all_progression_packets_seen,
    finish_progression_tile_packets, omit_progression_packet, prepare_progression_payloads,
    progression_packet_slot, progression_tile_progress_new, set_progression_context_layer,
    validate_progression_layout,
};
use super::{
    CodeBlockContribution, CodeBlockPacketContext, CodeBlockPacketState, PacketBodyDecode,
    PacketBodyPreflight, PacketGrid, PacketSubbandState, PrecinctHeaderParameters,
    PrecinctHeaderProgress, PrecinctPayloadParameters, ProgressionTileParameters,
    ProgressionTileProgress, ResourceLimits, SubbandOrientation, Tier1CodingStyle, TilePartPayload,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
pub(crate) struct PrivateLegacyContribution<'data> {
    pub(crate) zero_bitplanes: u16,
    pub(crate) new_passes: u8,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    pub(crate) data_length: u32,
    pub(crate) body: &'data [u8],
    #[cfg(verus_keep_ghost)]
    pub(crate) ghost_contribution: Ghost<crate::specs::Part1CodeBlockContribution>,
}

pub(crate) struct PrivateLegacyBlock<'data> {
    pub(crate) width: u16,
    pub(crate) height: u16,
    pub(crate) significant_bitplanes: u16,
    pub(crate) orientation: SubbandOrientation,
    pub(crate) style: Tier1CodingStyle,
    pub(crate) allow_multiple_ht_sets: bool,
    pub(crate) ht_magnitude_bound: u8,
    pub(crate) first: Option<PrivateLegacyContribution<'data>>,
    pub(crate) extra: Vec<PrivateLegacyContribution<'data>>,
    pub(crate) total_passes: u32,
    pub(crate) total_bytes: u64,
    pub(crate) legacy_work: u64,
    pub(crate) last_byte: u8,
    /// `u8::MAX` means all recorded layers are collapse-safe (no `0xFF 0x80..=0x8F`);
    /// values `0..u8::MAX` encode `!collapse_safe` with that many leading clean layers.
    pub(crate) safe_prefix_state: u8,
}

#[cfg(verus_keep_ghost)]
verus! {

pub(crate) open spec fn private_legacy_contrib_pair_view(
    c: PrivateLegacyContribution<'_>,
) -> (crate::specs::Part1CodeBlockContribution, Seq<u8>) {
    (
        crate::specs::Part1CodeBlockContribution {
            first_inclusion: c.ghost_contribution@.first_inclusion,
            zero_bitplanes: c.zero_bitplanes,
            new_passes: c.new_passes,
            data_length: c.data_length,
            high_throughput: c.ghost_contribution@.high_throughput,
            segment_count: c.ghost_contribution@.segment_count,
            segment_passes: c.ghost_contribution@.segment_passes,
            segment_lengths: c.ghost_contribution@.segment_lengths,
        },
        c.body@,
    )
}

pub(crate) open spec fn private_legacy_block_view(block: &PrivateLegacyBlock<'_>) -> crate::specs::PrivateLegacyBlockSpec {
    crate::specs::PrivateLegacyBlockSpec {
        width: block.width,
        height: block.height,
        significant_bitplanes: block.significant_bitplanes,
        orientation: block.orientation,
        style: block.style,
        allow_multiple_ht_sets: block.allow_multiple_ht_sets,
        ht_magnitude_bound: block.ht_magnitude_bound,
        contributions: match block.first {
            None => Seq::empty(),
            Some(first) => Seq::new(
                (1 + block.extra.len()) as nat,
                |i: int| if i == 0 {
                    private_legacy_contrib_pair_view(first)
                } else {
                    private_legacy_contrib_pair_view(block.extra@[i - 1])
                },
            ),
        },
    }
}

pub(crate) open spec fn private_legacy_block_fields_ok(block: &PrivateLegacyBlock<'_>) -> bool {
    match block.first {
        None => block.extra.len() == 0
            && block.total_passes == 0
            && block.total_bytes == 0
            && block.legacy_work == 0
            && block.safe_prefix_state == u8::MAX,
        Some(_) => {
            let v = private_legacy_block_view(block);
            let samples = (block.width as nat) * (block.height as nat);
            let body = crate::specs::private_legacy_concat_body(v.contributions);
            block.total_passes as nat == crate::specs::private_legacy_total_passes(v.contributions)
                && block.total_bytes as nat == body.len()
                && block.legacy_work as nat == crate::specs::private_legacy_total_work(samples, v.contributions)
                && body.len() > 0
                && block.last_byte == body.last()
                && (block.safe_prefix_state == u8::MAX ==> (
                    block.extra.len() >= 1 ==> crate::specs::private_legacy_no_invalid_ff_pair(body)
                ))
                && (block.safe_prefix_state < u8::MAX ==> (
                    (block.safe_prefix_state as nat) <= v.contributions.len()
                        && (block.safe_prefix_state >= 1 ==>
                            crate::specs::private_legacy_no_invalid_ff_pair(
                                crate::specs::private_legacy_concat_body(v.contributions.take(block.safe_prefix_state as int))
                            ))
                ))
        }
    }
}

pub(crate) open spec fn private_legacy_blocks_fields_ok(blocks: Seq<PrivateLegacyBlock<'_>>) -> bool {
    forall|i: int| 0 <= i < blocks.len() ==> private_legacy_block_fields_ok(&#[trigger] blocks[i])
}

pub(crate) open spec fn private_legacy_blocks_view(blocks: Seq<PrivateLegacyBlock<'_>>) -> Seq<crate::specs::PrivateLegacyBlockSpec> {
    Seq::new(blocks.len(), |i: int| private_legacy_block_view(&blocks[i]))
}

pub(crate) open spec fn private_legacy_block_same_config(
    a: crate::specs::PrivateLegacyBlockSpec,
    b: crate::specs::PrivateLegacyBlockSpec,
) -> bool {
    a.width == b.width
        && a.height == b.height
        && a.significant_bitplanes == b.significant_bitplanes
        && a.orientation == b.orientation
        && a.style == b.style
        && a.allow_multiple_ht_sets == b.allow_multiple_ht_sets
        && a.ht_magnitude_bound == b.ht_magnitude_bound
}

pub(crate) open spec fn private_legacy_blocks_extends(
    before: Seq<crate::specs::PrivateLegacyBlockSpec>,
    after: Seq<crate::specs::PrivateLegacyBlockSpec>,
) -> bool {
    before.len() == after.len()
        && forall|i: int| 0 <= i < before.len() ==> crate::specs::private_legacy_block_extends(#[trigger] before[i], after[i])
}

pub(crate) proof fn private_legacy_blocks_extends_refl(
    a: Seq<crate::specs::PrivateLegacyBlockSpec>,
)
    ensures
        private_legacy_blocks_extends(a, a),
{
    assert forall|i: int| 0 <= i < a.len() implies crate::specs::private_legacy_block_extends(#[trigger] a[i], a[i]) by {
        assert(a[i].contributions.take(a[i].contributions.len() as int) =~= a[i].contributions);
    }
}

pub(crate) proof fn private_legacy_blocks_extends_trans(
    a: Seq<crate::specs::PrivateLegacyBlockSpec>,
    b: Seq<crate::specs::PrivateLegacyBlockSpec>,
    c: Seq<crate::specs::PrivateLegacyBlockSpec>,
)
    requires
        private_legacy_blocks_extends(a, b),
        private_legacy_blocks_extends(b, c),
    ensures
        private_legacy_blocks_extends(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies crate::specs::private_legacy_block_extends(#[trigger] a[i], c[i]) by {
        assert(crate::specs::private_legacy_block_extends(a[i], b[i]));
        assert(crate::specs::private_legacy_block_extends(b[i], c[i]));
        assert(c[i].contributions.take(a[i].contributions.len() as int) =~= a[i].contributions);
    }
}

pub(crate) open spec fn private_legacy_blocks_valid(
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    limits: &ResourceLimits,
) -> bool {
    forall|i: int| 0 <= i < blocks.len() ==> crate::specs::private_legacy_block_valid(
        #[trigger] blocks[i],
        crate::limits::resource_code_block_pass_limit(limits),
        crate::limits::resource_code_block_byte_limit(limits),
        crate::limits::resource_input_byte_limit(limits),
        crate::limits::resource_work_limit(limits),
    )
}

pub(crate) open spec fn private_legacy_blocks_all_segments_ok(
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    limits: &ResourceLimits,
) -> bool {
    private_legacy_blocks_valid(blocks, limits)
        && forall|i: int| 0 <= i < blocks.len() ==> crate::specs::private_legacy_block_segment_ok(
            #[trigger] blocks[i],
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        )
}

#[verifier::opaque]
pub(crate) open spec fn private_legacy_slot_decoders(
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    block_base: int,
    count: nat,
    limits: &ResourceLimits,
) -> Seq<crate::specs::Tier1DecoderState> {
    Seq::new(count, |j: int| {
        crate::specs::private_legacy_block_logical(
            blocks[block_base + j],
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        )
    })
}

pub(crate) proof fn private_legacy_slot_decoders_empty(
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    block_base: int,
    limits: &ResourceLimits,
)
    ensures
        private_legacy_slot_decoders(blocks, block_base, 0, limits)
            == Seq::<crate::specs::Tier1DecoderState>::empty(),
{
    reveal(private_legacy_slot_decoders);
    assert(private_legacy_slot_decoders(blocks, block_base, 0, limits)
        =~= Seq::<crate::specs::Tier1DecoderState>::empty());
}

pub(crate) proof fn private_legacy_slot_decoders_len(
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    block_base: int,
    count: nat,
    limits: &ResourceLimits,
)
    ensures
        private_legacy_slot_decoders(blocks, block_base, count, limits).len() == count,
{
    reveal(private_legacy_slot_decoders);
}

pub(crate) open spec fn private_legacy_precinct_logical(
    precinct: &PrivateLegacyPrecinct,
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    limits: &ResourceLimits,
) -> crate::specs::Part1PacketPrecinctState {
    crate::specs::Part1PacketPrecinctState {
        component: precinct.component,
        resolution: precinct.resolution,
        precinct: precinct.precinct,
        states: super::packet_states_view(precinct.states@),
        contexts: precinct.contexts@,
        decoders: private_legacy_slot_decoders(blocks, precinct.block_base as int, precinct.block_count as nat, limits),
        subbands: precinct.subbands@.map_values(|s: PacketSubbandState| super::packet_subband_view(&s)),
    }
}

pub(crate) open spec fn private_legacy_precincts_logical(
    precincts: Seq<PrivateLegacyPrecinct>,
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    limits: &ResourceLimits,
) -> Seq<crate::specs::Part1PacketPrecinctState> {
    Seq::new(precincts.len(), |i: int| private_legacy_precinct_logical(&precincts[i], blocks, limits))
}

pub(crate) open spec fn private_legacy_precinct_subband_empty(p: &PrivateLegacyPrecinct) -> bool {
    p.subbands.len() == 0
}

pub(crate) open spec fn private_legacy_precincts_layout_ok(
    precincts: Seq<PrivateLegacyPrecinct>,
    block_len: nat,
) -> bool {
    forall|i: int| 0 <= i < precincts.len() ==> {
        let p = #[trigger] precincts[i];
        p.states.len() == p.block_count
            && p.contexts.len() == p.block_count
            && (p.block_count == 0) == (p.subbands.len() == 0)
            && p.block_base as nat + p.block_count as nat <= block_len
            && forall|j: int| 0 <= j < precincts.len() && j != i ==> {
                let q = #[trigger] precincts[j];
                p.block_base as nat + p.block_count as nat <= q.block_base as nat
                    || q.block_base as nat + q.block_count as nat <= p.block_base as nat
            }
    }
}

}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        None => true,
        Some(block) => {
            let v = private_legacy_block_view(&block);
            v.width == width
                && v.height == height
                && v.significant_bitplanes == significant_bitplanes
                && v.orientation == orientation
                && v.style == style
                && v.allow_multiple_ht_sets == allow_multiple_ht_sets
                && v.ht_magnitude_bound == ht_magnitude_bound
                && v.contributions.len() == 0
                && private_legacy_block_fields_ok(&block)
                && width > 0 && height > 0 && (width as nat) * (height as nat) <= 4096
                && significant_bitplanes > 0
                && significant_bitplanes <= 31
                && significant_bitplanes <= crate::tier1::MAX_TIER1_BITPLANES
                && ht_magnitude_bound > 0
                && ht_magnitude_bound <= crate::tier1::tier1_max_ht_magnitude_bits()
                && crate::specs::private_lazy_style_ok(style)
                && crate::specs::part2_configured_checkpoint(
                    width, height, significant_bitplanes, orientation, style,
                    allow_multiple_ht_sets, ht_magnitude_bound, true,
                ) == Ok::<crate::specs::Tier1DecoderState, DecodeError>(crate::specs::private_legacy_block_initial(v))
        },
    },
))]
pub(crate) fn new_private_legacy_block<'data>(
    width: u16,
    height: u16,
    significant_bitplanes: u16,
    orientation: SubbandOrientation,
    style: Tier1CodingStyle,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
) -> Option<PrivateLegacyBlock<'data>> {
    let count = usize::from(width).checked_mul(usize::from(height))?;
    let style_ok = (matches!(style.block_coding, crate::tier1::Tier1BlockCoding::Legacy)
        && !style.force_high_throughput
        && !style.selective_arithmetic_coding_bypass
        && !style.reset_contexts
        && !style.terminate_all_passes
        && !style.segmentation_symbols
        && !style.predictable_termination)
        || (matches!(
            style.block_coding,
            crate::tier1::Tier1BlockCoding::HighThroughput
        ) && style.force_high_throughput);
    if count == 0
        || count > 4096
        || significant_bitplanes == 0
        || significant_bitplanes > 31
        || significant_bitplanes > crate::tier1::MAX_TIER1_BITPLANES
        || !crate::tier1::ht_magnitude_bound_valid(ht_magnitude_bound)
        || !style_ok
    {
        return None;
    }
    let block = PrivateLegacyBlock {
        width,
        height,
        significant_bitplanes,
        orientation,
        style,
        allow_multiple_ht_sets,
        ht_magnitude_bound,
        first: None,
        extra: Vec::new(),
        total_passes: 0,
        total_bytes: 0,
        legacy_work: 0,
        last_byte: 0,
        safe_prefix_state: u8::MAX,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(width > 0 && height > 0) by(nonlinear_arith)
            requires (width as nat) * (height as nat) > 0;
        crate::specs::private_legacy_block_initial_matches_configured(private_legacy_block_view(&block));
    }
    Some(block)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == crate::specs::private_legacy_no_invalid_ff_pair(bytes@),
))]
fn slice_no_invalid_ff_pair(bytes: &[u8]) -> bool {
    let limit = bytes.len().saturating_sub(1);
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= limit,
            limit == if bytes.len() == 0 { 0usize } else { (bytes.len() - 1) as usize },
            forall|k: int| 0 <= k < i && k + 1 < bytes.len() ==>
                !(#[trigger] bytes@[k] == 0xffu8 && 0x80u8 <= bytes@[k + 1] && bytes@[k + 1] <= 0x8fu8),
        decreases limit - i,
    ))]
    while i < limit {
        let cur = bytes[i];
        let next = bytes[i + 1];
        #[allow(
            clippy::manual_range_contains,
            reason = "Direct comparisons keep Verus loop invariants simple."
        )]
        if cur == 0xff && next >= 0x80 && next <= 0x8f {
            return false;
        }
        i += 1;
    }
    true
}

impl<'data> PrivateLegacyBlock<'data> {
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(60))]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires
            private_legacy_block_fields_ok(old(self)),
            crate::specs::private_legacy_block_valid(
                private_legacy_block_view(old(self)),
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            ),
        ensures result ==> {
            let before = private_legacy_block_view(old(self));
            let after = private_legacy_block_view(final(self));
            private_legacy_block_fields_ok(final(self))
                && private_legacy_block_same_config(before, after)
                && after.contributions == before.contributions.push((super::code_block_contribution_view(&contribution), body@))
                && crate::specs::private_legacy_block_extends(before, after)
                && crate::specs::private_legacy_block_valid(
                    after,
                    crate::limits::resource_code_block_pass_limit(limits),
                    crate::limits::resource_code_block_byte_limit(limits),
                    crate::limits::resource_input_byte_limit(limits),
                    crate::limits::resource_work_limit(limits),
                )
        },
    ))]
    fn record_contribution(
        &mut self,
        contribution: CodeBlockContribution,
        body: &'data [u8],
        limits: &ResourceLimits,
    ) -> bool {
        let Ok(first_seg) = contribution.segment(0) else {
            return false;
        };
        let is_ht = matches!(
            self.style.block_coding,
            crate::tier1::Tier1BlockCoding::HighThroughput
        );
        if contribution.high_throughput != is_ht
            || contribution.new_passes == 0
            || contribution.segment_count() != 1
            || first_seg.passes != contribution.new_passes
            || first_seg.data_length != contribution.data_length
            || (body.len() as u64) != u64::from(contribution.data_length)
            || (body.len() as u64) > u64::from(u32::MAX)
        {
            return false;
        }
        let body_len = body.len() as u64;
        let samples = u64::from(self.width) * u64::from(self.height);
        let new_passes = u32::from(contribution.new_passes);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before_view = private_legacy_block_view(self);
            let ghost c_spec = super::code_block_contribution_view(&contribution);
        }
        if is_ht {
            if self.first.is_some()
                || contribution.new_passes != 1
                || body.is_empty()
                || contribution.zero_bitplanes >= self.significant_bitplanes
                || 1 > limits.maximum_code_block_passes()
                || body_len > limits.maximum_code_block_bytes()
            {
                return false;
            }
            let Some(ht_work_base) = samples.checked_add(body_len) else {
                return false;
            };
            let Some(ht_work) = ht_work_base.checked_add(1) else {
                return false;
            };
            if ht_work > limits.maximum_work_units() {
                return false;
            }
            let Some(legacy_work) = samples.checked_add(body_len) else {
                return false;
            };
            self.first = Some(PrivateLegacyContribution {
                zero_bitplanes: contribution.zero_bitplanes,
                new_passes: contribution.new_passes,
                data_length: contribution.data_length,
                body,
                #[cfg(verus_keep_ghost)]
                ghost_contribution: verus_exec_expr!(Ghost(c_spec)),
            });
            self.total_passes = 1;
            self.total_bytes = body_len;
            self.legacy_work = legacy_work;
            self.last_byte = body[body.len() - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
                reveal_with_fuel(crate::specs::private_legacy_total_passes, 2);
                reveal_with_fuel(crate::specs::private_legacy_total_work, 2);
                let after_view = private_legacy_block_view(self);
                assert(after_view.contributions =~= before_view.contributions.push((c_spec, body@)));
                assert(after_view.contributions.drop_last() =~= Seq::<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>::empty());
                assert(crate::specs::private_legacy_concat_body(after_view.contributions) =~= body@);
                assert(crate::specs::private_legacy_total_passes(after_view.contributions) == 1);
                assert((samples as nat) * 1 == samples as nat);
                assert(crate::specs::private_legacy_total_work(samples as nat, after_view.contributions.drop_last()) == 0);
                assert(crate::specs::private_legacy_total_work(samples as nat, after_view.contributions) == legacy_work as nat);
                assert(after_view.contributions.take(0) =~= before_view.contributions);
            }
            return true;
        }
        match self.first {
            None => {
                if body.is_empty() || contribution.zero_bitplanes >= self.significant_bitplanes {
                    return false;
                }
                let eff = self.significant_bitplanes - contribution.zero_bitplanes;
                let max_passes = 3 * u32::from(eff) - 2;
                if new_passes > max_passes || new_passes > limits.maximum_code_block_passes() {
                    return false;
                }
                if body_len > limits.maximum_code_block_bytes()
                    || body_len > limits.maximum_input_bytes()
                {
                    return false;
                }
                let Some(base_work) = samples.checked_mul(u64::from(new_passes)) else {
                    return false;
                };
                let Some(total_work) = base_work.checked_add(body_len) else {
                    return false;
                };
                if total_work > limits.maximum_work_units() {
                    return false;
                }
                self.first = Some(PrivateLegacyContribution {
                    zero_bitplanes: contribution.zero_bitplanes,
                    new_passes: contribution.new_passes,
                    data_length: contribution.data_length,
                    body,
                    #[cfg(verus_keep_ghost)]
                    ghost_contribution: verus_exec_expr!(Ghost(c_spec)),
                });
                self.total_passes = new_passes;
                self.total_bytes = body_len;
                self.legacy_work = total_work;
                self.last_byte = body[body.len() - 1];
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
                    reveal_with_fuel(crate::specs::private_legacy_total_passes, 2);
                    reveal_with_fuel(crate::specs::private_legacy_total_work, 2);
                    let after_view = private_legacy_block_view(self);
                    assert(after_view.contributions =~= before_view.contributions.push((c_spec, body@)));
                    assert(after_view.contributions.drop_last() =~= Seq::<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>::empty());
                    assert(crate::specs::private_legacy_concat_body(after_view.contributions) =~= body@);
                    assert(crate::specs::private_legacy_total_passes(after_view.contributions) == new_passes as nat);
                    assert(crate::specs::private_legacy_total_work(samples as nat, after_view.contributions) == total_work as nat);
                    assert(after_view.contributions.take(0) =~= before_view.contributions);
                }
                true
            }
            Some(first) => {
                if contribution.zero_bitplanes != first.zero_bitplanes {
                    return false;
                }
                let eff = self.significant_bitplanes - first.zero_bitplanes;
                let max_passes = 3 * u32::from(eff) - 2;
                let Some(next_passes) = self.total_passes.checked_add(new_passes) else {
                    return false;
                };
                if next_passes > max_passes || next_passes > limits.maximum_code_block_passes() {
                    return false;
                }
                let Some(next_bytes) = self.total_bytes.checked_add(body_len) else {
                    return false;
                };
                if next_bytes > u64::from(u32::MAX)
                    || next_bytes > limits.maximum_code_block_bytes()
                    || next_bytes > limits.maximum_input_bytes()
                {
                    return false;
                }
                let Some(step_base) = samples.checked_mul(u64::from(next_passes)) else {
                    return false;
                };
                let Some(step_work) = step_base.checked_add(next_bytes) else {
                    return false;
                };
                let Some(next_work) = self.legacy_work.checked_add(step_work) else {
                    return false;
                };
                if next_work > limits.maximum_work_units() {
                    return false;
                }
                let Some(next_len) = self.extra.len().checked_add(2) else {
                    return false;
                };
                if next_len >= usize::from(u8::MAX) {
                    return false;
                }
                if crate::allocation::reserve_additional(&mut self.extra, 1).is_err() {
                    return false;
                }
                let prev_len = self.extra.len() + 1;
                let prev_collapse_safe = self.safe_prefix_state == u8::MAX;
                let prev_safe_prefix_len = if prev_collapse_safe {
                    if self.extra.is_empty() {
                        0_usize
                    } else {
                        prev_len
                    }
                } else {
                    usize::from(self.safe_prefix_state)
                };
                let prev_clean = if prev_collapse_safe {
                    if self.extra.is_empty() {
                        slice_no_invalid_ff_pair(first.body)
                    } else {
                        true
                    }
                } else {
                    false
                };
                let body_clean = if prev_clean {
                    if body.is_empty() {
                        true
                    } else {
                        let b0 = body[0];
                        #[allow(
                            clippy::manual_range_contains,
                            reason = "Direct comparisons keep Verus loop invariants simple."
                        )]
                        let boundary_ok = !(self.last_byte == 0xff && b0 >= 0x80 && b0 <= 0x8f);
                        boundary_ok && slice_no_invalid_ff_pair(body)
                    }
                } else {
                    false
                };
                let (next_collapse_safe, next_safe_prefix_len) = if !prev_collapse_safe {
                    (false, prev_safe_prefix_len)
                } else if !prev_clean {
                    (false, 0_usize)
                } else if body_clean {
                    (true, next_len)
                } else {
                    (false, prev_len)
                };
                self.extra.push(PrivateLegacyContribution {
                    zero_bitplanes: contribution.zero_bitplanes,
                    new_passes: contribution.new_passes,
                    data_length: contribution.data_length,
                    body,
                    #[cfg(verus_keep_ghost)]
                    ghost_contribution: verus_exec_expr!(Ghost(c_spec)),
                });
                self.total_passes = next_passes;
                self.total_bytes = next_bytes;
                self.legacy_work = next_work;
                if !body.is_empty() {
                    self.last_byte = body[body.len() - 1];
                }
                self.safe_prefix_state = if next_collapse_safe {
                    u8::MAX
                } else {
                    next_safe_prefix_len as u8
                };
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(private_legacy_block_view(self).contributions =~= before_view.contributions.push((c_spec, body@)));
                    if prev_collapse_safe && before_view.contributions.len() >= 2 {
                        assert(before_view.contributions.take(prev_safe_prefix_len as int) =~= before_view.contributions);
                    }
                    record_extra_contribution_proof(
                        before_view,
                        private_legacy_block_view(self),
                        c_spec,
                        first.body@,
                        body@,
                        self.total_passes,
                        self.total_bytes,
                        self.legacy_work,
                        step_base,
                        old(self).last_byte,
                        prev_collapse_safe,
                        prev_safe_prefix_len,
                        prev_clean,
                        body_clean,
                        next_collapse_safe,
                        next_safe_prefix_len,
                        limits,
                    );
                    if next_collapse_safe {
                        assert(private_legacy_block_view(self).contributions.take(next_safe_prefix_len as int)
                            =~= private_legacy_block_view(self).contributions);
                    }
                }
                true
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn concat_no_invalid_ff_pair(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() > 0,
        crate::specs::private_legacy_no_invalid_ff_pair(a),
        b.len() > 0 ==> (
            !(a.last() == 0xffu8 && 0x80u8 <= b[0] && b[0] <= 0x8fu8)
                && crate::specs::private_legacy_no_invalid_ff_pair(b)
        ),
    ensures
        crate::specs::private_legacy_no_invalid_ff_pair(a + b),
{
    let ab = a + b;
    assert forall|i: int| 0 <= i < ab.len() - 1 implies
        !(#[trigger] ab[i] == 0xffu8 && 0x80u8 <= ab[i + 1] && ab[i + 1] <= 0x8fu8) by {
        if i + 1 < a.len() {
            assert(ab[i] == a[i]);
            assert(ab[i + 1] == a[i + 1]);
        } else if i + 1 == a.len() {
            assert(ab[i] == a.last());
            assert(ab[i + 1] == b[0]);
        } else {
            let j = i - a.len();
            assert(ab[i] == b[j]);
            assert(ab[i + 1] == b[j + 1]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn record_extra_safe_prefix_proof(
    old_cs: Seq<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>,
    new_cs: Seq<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>,
    c_spec: crate::specs::Part1CodeBlockContribution,
    first_body: Seq<u8>,
    body: Seq<u8>,
    prev_last_byte: u8,
    prev_collapse_safe: bool,
    prev_safe_prefix_len: usize,
    prev_clean: bool,
    body_clean: bool,
    next_collapse_safe: bool,
    next_safe_prefix_len: usize,
)
    requires
        old_cs.len() >= 1,
        old_cs[0].1 == first_body,
        new_cs == old_cs.push((c_spec, body)),
        crate::specs::private_legacy_concat_body(old_cs).len() > 0,
        prev_last_byte == crate::specs::private_legacy_concat_body(old_cs).last(),
        prev_safe_prefix_len <= old_cs.len(),
        prev_collapse_safe && old_cs.len() >= 2 ==> prev_safe_prefix_len == old_cs.len(),
        prev_safe_prefix_len >= 1 ==>
            crate::specs::private_legacy_no_invalid_ff_pair(
                crate::specs::private_legacy_concat_body(old_cs.take(prev_safe_prefix_len as int))
            ),
        prev_clean ==> prev_collapse_safe,
        prev_clean && old_cs.len() == 1 ==>
            crate::specs::private_legacy_no_invalid_ff_pair(first_body),
        body_clean ==> (
            prev_clean && (body.len() > 0 ==> (
                !(prev_last_byte == 0xffu8 && 0x80u8 <= body[0] && body[0] <= 0x8fu8)
                    && crate::specs::private_legacy_no_invalid_ff_pair(body)
            ))
        ),
        !prev_collapse_safe ==> (!next_collapse_safe && next_safe_prefix_len == prev_safe_prefix_len),
        prev_collapse_safe && !prev_clean ==> (!next_collapse_safe && next_safe_prefix_len == 0),
        prev_collapse_safe && prev_clean && !body_clean ==>
            (!next_collapse_safe && next_safe_prefix_len == old_cs.len()),
        prev_collapse_safe && prev_clean && body_clean ==>
            (next_collapse_safe && next_safe_prefix_len == new_cs.len()),
    ensures
        next_safe_prefix_len <= new_cs.len(),
        next_collapse_safe ==> next_safe_prefix_len == new_cs.len(),
        next_safe_prefix_len >= 1 ==>
            crate::specs::private_legacy_no_invalid_ff_pair(
                crate::specs::private_legacy_concat_body(new_cs.take(next_safe_prefix_len as int))
            ),
{
    hide(crate::specs::private_legacy_no_invalid_ff_pair);
    reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
    assert(new_cs.drop_last() =~= old_cs);
    assert(new_cs.take(old_cs.len() as int) =~= old_cs);
    let old_concat = crate::specs::private_legacy_concat_body(old_cs);
    let new_concat = crate::specs::private_legacy_concat_body(new_cs);
    assert(new_concat =~= old_concat + body);
    if !prev_collapse_safe {
        if prev_safe_prefix_len >= 1 {
            assert(new_cs.take(prev_safe_prefix_len as int) =~= old_cs.take(prev_safe_prefix_len as int));
        }
    } else if prev_clean {
        if old_cs.len() == 1 {
            assert(old_cs.drop_last() =~= Seq::<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>::empty());
            assert(old_concat =~= first_body);
        } else {
            assert(old_cs.take(old_cs.len() as int) =~= old_cs);
        }
        assert(crate::specs::private_legacy_no_invalid_ff_pair(old_concat));
        if body_clean {
            assert(new_cs.take(new_cs.len() as int) =~= new_cs);
            concat_no_invalid_ff_pair(old_concat, body);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn record_extra_contribution_proof(
    before_view: crate::specs::PrivateLegacyBlockSpec,
    after_view: crate::specs::PrivateLegacyBlockSpec,
    c_spec: crate::specs::Part1CodeBlockContribution,
    first_body: Seq<u8>,
    body: Seq<u8>,
    next_passes: u32,
    next_bytes: u64,
    next_work: u64,
    step_base: u64,
    prev_last_byte: u8,
    prev_collapse_safe: bool,
    prev_safe_prefix_len: usize,
    prev_clean: bool,
    body_clean: bool,
    next_collapse_safe: bool,
    next_safe_prefix_len: usize,
    limits: &ResourceLimits,
)
    requires
        crate::specs::private_legacy_style_ok(before_view.style),
        crate::specs::private_legacy_block_valid(
            before_view,
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        ),
        before_view.contributions.len() >= 1,
        before_view.contributions[0].1 == first_body,
        after_view == (crate::specs::PrivateLegacyBlockSpec {
            contributions: before_view.contributions.push((c_spec, body)),
            ..before_view
        }),
        crate::specs::private_legacy_contrib_shape_ok(c_spec, body, before_view.contributions[0].0.zero_bitplanes),
        next_passes as nat == crate::specs::private_legacy_total_passes(before_view.contributions) + c_spec.new_passes as nat,
        next_passes <= crate::limits::resource_code_block_pass_limit(limits),
        next_passes as nat <= 3 * ((before_view.significant_bitplanes - before_view.contributions[0].0.zero_bitplanes) as nat) - 2,
        next_bytes as nat == crate::specs::private_legacy_concat_body(before_view.contributions).len() + body.len(),
        next_bytes <= crate::limits::resource_code_block_byte_limit(limits),
        next_bytes <= crate::limits::resource_input_byte_limit(limits),
        next_bytes <= u32::MAX as u64,
        step_base as nat == (before_view.width as nat) * (before_view.height as nat) * (next_passes as nat),
        next_work as nat == crate::specs::private_legacy_total_work(
            (before_view.width as nat) * (before_view.height as nat),
            before_view.contributions,
        ) + (step_base as nat) + (next_bytes as nat),
        next_work <= crate::limits::resource_work_limit(limits),
        crate::specs::private_legacy_concat_body(before_view.contributions).len() > 0 ==>
            prev_last_byte == crate::specs::private_legacy_concat_body(before_view.contributions).last(),
        prev_safe_prefix_len <= before_view.contributions.len(),
        prev_collapse_safe && before_view.contributions.len() >= 2 ==>
            prev_safe_prefix_len == before_view.contributions.len(),
        prev_safe_prefix_len >= 1 ==>
            crate::specs::private_legacy_no_invalid_ff_pair(
                crate::specs::private_legacy_concat_body(before_view.contributions.take(prev_safe_prefix_len as int))
            ),
        prev_clean ==> prev_collapse_safe,
        prev_clean && before_view.contributions.len() == 1 ==>
            crate::specs::private_legacy_no_invalid_ff_pair(first_body),
        body_clean ==> (
            prev_clean && (body.len() > 0 ==> (
                !(prev_last_byte == 0xffu8 && 0x80u8 <= body[0] && body[0] <= 0x8fu8)
                    && crate::specs::private_legacy_no_invalid_ff_pair(body)
            ))
        ),
        !prev_collapse_safe ==> (!next_collapse_safe && next_safe_prefix_len == prev_safe_prefix_len),
        prev_collapse_safe && !prev_clean ==> (!next_collapse_safe && next_safe_prefix_len == 0),
        prev_collapse_safe && prev_clean && !body_clean ==>
            (!next_collapse_safe && next_safe_prefix_len == before_view.contributions.len()),
        prev_collapse_safe && prev_clean && body_clean ==>
            (next_collapse_safe && next_safe_prefix_len == after_view.contributions.len()),
    ensures
        crate::specs::private_legacy_block_extends(before_view, after_view),
        crate::specs::private_legacy_block_valid(
            after_view,
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        ),
        crate::specs::private_legacy_total_passes(after_view.contributions) == next_passes as nat,
        crate::specs::private_legacy_concat_body(after_view.contributions).len() == next_bytes as nat,
        crate::specs::private_legacy_total_work(
            (after_view.width as nat) * (after_view.height as nat),
            after_view.contributions,
        ) == next_work as nat,
        crate::specs::private_legacy_concat_body(after_view.contributions).len() > 0 ==>
            crate::specs::private_legacy_concat_body(after_view.contributions).last()
                == if body.len() > 0 { body.last() } else { prev_last_byte },
        next_safe_prefix_len <= after_view.contributions.len(),
        next_collapse_safe ==> next_safe_prefix_len == after_view.contributions.len(),
        next_safe_prefix_len >= 1 ==>
            crate::specs::private_legacy_no_invalid_ff_pair(
                crate::specs::private_legacy_concat_body(after_view.contributions.take(next_safe_prefix_len as int))
            ),
{
    assert(!crate::specs::private_ht_style_ok(before_view.style));
    reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
    reveal_with_fuel(crate::specs::private_legacy_total_passes, 2);
    reveal_with_fuel(crate::specs::private_legacy_total_work, 2);
    let old_cs = before_view.contributions;
    let new_cs = after_view.contributions;
    assert(new_cs.drop_last() =~= old_cs);
    assert(new_cs.take(old_cs.len() as int) =~= old_cs);
    let old_concat = crate::specs::private_legacy_concat_body(old_cs);
    let new_concat = crate::specs::private_legacy_concat_body(new_cs);
    assert(new_concat =~= old_concat + body);
    record_extra_safe_prefix_proof(
        old_cs,
        new_cs,
        c_spec,
        first_body,
        body,
        prev_last_byte,
        prev_collapse_safe,
        prev_safe_prefix_len,
        prev_clean,
        body_clean,
        next_collapse_safe,
        next_safe_prefix_len,
    );
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

pub(crate) open spec fn private_legacy_subband_execution(
    spec: PrivateLegacySubbandSpec,
    decoders: Seq<crate::specs::Tier1DecoderState>,
) -> crate::specs::Part2PacketSubbandExecution {
    crate::specs::Part2PacketSubbandExecution {
        orientation: spec.orientation,
        across: spec.across,
        down: spec.down,
        maximum_zero: spec.significant_bitplanes,
        decoders,
    }
}

pub(crate) open spec fn private_legacy_specs_match_executions(
    specs: Seq<PrivateLegacySubbandSpec>,
    executions: Seq<crate::specs::Part2PacketSubbandExecution>,
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    block_base: usize,
    limits: &ResourceLimits,
) -> bool {
    specs.len() == executions.len() && {
        let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let input_limit = crate::limits::resource_input_byte_limit(limits);
        let work_limit = crate::limits::resource_work_limit(limits);
        forall|i: int| 0 <= i < specs.len() ==> {
            let s = #[trigger] specs[i];
            let e = executions[i];
            e.orientation == s.orientation
                && e.across == s.across
                && e.down == s.down
                && e.maximum_zero == s.significant_bitplanes
                && e.decoders.len() == s.count
                && s.first_offset as nat + s.count as nat + block_base as nat <= blocks.len()
                && e.decoders == private_legacy_slot_decoders(
                    blocks,
                    block_base as int + s.first_offset as int,
                    s.count as nat,
                    limits,
                )
        }
    }
}

pub(crate) open spec fn private_legacy_specs_contiguous(
    specs: Seq<PrivateLegacySubbandSpec>,
    total: usize,
) -> bool {
    specs.len() <= 3
        && (specs.len() == 0 ==> total == 0)
        && (specs.len() >= 1 ==> specs[0].first_offset == 0 && specs[0].first_offset + specs[0].count <= total)
        && (specs.len() == 1 ==> specs[0].count == total)
        && (specs.len() >= 2 ==> specs[1].first_offset == specs[0].count && specs[1].first_offset + specs[1].count <= total)
        && (specs.len() == 2 ==> specs[1].first_offset + specs[1].count == total)
        && (specs.len() == 3 ==> specs[2].first_offset == specs[1].first_offset + specs[1].count
            && specs[2].first_offset + specs[2].count == total)
}

}

pub(crate) struct PrivateLegacySubbandSpec {
    pub(crate) orientation: SubbandOrientation,
    pub(crate) across: u32,
    pub(crate) down: u32,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    pub(crate) first_offset: usize,
    pub(crate) count: usize,
    pub(crate) significant_bitplanes: u16,
}

pub(crate) struct PrivateLegacyPrecinct {
    pub(crate) component: u16,
    pub(crate) resolution: u8,
    pub(crate) precinct: u32,
    pub(crate) states: Vec<CodeBlockPacketState>,
    pub(crate) contexts: Vec<CodeBlockPacketContext>,
    pub(crate) subbands: Vec<PacketSubbandState>,
    pub(crate) block_base: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    pub(crate) block_count: usize,
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        states.len() == decoded_total,
        contexts.len() == decoded_total,
        total == decoded_total as u64,
        block_base + decoded_total + s.count <= ghost_blocks@.len(),
        s.first_offset == decoded_total,
        ghost_exec@.orientation == s.orientation,
        ghost_exec@.across == s.across,
        ghost_exec@.down == s.down,
        ghost_exec@.maximum_zero == s.significant_bitplanes,
        ghost_exec@.decoders == private_legacy_slot_decoders(
            ghost_blocks@, block_base as int + s.first_offset as int, s.count as nat, limits,
        ),
    ensures match result {
        None => true,
        Some((next_states, next_contexts, next_subband, next_total, next_decoded)) => {
            next_decoded == decoded_total + s.count
                && next_total == next_decoded as u64
                && next_states.len() == next_decoded
                && next_contexts.len() == next_decoded
                && s.count > 0
                && ({
                    let cur_state = crate::specs::Part1PacketPrecinctState {
                        component,
                        resolution,
                        precinct,
                        states: super::packet_states_view(states@),
                        contexts: contexts@,
                        decoders: private_legacy_slot_decoders(ghost_blocks@, block_base as int, decoded_total as nat, limits),
                        subbands: prev_subbands@,
                    };
                    let next_state = crate::specs::Part1PacketPrecinctState {
                        component,
                        resolution,
                        precinct,
                        states: super::packet_states_view(next_states@),
                        contexts: next_contexts@,
                        decoders: private_legacy_slot_decoders(ghost_blocks@, block_base as int, next_decoded as nat, limits),
                        subbands: prev_subbands@.push(super::packet_subband_view(&next_subband)),
                    };
                    crate::specs::part2_precinct_execution(
                        cur_state, total, ghost_exec@, style, limits,
                    ) == Ok::<(crate::specs::Part1PacketPrecinctState, u64), DecodeError>((next_state, next_total))
                })
        },
    },
))]
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn push_private_legacy_subband(
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] component: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] resolution: u8,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] precinct: u32,
    style: Tier1CodingStyle,
    s: &PrivateLegacySubbandSpec,
    states: Vec<CodeBlockPacketState>,
    contexts: Vec<CodeBlockPacketContext>,
    total: u64,
    decoded_total: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] block_base: usize,
    limits: &ResourceLimits,
    #[cfg(verus_keep_ghost)] ghost_exec: Ghost<crate::specs::Part2PacketSubbandExecution>,
    #[cfg(verus_keep_ghost)] ghost_blocks: Ghost<Seq<crate::specs::PrivateLegacyBlockSpec>>,
    #[cfg(verus_keep_ghost)] prev_subbands: Ghost<Seq<crate::specs::Part1PacketSubbandState>>,
) -> Option<(
    Vec<CodeBlockPacketState>,
    Vec<CodeBlockPacketContext>,
    PacketSubbandState,
    u64,
    usize,
)> {
    if s.across == 0
        || s.down == 0
        || s.count == 0
        || s.significant_bitplanes == 0
        || s.significant_bitplanes > crate::tier1::MAX_TIER1_BITPLANES
    {
        return None;
    }
    let count_u64 = u64::from(s.across).checked_mul(u64::from(s.down))?;
    let next_total = total.checked_add(count_u64)?;
    if next_total > limits.maximum_code_blocks() || next_total > limits.maximum_work_units() {
        return None;
    }
    let count_usize = usize::try_from(count_u64).ok()?;
    if count_usize != s.count {
        return None;
    }
    let next_decoded = decoded_total.checked_add(count_usize)?;
    let Ok((next_states, next_contexts)) = prepare_precinct_contexts(
        states,
        contexts,
        count_usize,
        s.across,
        s.significant_bitplanes,
        style,
    ) else {
        return None;
    };
    if next_states.len() != next_decoded || next_contexts.len() != next_decoded {
        return None;
    }
    let Ok(inclusion_tree) = tag_tree_new(s.across, s.down, limits) else {
        return None;
    };
    let Ok(zero_bitplane_tree) = tag_tree_new(s.across, s.down, limits) else {
        return None;
    };
    let new_subband = PacketSubbandState {
        orientation: s.orientation,
        code_blocks_across: s.across,
        code_blocks_down: s.down,
        first_decoder: decoded_total,
        decoder_count: count_usize,
        inclusion_tree,
        zero_bitplane_tree,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::packet_subband_view);
        reveal(private_legacy_slot_decoders);
        let d_prev = private_legacy_slot_decoders(ghost_blocks@, block_base as int, decoded_total as nat, limits);
        let d_next = private_legacy_slot_decoders(ghost_blocks@, block_base as int, next_decoded as nat, limits);
        assert(d_prev.len() == decoded_total);
        assert(ghost_exec@.decoders.len() == count_usize);
        assert(d_prev + ghost_exec@.decoders =~= d_next) by {
            assert forall|j: int| 0 <= j < d_next.len() implies (d_prev + ghost_exec@.decoders)[j] == d_next[j] by {
                if j >= decoded_total as int {
                    let k = j - decoded_total as int;
                    assert(block_base as int + s.first_offset as int + k == block_base as int + j);
                    assert(ghost_exec@.decoders[k] == d_next[j]);
                }
            }
        }
    }
    Some((
        next_states,
        next_contexts,
        new_subband,
        next_total,
        next_decoded,
    ))
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn precinct_init_run_step(
    executions: Seq<crate::specs::Part2PacketSubbandExecution>,
    style: Tier1CodingStyle,
    limits: &ResourceLimits,
    index: nat,
    cur_state: crate::specs::Part1PacketPrecinctState,
    total: u64,
    next_state: crate::specs::Part1PacketPrecinctState,
    next_total: u64,
)
    requires
        index < executions.len(),
        crate::specs::part2_precinct_execution(cur_state, total, executions[index as int], style, limits)
            == Ok::<(crate::specs::Part1PacketPrecinctState, u64), DecodeError>((next_state, next_total)),
    ensures
        crate::specs::part2_precinct_initialization_run(executions, style, limits, index, cur_state, total)
            == crate::specs::part2_precinct_initialization_run(executions, style, limits, index + 1, next_state, next_total),
{
    hide(crate::specs::part2_precinct_execution);
    reveal_with_fuel(crate::specs::part2_precinct_initialization_run, 1);
}

#[verifier::spinoff_prover]
proof fn precinct_init_run_done(
    executions: Seq<crate::specs::Part2PacketSubbandExecution>,
    style: Tier1CodingStyle,
    limits: &ResourceLimits,
    state: crate::specs::Part1PacketPrecinctState,
    total: u64,
)
    ensures
        crate::specs::part2_precinct_initialization_run(executions, style, limits, executions.len(), state, total)
            == Ok::<crate::specs::Part1PacketPrecinctState, DecodeError>(state),
{
    hide(crate::specs::part2_precinct_execution);
    reveal_with_fuel(crate::specs::part2_precinct_initialization_run, 1);
}

}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        block_base + total_blocks <= ghost_blocks@.len(),
        private_legacy_specs_match_executions(specs@, ghost_executions@, ghost_blocks@, block_base, limits),
        private_legacy_specs_contiguous(specs@, total_blocks),
    ensures match result {
        None => true,
        Some(precinct_state) => {
            precinct_state.component == component
                && precinct_state.resolution == resolution
                && precinct_state.precinct == precinct
                && precinct_state.block_base == block_base
                && precinct_state.block_count == total_blocks
                && precinct_state.states.len() == precinct_state.block_count
                && precinct_state.contexts.len() == precinct_state.block_count
                && (precinct_state.block_count == 0) == private_legacy_precinct_subband_empty(&precinct_state)
                && crate::specs::part2_precinct_from_executions(
                    component, resolution, precinct, style, ghost_executions@, limits,
                ) == Ok::<crate::specs::Part1PacketPrecinctState, DecodeError>(
                    private_legacy_precinct_logical(&precinct_state, ghost_blocks@, limits),
                )
        },
    },
))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn new_private_legacy_precinct(
    component: u16,
    resolution: u8,
    precinct: u32,
    style: Tier1CodingStyle,
    specs: &[PrivateLegacySubbandSpec],
    block_base: usize,
    total_blocks: usize,
    limits: &ResourceLimits,
    #[cfg(verus_keep_ghost)] ghost_executions: Ghost<
        Seq<crate::specs::Part2PacketSubbandExecution>,
    >,
    #[cfg(verus_keep_ghost)] ghost_blocks: Ghost<Seq<crate::specs::PrivateLegacyBlockSpec>>,
) -> Option<PrivateLegacyPrecinct> {
    if specs.len() > 3 {
        return None;
    }
    let Ok(mut subbands) = crate::allocation::empty_with_capacity(specs.len()) else {
        return None;
    };
    let mut states: Vec<CodeBlockPacketState> = Vec::new();
    let mut contexts: Vec<CodeBlockPacketContext> = Vec::new();
    #[cfg_attr(not(verus_keep_ghost), allow(unused_assignments))]
    let mut total = 0_u64;
    let mut decoded_total = 0_usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(super::packet_states_view(states@)
            =~= Seq::<crate::specs::Part1CodeBlockPacketState>::empty());
        assert(subbands@.map_values(|s: PacketSubbandState| super::packet_subband_view(&s))
            =~= Seq::<crate::specs::Part1PacketSubbandState>::empty());
        private_legacy_slot_decoders_empty(ghost_blocks@, block_base as int, limits);
    }
    if !specs.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_subbands_view = subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b));
            let ghost prev_state = crate::specs::Part1PacketPrecinctState {
                component,
                resolution,
                precinct,
                states: super::packet_states_view(states@),
                contexts: contexts@,
                decoders: private_legacy_slot_decoders(ghost_blocks@, block_base as int, decoded_total as nat, limits),
                subbands: prev_subbands_view,
            };
            let ghost prev_total = total;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let _ = specs@[0];
            let _ = ghost_executions@[0];
        }
        let (next_states, next_contexts, new_subband, next_total, next_decoded) =
            push_private_legacy_subband(
                component,
                resolution,
                precinct,
                style,
                &specs[0],
                states,
                contexts,
                total,
                decoded_total,
                block_base,
                limits,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(ghost_executions @ [0])),
                #[cfg(verus_keep_ghost)]
                ghost_blocks,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(prev_subbands_view)),
            )?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost new_subband_view = super::packet_subband_view(&new_subband); }
        subbands.push(new_subband);
        states = next_states;
        contexts = next_contexts;
        total = next_total;
        decoded_total = next_decoded;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b))
                =~= prev_subbands_view.push(new_subband_view));
            let next_state = crate::specs::Part1PacketPrecinctState {
                component,
                resolution,
                precinct,
                states: super::packet_states_view(states@),
                contexts: contexts@,
                decoders: private_legacy_slot_decoders(ghost_blocks@, block_base as int, decoded_total as nat, limits),
                subbands: subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b)),
            };
            precinct_init_run_step(ghost_executions@, style, limits, 0, prev_state, prev_total, next_state, total);
        }
    }
    if 1 < specs.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_subbands_view = subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b));
            let ghost prev_state = crate::specs::Part1PacketPrecinctState {
                component,
                resolution,
                precinct,
                states: super::packet_states_view(states@),
                contexts: contexts@,
                decoders: private_legacy_slot_decoders(ghost_blocks@, block_base as int, decoded_total as nat, limits),
                subbands: prev_subbands_view,
            };
            let ghost prev_total = total;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let _ = specs@[1];
            let _ = ghost_executions@[1];
        }
        let (next_states, next_contexts, new_subband, next_total, next_decoded) =
            push_private_legacy_subband(
                component,
                resolution,
                precinct,
                style,
                &specs[1],
                states,
                contexts,
                total,
                decoded_total,
                block_base,
                limits,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(ghost_executions @ [1])),
                #[cfg(verus_keep_ghost)]
                ghost_blocks,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(prev_subbands_view)),
            )?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost new_subband_view = super::packet_subband_view(&new_subband); }
        subbands.push(new_subband);
        states = next_states;
        contexts = next_contexts;
        total = next_total;
        decoded_total = next_decoded;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b))
                =~= prev_subbands_view.push(new_subband_view));
            let next_state = crate::specs::Part1PacketPrecinctState {
                component,
                resolution,
                precinct,
                states: super::packet_states_view(states@),
                contexts: contexts@,
                decoders: private_legacy_slot_decoders(ghost_blocks@, block_base as int, decoded_total as nat, limits),
                subbands: subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b)),
            };
            precinct_init_run_step(ghost_executions@, style, limits, 1, prev_state, prev_total, next_state, total);
        }
    }
    if 2 < specs.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_subbands_view = subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b));
            let ghost prev_state = crate::specs::Part1PacketPrecinctState {
                component,
                resolution,
                precinct,
                states: super::packet_states_view(states@),
                contexts: contexts@,
                decoders: private_legacy_slot_decoders(ghost_blocks@, block_base as int, decoded_total as nat, limits),
                subbands: prev_subbands_view,
            };
            let ghost prev_total = total;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let _ = specs@[2];
            let _ = ghost_executions@[2];
        }
        let (next_states, next_contexts, new_subband, next_total, next_decoded) =
            push_private_legacy_subband(
                component,
                resolution,
                precinct,
                style,
                &specs[2],
                states,
                contexts,
                total,
                decoded_total,
                block_base,
                limits,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(ghost_executions @ [2])),
                #[cfg(verus_keep_ghost)]
                ghost_blocks,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(prev_subbands_view)),
            )?;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost new_subband_view = super::packet_subband_view(&new_subband); }
        subbands.push(new_subband);
        states = next_states;
        contexts = next_contexts;
        #[cfg_attr(not(verus_keep_ghost), allow(unused_assignments))]
        {
            total = next_total;
        }
        decoded_total = next_decoded;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b))
                =~= prev_subbands_view.push(new_subband_view));
            let next_state = crate::specs::Part1PacketPrecinctState {
                component,
                resolution,
                precinct,
                states: super::packet_states_view(states@),
                contexts: contexts@,
                decoders: private_legacy_slot_decoders(ghost_blocks@, block_base as int, decoded_total as nat, limits),
                subbands: subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b)),
            };
            precinct_init_run_step(ghost_executions@, style, limits, 2, prev_state, prev_total, next_state, total);
        }
    }
    if decoded_total != total_blocks {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let final_state = crate::specs::Part1PacketPrecinctState {
            component,
            resolution,
            precinct,
            states: super::packet_states_view(states@),
            contexts: contexts@,
            decoders: private_legacy_slot_decoders(ghost_blocks@, block_base as int, decoded_total as nat, limits),
            subbands: subbands@.map_values(|b: PacketSubbandState| super::packet_subband_view(&b)),
        };
        precinct_init_run_done(ghost_executions@, style, limits, final_state, total);
    }
    Some(PrivateLegacyPrecinct {
        component,
        resolution,
        precinct,
        states,
        contexts,
        subbands,
        block_base,
        block_count: total_blocks,
    })
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn execute_private_legacy_body_step_proof(
    b_init: Seq<crate::specs::PrivateLegacyBlockSpec>,
    b_before: Seq<crate::specs::PrivateLegacyBlockSpec>,
    b_after: Seq<crate::specs::PrivateLegacyBlockSpec>,
    c_view: Seq<Option<crate::specs::Part1CodeBlockContribution>>,
    data: Seq<u8>,
    error_offset: usize,
    decode_tier1: bool,
    block_base: usize,
    n_slots: usize,
    ci: usize,
    body_start: usize,
    offset_before: usize,
    offset: usize,
    seg_before: u32,
    segments: u32,
    pass_before: u32,
    passes: u32,
    limits: &ResourceLimits,
)
    requires
        block_base + n_slots <= b_init.len(),
        ci < n_slots,
        c_view.len() == n_slots,
        b_before.len() == b_init.len(),
        b_after.len() == b_init.len(),
        private_legacy_blocks_extends(b_init, b_before),
        private_legacy_blocks_valid(b_before, limits),
        forall|k: int| 0 <= k < b_after.len() && k != block_base as int + ci as int ==>
            b_after[k] == b_before[k],
        c_view[ci as int].is_none() ==> (
            b_after[block_base as int + ci as int] == b_before[block_base as int + ci as int]
                && offset == offset_before && segments == seg_before && passes == pass_before
        ),
        c_view[ci as int].is_some() ==> ({
            let c_spec = c_view[ci as int].unwrap();
            offset_before + c_spec.data_length as nat == offset
                && offset <= data.len()
                && if decode_tier1 {
                    let b_idx = block_base as int + ci as int;
                    let body_slice = data.subrange(offset_before as int, offset as int);
                    b_after[b_idx] == crate::specs::PrivateLegacyBlockSpec {
                        contributions: b_before[b_idx].contributions.push((c_spec, body_slice)),
                        ..b_before[b_idx]
                    }
                        && crate::specs::private_legacy_block_valid(
                            b_after[b_idx],
                            crate::limits::resource_code_block_pass_limit(limits),
                            crate::limits::resource_code_block_byte_limit(limits),
                            crate::limits::resource_input_byte_limit(limits),
                            crate::limits::resource_work_limit(limits),
                        )
                        && segments == seg_before + 1
                        && passes == pass_before + c_spec.new_passes as u32
                } else {
                    b_after[block_base as int + ci as int] == b_before[block_base as int + ci as int]
                        && segments == seg_before && passes == pass_before
                }
        }),
        forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
            private_legacy_blocks_extends(b_before, end_blocks)
                && private_legacy_blocks_all_segments_ok(end_blocks, limits) ==> {
            let d_init = private_legacy_slot_decoders(b_init, block_base as int, n_slots as nat, limits);
            let d_before = private_legacy_slot_decoders(b_before, block_base as int, n_slots as nat, limits);
            crate::specs::part1_packet_body_execute_at(
                crate::specs::Part1PacketBodyExecution { decoders: d_init, index: 0, offset: body_start, segments: 0, passes: 0 },
                c_view, data, error_offset, 0, decode_tier1,
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            ) == crate::specs::part1_packet_body_execute_at(
                crate::specs::Part1PacketBodyExecution { decoders: d_before, index: ci, offset: offset_before, segments: seg_before, passes: pass_before },
                c_view, data, error_offset, 0, decode_tier1,
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            )
        },
    ensures
        private_legacy_blocks_extends(b_init, b_after),
        private_legacy_blocks_valid(b_after, limits),
        forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
            private_legacy_blocks_extends(b_after, end_blocks)
                && private_legacy_blocks_all_segments_ok(end_blocks, limits) ==> {
            let d_init = private_legacy_slot_decoders(b_init, block_base as int, n_slots as nat, limits);
            let d_after = private_legacy_slot_decoders(b_after, block_base as int, n_slots as nat, limits);
            crate::specs::part1_packet_body_execute_at(
                crate::specs::Part1PacketBodyExecution { decoders: d_init, index: 0, offset: body_start, segments: 0, passes: 0 },
                c_view, data, error_offset, 0, decode_tier1,
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            ) == crate::specs::part1_packet_body_execute_at(
                crate::specs::Part1PacketBodyExecution { decoders: d_after, index: (ci + 1) as usize, offset, segments, passes },
                c_view, data, error_offset, 0, decode_tier1,
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            )
        },
{
    let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
    let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
    let input_limit = crate::limits::resource_input_byte_limit(limits);
    let work_limit = crate::limits::resource_work_limit(limits);
    reveal(crate::specs::part1_packet_body_execute_at);
    assert(private_legacy_blocks_valid(b_after, limits)) by {
        assert forall|k: int| 0 <= k < b_after.len() implies
            crate::specs::private_legacy_block_valid(#[trigger] b_after[k], pass_limit, byte_limit, input_limit, work_limit) by {
            if k != block_base as int + ci as int {
                assert(b_after[k] == b_before[k]);
            }
        }
    }
    assert(private_legacy_blocks_extends(b_before, b_after)) by {
        assert forall|k: int| 0 <= k < b_before.len() implies
            crate::specs::private_legacy_block_extends(#[trigger] b_before[k], b_after[k]) by {
            if k != block_base as int + ci as int || c_view[ci as int].is_none() || !decode_tier1 {
                assert(b_after[k] == b_before[k]);
                assert(b_after[k].contributions.take(b_before[k].contributions.len() as int) =~= b_before[k].contributions);
            } else {
                assert(b_after[k].contributions.take(b_before[k].contributions.len() as int) =~= b_before[k].contributions);
            }
        }
    }
    private_legacy_blocks_extends_trans(b_init, b_before, b_after);
    assert forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
        private_legacy_blocks_extends(b_after, end_blocks)
            && private_legacy_blocks_all_segments_ok(end_blocks, limits) implies {
        let d_init = private_legacy_slot_decoders(b_init, block_base as int, n_slots as nat, limits);
        let d_after = private_legacy_slot_decoders(b_after, block_base as int, n_slots as nat, limits);
        crate::specs::part1_packet_body_execute_at(
            crate::specs::Part1PacketBodyExecution { decoders: d_init, index: 0, offset: body_start, segments: 0, passes: 0 },
            c_view, data, error_offset, 0, decode_tier1, pass_limit, byte_limit, input_limit, work_limit,
        ) == crate::specs::part1_packet_body_execute_at(
            crate::specs::Part1PacketBodyExecution { decoders: d_after, index: (ci + 1) as usize, offset, segments, passes },
            c_view, data, error_offset, 0, decode_tier1, pass_limit, byte_limit, input_limit, work_limit,
        )
    } by {
        private_legacy_blocks_extends_trans(b_before, b_after, end_blocks);
        let d_before = private_legacy_slot_decoders(b_before, block_base as int, n_slots as nat, limits);
        let d_after = private_legacy_slot_decoders(b_after, block_base as int, n_slots as nat, limits);
        if let Some(c_spec) = c_view[ci as int] {
            if decode_tier1 {
                reveal(crate::specs::part1_legacy_code_block_staged);
                reveal(private_legacy_slot_decoders);
                let b_idx = block_base as int + ci as int;
                crate::specs::private_legacy_block_extend_segment_ok(
                    b_after[b_idx], end_blocks[b_idx], pass_limit, byte_limit, input_limit, work_limit,
                );
                crate::specs::private_legacy_block_logical_at_prefix(
                    b_after[b_idx], b_before[b_idx], b_before[b_idx].contributions.len(),
                    pass_limit, byte_limit, input_limit, work_limit,
                );
                let body_slice = data.subrange(offset_before as int, offset as int);
                if crate::specs::private_ht_style_ok(b_after[b_idx].style) {
                    crate::specs::private_ht_block_characterize(
                        b_after[b_idx], pass_limit, byte_limit, input_limit, work_limit,
                    );
                    let tx = crate::specs::part1_code_block_body_transaction(
                        d_before[ci as int], c_spec, body_slice,
                        pass_limit, byte_limit, input_limit, work_limit,
                    );
                    assert(d_after[ci as int] == tx.1);
                    assert(d_after =~= d_before.update(ci as int, tx.1));
                } else {
                    crate::specs::private_legacy_block_characterize(
                        b_after[b_idx], pass_limit, byte_limit, input_limit, work_limit,
                    );
                    let tx = crate::specs::part1_legacy_code_block_transaction(
                        d_before[ci as int], c_spec, body_slice,
                        pass_limit, byte_limit, input_limit, work_limit,
                    );
                    assert(crate::specs::part1_code_block_body_transaction(
                        d_before[ci as int], c_spec, body_slice,
                        pass_limit, byte_limit, input_limit, work_limit,
                    ) == tx);
                    assert(d_after[ci as int] == tx.1);
                    assert(d_after =~= d_before.update(ci as int, tx.1));
                }
            } else {
                assert(b_after =~= b_before);
                assert(d_after =~= d_before);
            }
        } else {
            assert(b_after =~= b_before);
            assert(d_after =~= d_before);
        }
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        block_base + contributions.len() <= old(blocks).len(),
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
    ensures
        final(blocks).len() == old(blocks).len(),
        forall|k: int| 0 <= k < old(blocks).len()
            && !(block_base as int <= k && k < block_base as int + contributions.len() as int)
            ==> final(blocks)@[k] == old(blocks)@[k],
        match result {
            None => true,
            Some((end_offset, segments, passes)) => {
                let b0 = private_legacy_blocks_view(old(blocks)@);
                let b1 = private_legacy_blocks_view(final(blocks)@);
                private_legacy_blocks_fields_ok(final(blocks)@)
                    && private_legacy_blocks_extends(b0, b1)
                    && private_legacy_blocks_valid(b1, limits)
                    && forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
                        private_legacy_blocks_extends(b1, end_blocks)
                            && private_legacy_blocks_all_segments_ok(end_blocks, limits) ==> {
                        let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
                        let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
                        let input_limit = crate::limits::resource_input_byte_limit(limits);
                        let work_limit = crate::limits::resource_work_limit(limits);
                        let d0 = private_legacy_slot_decoders(b0, block_base as int, contributions.len() as nat, limits);
                        let d1 = private_legacy_slot_decoders(b1, block_base as int, contributions.len() as nat, limits);
                        let c_view = contributions@.map_values(|c: Option<CodeBlockContribution>| super::code_block_contribution_option_view(c));
                        crate::specs::part1_packet_body_execute(
                            crate::specs::Part1PacketBodyExecution {
                                decoders: d0,
                                index: 0,
                                offset: body_start,
                                segments: 0,
                                passes: 0,
                            },
                            c_view,
                            data@,
                            error_offset,
                            decode_tier1,
                            pass_limit,
                            byte_limit,
                            input_limit,
                            work_limit,
                        ) == (
                            Ok::<(), DecodeError>(()),
                            crate::specs::Part1PacketBodyExecution {
                                decoders: d1,
                                index: contributions.len(),
                                offset: end_offset,
                                segments,
                                passes,
                            },
                        )
                    }
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn execute_private_legacy_body_contributions<'data>(
    blocks: &mut [PrivateLegacyBlock<'data>],
    block_base: usize,
    contributions: &[Option<CodeBlockContribution>],
    data: &'data [u8],
    body_start: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] error_offset: usize,
    decode_tier1: bool,
    limits: &ResourceLimits,
) -> Option<(usize, u32, u32)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
        let ghost b_init = private_legacy_blocks_view(blocks@);
        let ghost c_view = contributions@.map_values(|c: Option<CodeBlockContribution>| super::code_block_contribution_option_view(c));
        let ghost d_init = private_legacy_slot_decoders(b_init, block_base as int, contributions.len() as nat, limits);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        private_legacy_blocks_extends_refl(b_init);
    }
    let n_slots = contributions.len();
    let mut ci = 0_usize;
    let mut offset = body_start;
    let mut segments = 0_u32;
    let mut passes = 0_u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ci <= n_slots,
            n_slots == contributions.len(),
            blocks.len() == old(blocks).len(),
            block_base + n_slots <= blocks.len(),
            pass_limit == crate::limits::resource_code_block_pass_limit(limits),
            byte_limit == crate::limits::resource_code_block_byte_limit(limits),
            input_limit == crate::limits::resource_input_byte_limit(limits),
            work_limit == crate::limits::resource_work_limit(limits),
            b_init == private_legacy_blocks_view(old(blocks)@),
            c_view == contributions@.map_values(|c: Option<CodeBlockContribution>| super::code_block_contribution_option_view(c)),
            d_init == private_legacy_slot_decoders(b_init, block_base as int, n_slots as nat, limits),
            forall|k: int| 0 <= k < blocks.len()
                && !(block_base as int <= k && k < block_base as int + n_slots as int)
                ==> blocks@[k] == old(blocks)@[k],
            private_legacy_blocks_fields_ok(blocks@),
            private_legacy_blocks_extends(b_init, private_legacy_blocks_view(blocks@)),
            private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
            forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
                private_legacy_blocks_extends(private_legacy_blocks_view(blocks@), end_blocks)
                    && private_legacy_blocks_all_segments_ok(end_blocks, limits) ==> {
                let d_cur = private_legacy_slot_decoders(private_legacy_blocks_view(blocks@), block_base as int, n_slots as nat, limits);
                crate::specs::part1_packet_body_execute_at(
                    crate::specs::Part1PacketBodyExecution { decoders: d_init, index: 0, offset: body_start, segments: 0, passes: 0 },
                    c_view, data@, error_offset, 0, decode_tier1, pass_limit, byte_limit, input_limit, work_limit,
                ) == crate::specs::part1_packet_body_execute_at(
                    crate::specs::Part1PacketBodyExecution { decoders: d_cur, index: ci, offset, segments, passes },
                    c_view, data@, error_offset, 0, decode_tier1, pass_limit, byte_limit, input_limit, work_limit,
                )
            },
        decreases n_slots - ci,
    ))]
    while ci < n_slots {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b_before = private_legacy_blocks_view(blocks@);
            let ghost offset_before = offset;
            let ghost seg_before = segments;
            let ghost pass_before = passes;
        }
        if let Some(contrib) = contributions[ci] {
            let len = usize::try_from(contrib.data_length).ok()?;
            let body_end = offset.checked_add(len)?;
            let body = data.get(offset..body_end)?;
            if decode_tier1 {
                let block_idx = block_base + ci;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(b_before[block_idx as int] == private_legacy_block_view(&blocks@[block_idx as int]));
                }
                if !blocks[block_idx].record_contribution(contrib, body, limits) {
                    return None;
                }
                segments = segments.checked_add(1)?;
                passes = passes.checked_add(u32::from(contrib.new_passes))?;
            }
            offset = body_end;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let b_after = private_legacy_blocks_view(blocks@);
            execute_private_legacy_body_step_proof(
                b_init, b_before, b_after,
                c_view, data@, error_offset, decode_tier1,
                block_base, n_slots, ci, body_start,
                offset_before, offset, seg_before, segments, pass_before, passes, limits,
            );
        }
        ci += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part1_packet_body_execute);
        reveal(crate::specs::part1_packet_body_execute_at);
    }
    Some((offset, segments, passes))
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result ==> {
        final(buf).len() == count
            && final(buf)@.map_values(|v: Option<CodeBlockContribution>| super::code_block_contribution_option_view(v))
                == Seq::new(count as nat, |_: int| None::<crate::specs::Part1CodeBlockContribution>)
    },
))]
fn reset_none_vec(buf: &mut Vec<Option<CodeBlockContribution>>, count: usize) -> bool {
    buf.clear();
    if crate::allocation::reserve_additional(buf, count).is_err() {
        return false;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant buf.len() <= count,
            buf@ == Seq::new(buf.len() as nat, |_: int| None::<CodeBlockContribution>),
        decreases count - buf.len(),
    ))]
    while buf.len() < count {
        buf.push(None);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(buf@ =~= Seq::new(buf.len() as nat, |_: int| None::<CodeBlockContribution>));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(buf@.map_values(|v: Option<CodeBlockContribution>| super::code_block_contribution_option_view(v))
            =~= Seq::new(count as nat, |_: int| None::<crate::specs::Part1CodeBlockContribution>));
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        precinct.states.len() == precinct.block_count,
        precinct.contexts.len() == precinct.block_count,
        contributions.len() == precinct.block_count,
        (precinct.block_count == 0) == (precinct.subbands.len() == 0),
        precinct.block_base + precinct.block_count <= old(blocks).len(),
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
    ensures
        final(blocks).len() == old(blocks).len(),
        forall|k: int| 0 <= k < old(blocks).len()
            && !(precinct.block_base as int <= k && k < precinct.block_base as int + precinct.block_count as int)
            ==> final(blocks)@[k] == old(blocks)@[k],
        match result {
            None => true,
            Some((decoded, tile_bytes, packed_bytes)) => {
                let b0 = private_legacy_blocks_view(old(blocks)@);
                let b1 = private_legacy_blocks_view(final(blocks)@);
                let c_view = contributions@.map_values(|v: Option<CodeBlockContribution>| super::code_block_contribution_option_view(v));
                private_legacy_blocks_fields_ok(final(blocks)@)
                    && private_legacy_blocks_extends(b0, b1)
                    && private_legacy_blocks_valid(b1, limits)
                    && forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
                        private_legacy_blocks_extends(b1, end_blocks)
                            && private_legacy_blocks_all_segments_ok(end_blocks, limits) ==> {
                        crate::specs::part1_precinct_payload_body(
                            private_legacy_precinct_logical(precinct, b0, limits),
                            c_view,
                            data@,
                            super::precinct_payload_parameters_view(parameters),
                            packet_present,
                            contribution_count,
                            header_bytes,
                            body_start,
                            packed_bytes_consumed,
                            crate::limits::resource_code_block_pass_limit(limits),
                            crate::limits::resource_code_block_byte_limit(limits),
                            crate::limits::resource_input_byte_limit(limits),
                            crate::limits::resource_work_limit(limits),
                        ) == (
                            Ok::<(PacketBodyDecode, usize, usize), DecodeError>((decoded, tile_bytes, packed_bytes)),
                            private_legacy_precinct_logical(precinct, b1, limits),
                        )
                    }
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn decode_private_legacy_precinct_body<'data>(
    precinct: &PrivateLegacyPrecinct,
    blocks: &mut [PrivateLegacyBlock<'data>],
    contributions: &[Option<CodeBlockContribution>],
    data: &'data [u8],
    parameters: PrecinctPayloadParameters,
    packet_present: bool,
    contribution_count: u32,
    header_bytes: usize,
    body_start: usize,
    packed_bytes_consumed: usize,
    limits: &ResourceLimits,
) -> Option<(PacketBodyDecode, usize, usize)> {
    let code_blocks = precinct.states.len() as u64;
    let mut preflight = PacketBodyPreflight {
        index: 0,
        end: body_start,
    };
    if preflight_packet_body_ranges(
        contributions,
        data,
        &mut preflight,
        (parameters.error_offset, 0),
    )
    .is_err()
    {
        return None;
    }
    let tile_offset = preflight.end;
    let (_, segments, passes) = execute_private_legacy_body_contributions(
        blocks,
        precinct.block_base,
        contributions,
        data,
        body_start,
        parameters.error_offset,
        parameters.decode_tier1,
        limits,
    )?;
    let body_bytes = tile_offset.checked_sub(body_start)?;
    if tile_offset > usize::MAX - packed_bytes_consumed {
        return None;
    }
    let logical_bytes = crate::refinement::packet_logical_bytes(tile_offset, packed_bytes_consumed);
    if let Some(expected_len) = parameters.expected_packet_length {
        let expected_usize = usize::try_from(expected_len).ok()?;
        if !crate::refinement::packet_length_matches(logical_bytes, expected_usize) {
            return None;
        }
    }
    let decoded = PacketBodyDecode {
        present: packet_present,
        code_blocks: u32::try_from(code_blocks).ok()?,
        contributions: contribution_count,
        segments,
        passes,
        header_bytes: u32::try_from(header_bytes).ok()?,
        body_bytes: u32::try_from(body_bytes).ok()?,
        bytes_consumed: u32::try_from(logical_bytes).ok()?,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part1_precinct_payload_body);
        reveal(super::precinct_payload_parameters_view);
    }
    Some((decoded, tile_offset, packed_bytes_consumed))
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        old(precinct).states.len() == old(precinct).block_count,
        old(precinct).contexts.len() == old(precinct).block_count,
        (old(precinct).block_count == 0) == (old(precinct).subbands.len() == 0),
        old(precinct).block_base + old(precinct).block_count <= old(blocks).len(),
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
    ensures
        final(precinct).component == old(precinct).component,
        final(precinct).resolution == old(precinct).resolution,
        final(precinct).precinct == old(precinct).precinct,
        final(precinct).block_base == old(precinct).block_base,
        final(precinct).block_count == old(precinct).block_count,
        final(precinct).contexts.len() == final(precinct).block_count,
        final(blocks).len() == old(blocks).len(),
        forall|k: int| 0 <= k < old(blocks).len()
            && !(old(precinct).block_base as int <= k && k < old(precinct).block_base as int + old(precinct).block_count as int)
            ==> final(blocks)@[k] == old(blocks)@[k],
        match result {
            None => true,
            Some((decoded, tile_bytes, packed_bytes)) => {
                let b0 = private_legacy_blocks_view(old(blocks)@);
                let b1 = private_legacy_blocks_view(final(blocks)@);
                final(precinct).states.len() == final(precinct).block_count
                    && (final(precinct).block_count == 0) == (final(precinct).subbands.len() == 0)
                    && private_legacy_blocks_fields_ok(final(blocks)@)
                    && private_legacy_blocks_extends(b0, b1)
                    && private_legacy_blocks_valid(b1, limits)
                    && forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
                        private_legacy_blocks_extends(b1, end_blocks)
                            && private_legacy_blocks_all_segments_ok(end_blocks, limits) ==> {
                        crate::specs::part1_precinct_packet_owned(
                            private_legacy_precinct_logical(old(precinct), b0, limits),
                            crate::codestream::tile_part_owned_view(part),
                            offset,
                            packed@,
                            packed_offset,
                            expected,
                            sequence,
                            decode_tier1,
                            crate::limits::resource_code_block_limit(limits),
                            crate::limits::resource_packet_header_byte_limit(limits),
                            crate::limits::resource_code_block_pass_limit(limits),
                            crate::limits::resource_code_block_byte_limit(limits),
                            crate::limits::resource_input_byte_limit(limits),
                            crate::limits::resource_work_limit(limits),
                        ) == (
                            Ok::<(PacketBodyDecode, usize, usize), DecodeError>((decoded, tile_bytes, packed_bytes)),
                            private_legacy_precinct_logical(final(precinct), b1, limits),
                        )
                    }
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn decode_private_legacy_precinct_packet<'data>(
    precinct: &mut PrivateLegacyPrecinct,
    blocks: &mut [PrivateLegacyBlock<'data>],
    contributions_buf: &mut Vec<Option<CodeBlockContribution>>,
    part: &TilePartPayload<'data>,
    offset: usize,
    packed: &[u8],
    packed_offset: usize,
    expected: Option<u32>,
    sequence: u16,
    decode_tier1: bool,
    limits: &ResourceLimits,
) -> Option<(PacketBodyDecode, usize, usize)> {
    let n_slots = precinct.states.len();
    let code_blocks = n_slots as u64;
    if code_blocks > limits.maximum_code_blocks() || code_blocks > limits.maximum_work_units() {
        return None;
    }
    let data = part.data.get(offset..)?;
    let component_style = part
        .component_coding_styles
        .style(precinct.component)
        .ok()?;
    let style = component_style.tier1_coding_style().ok()?;
    let parameters = PrecinctPayloadParameters {
        error_offset: offset,
        packed_offset,
        expected_packet_length: expected,
        expected_sop_sequence: sequence,
        style,
        sop: part.coding_style.sop_markers,
        eph: part.coding_style.eph_markers,
        packed: part.packed_packet_headers.is_present(),
        decode_tier1,
    };
    let prefix = decode_precinct_packet_payload_prefix(data, packed, parameters, limits).ok()?;
    let mut reader = prefix.reader;
    let packet_data = prefix.packet_data;
    let packet_present = prefix.present;
    let sop_bytes = prefix.sop_bytes;
    if !reset_none_vec(contributions_buf, n_slots) {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(contributions_buf@.map_values(|v: Option<CodeBlockContribution>| super::code_block_contribution_option_view(v))
            =~= Seq::new(n_slots as nat, |i: int| None::<crate::specs::Part1CodeBlockContribution>));
    }
    let mut contribution_count = 0_u32;
    if packet_present && !precinct.contexts.is_empty() {
        let layer = precinct.contexts[0].layer;
        let mut progress = PrecinctHeaderProgress {
            subband_index: 0,
            local_index: 0,
            contribution_count: 0,
        };
        if decode_precinct_contribution_headers(
            &mut precinct.states,
            &precinct.contexts,
            &mut precinct.subbands,
            contributions_buf,
            &mut reader,
            PrecinctHeaderParameters { layer, style },
            &mut progress,
        )
        .is_err()
        {
            return None;
        }
        contribution_count = progress.contribution_count;
    }
    if precinct.states.len() != precinct.block_count
        || (precinct.block_count == 0) != precinct.subbands.is_empty()
        || contributions_buf.len() != precinct.block_count
    {
        return None;
    }
    if reader.finish_packet_header().is_err() {
        return None;
    }
    let header_bytes = reader.bytes_consumed();
    let mut tile_offset = sop_bytes;
    let mut packed_bytes_consumed = 0_usize;
    if parameters.packed {
        packed_bytes_consumed = header_bytes;
    } else {
        tile_offset = tile_offset.checked_add(header_bytes)?;
    }
    if parameters.eph {
        let marker_end = header_bytes.checked_add(2)?;
        let marker = packet_data.get(header_bytes..marker_end)?;
        if !crate::refinement::eph_valid(marker[0], marker[1]) {
            return None;
        }
        if parameters.packed {
            packed_bytes_consumed = marker_end;
        } else {
            tile_offset = tile_offset.checked_add(2)?;
        }
    }
    let body_start = tile_offset;
    let res = decode_private_legacy_precinct_body(
        precinct,
        blocks,
        contributions_buf,
        data,
        parameters,
        packet_present,
        contribution_count,
        header_bytes,
        body_start,
        packed_bytes_consumed,
        limits,
    )?;
    #[cfg(verus_keep_ghost)]
    proof! {
        private_legacy_slot_decoders_len(
            private_legacy_blocks_view(old(blocks)@),
            precinct.block_base as int,
            precinct.block_count as nat,
            limits,
        );
        crate::codestream::coding_style_known_packet_markers(&part.coding_style);
        reveal(crate::codestream::tile_part_owned_view);
        reveal(super::precinct_payload_parameters_view);
        reveal(crate::specs::part1_precinct_payload_headers);
        reveal(crate::specs::part1_precinct_payload_after_headers);
    }
    Some(res)
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn prove_precinct_indices_ok(
    grid: crate::specs::Part1PacketGrid,
    precincts: Seq<crate::specs::Part1PacketPrecinctState>,
    index: usize,
)
    requires
        index <= precincts.len(),
        precincts.len() <= usize::MAX,
        forall|k: int| index as int <= k < precincts.len() ==> crate::specs::part1_packet_grid_precinct_index(
            grid,
            precincts[k].component,
            precincts[k].resolution,
            precincts[k].precinct,
        ) == Ok::<usize, DecodeError>(k as usize),
    ensures
        crate::specs::part1_progression_precinct_indices(grid, precincts, index) == Ok::<(), DecodeError>(()),
    decreases precincts.len() - index as nat,
{
    reveal(crate::specs::part1_progression_precinct_indices);
    if index < precincts.len() {
        prove_precinct_indices_ok(grid, precincts, (index + 1) as usize);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result ==> {
        forall|k: int| 0 <= k < precincts.len() ==> crate::specs::part1_packet_grid_precinct_index(
            super::packet_grid_view(grid),
            precincts@[k].component,
            precincts@[k].resolution,
            precincts@[k].precinct,
        ) == Ok::<usize, DecodeError>(k as usize)
    },
))]
fn verify_private_legacy_precinct_indices(
    grid: &PacketGrid,
    precincts: &[PrivateLegacyPrecinct],
) -> bool {
    let mut idx = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant idx <= precincts.len(),
            forall|k: int| 0 <= k < idx ==> crate::specs::part1_packet_grid_precinct_index(
                super::packet_grid_view(grid),
                precincts@[k].component,
                precincts@[k].resolution,
                precincts@[k].precinct,
            ) == Ok::<usize, DecodeError>(k as usize),
        decreases precincts.len() - idx,
    ))]
    while idx < precincts.len() {
        let p = &precincts[idx];
        match grid.precinct_index(p.component, p.resolution, p.precinct) {
            Ok(expected) if expected == idx => {}
            _ => return false,
        }
        idx += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        old(precinct).states.len() == old(precinct).block_count,
        old(precinct).contexts.len() == old(precinct).block_count,
        (old(precinct).block_count == 0) == (old(precinct).subbands.len() == 0),
        old(precinct).block_base + old(precinct).block_count <= old(blocks).len(),
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), params.limits),
    ensures
        final(precinct).component == old(precinct).component,
        final(precinct).resolution == old(precinct).resolution,
        final(precinct).precinct == old(precinct).precinct,
        final(precinct).block_base == old(precinct).block_base,
        final(precinct).block_count == old(precinct).block_count,
        final(precinct).contexts.len() == final(precinct).block_count,
        final(blocks).len() == old(blocks).len(),
        forall|k: int| 0 <= k < old(blocks).len()
            && !(old(precinct).block_base as int <= k && k < old(precinct).block_base as int + old(precinct).block_count as int)
            ==> final(blocks)@[k] == old(blocks)@[k],
        match result {
            None => true,
            Some((decoded, tile_bytes, packed_bytes)) => {
                let b0 = private_legacy_blocks_view(old(blocks)@);
                let b1 = private_legacy_blocks_view(final(blocks)@);
                final(precinct).states.len() == final(precinct).block_count
                    && (final(precinct).block_count == 0) == (final(precinct).subbands.len() == 0)
                    && private_legacy_blocks_fields_ok(final(blocks)@)
                    && private_legacy_blocks_extends(b0, b1)
                    && private_legacy_blocks_valid(b1, params.limits)
                    && forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
                        private_legacy_blocks_extends(b1, end_blocks)
                            && private_legacy_blocks_all_segments_ok(end_blocks, params.limits) ==> {
                        crate::specs::part1_tile_precinct_packet_owned(
                            super::progression_tile_parameters_view(params),
                            crate::codestream::tile_part_owned_view(part),
                            super::progression_tile_progress_view(p),
                            coordinate,
                            expected,
                            private_legacy_precinct_logical(old(precinct), b0, params.limits),
                        ) == (
                            Ok::<(PacketBodyDecode, usize, usize), DecodeError>((decoded, tile_bytes, packed_bytes)),
                            private_legacy_precinct_logical(final(precinct), b1, params.limits),
                        )
                    }
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn decode_private_legacy_tile_precinct_packet<'a, 'data>(
    params: &ProgressionTileParameters<'a, 'data>,
    part: &TilePartPayload<'data>,
    p: &ProgressionTileProgress<'a>,
    coordinate: crate::packet::PacketCoordinate,
    expected: Option<u32>,
    precinct: &mut PrivateLegacyPrecinct,
    blocks: &mut [PrivateLegacyBlock<'data>],
    contributions_buf: &mut Vec<Option<CodeBlockContribution>>,
) -> Option<(PacketBodyDecode, usize, usize)> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::progression_tile_parameters_view);
        reveal(super::progression_tile_progress_view);
    }
    let packed = params.input.packed.get(p.current_tile_part)?;
    let decode = match params.selection {
        None => true,
        Some(counts) => {
            let &limit = counts.get(usize::from(coordinate.component))?;
            coordinate.resolution < limit
        }
    };
    let packets_so_far = p.packets;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((packets_so_far & 0xffffu64) <= u16::MAX as u64) by(bit_vector);
    }
    let sequence = (packets_so_far & u64::from(u16::MAX)) as u16;
    if set_progression_context_layer(&mut precinct.contexts, coordinate.layer).is_err() {
        return None;
    }
    decode_private_legacy_precinct_packet(
        precinct,
        blocks,
        contributions_buf,
        part,
        p.offset,
        packed,
        p.packed_offset,
        expected,
        sequence,
        decode,
        params.limits,
    )
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(25))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_precincts_layout_ok(old(precincts)@, old(blocks).len() as nat),
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), params.limits),
    ensures
        final(precincts).len() == old(precincts).len(),
        final(blocks).len() == old(blocks).len(),
        final(p).remaining_packets == old(p).remaining_packets,
        forall|i: int| 0 <= i < old(precincts).len() ==> {
            final(precincts)@[i].block_base == old(precincts)@[i].block_base
                && final(precincts)@[i].block_count == old(precincts)@[i].block_count
        },
        result ==> {
            let b0 = private_legacy_blocks_view(old(blocks)@);
            let b1 = private_legacy_blocks_view(final(blocks)@);
            private_legacy_precincts_layout_ok(final(precincts)@, final(blocks).len() as nat)
                && private_legacy_blocks_fields_ok(final(blocks)@)
                && private_legacy_blocks_extends(b0, b1)
                && private_legacy_blocks_valid(b1, params.limits)
                && forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
                    private_legacy_blocks_extends(b1, end_blocks)
                        && private_legacy_blocks_all_segments_ok(end_blocks, params.limits) ==> {
                    let exec0 = crate::specs::Part1TilePacketExecution {
                        progress: super::progression_tile_progress_view(old(p)),
                        precincts: private_legacy_precincts_logical(old(precincts)@, b0, params.limits),
                    };
                    let exec1 = crate::specs::Part1TilePacketExecution {
                        progress: super::progression_tile_progress_view(final(p)),
                        precincts: private_legacy_precincts_logical(final(precincts)@, b1, params.limits),
                    };
                    crate::specs::part1_tile_packet(
                        super::progression_tile_parameters_view(params),
                        exec0,
                        coordinate,
                    ) == (Ok::<(), DecodeError>(()), exec1)
                }
        },
))]
fn execute_private_legacy_packet<'a, 'data>(
    params: &ProgressionTileParameters<'a, 'data>,
    precincts: &mut [PrivateLegacyPrecinct],
    blocks: &mut [PrivateLegacyBlock<'data>],
    contributions_buf: &mut Vec<Option<CodeBlockContribution>>,
    p: &mut ProgressionTileProgress<'a>,
    coordinate: crate::packet::PacketCoordinate,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::progression_tile_parameters_view);
        reveal(super::progression_tile_progress_view);
    }
    let Some(part) = params.tile_parts.get(p.current_tile_part) else {
        return false;
    };
    let slot = progression_packet_slot(params.grid, coordinate);
    if let Ok((_, seen_index)) = slot {
        #[allow(
            clippy::collapsible_if,
            reason = "Avoid let-chains for MSRV 1.88 and Verus compatibility."
        )]
        if let Some(seen) = p.seen.get(seen_index) {
            if !crate::refinement::progression_emit_allowed(*seen) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    private_legacy_blocks_extends_refl(private_legacy_blocks_view(blocks@));
                }
                return true;
            }
        }
    }
    if p.length_tile_part != p.current_tile_part {
        p.length_iterator = part.packet_lengths.iter();
        p.length_tile_part = p.current_tile_part;
    }
    let expected = if part.packet_lengths.is_present() {
        match p.length_iterator.next_length() {
            Ok(Some(len)) => Some(len),
            _ => return false,
        }
    } else {
        None
    };
    let Ok((precinct_index, seen_index)) = slot else {
        return false;
    };
    let Some(seen) = p.seen.get(seen_index) else {
        return false;
    };
    if !crate::refinement::progression_emit_allowed(*seen) {
        #[cfg(verus_keep_ghost)]
        proof! {
            private_legacy_blocks_extends_refl(private_legacy_blocks_view(blocks@));
        }
        return true;
    }
    if precinct_index >= precincts.len() {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b_before = private_legacy_blocks_view(blocks@);
        let ghost prec_before = private_legacy_precincts_logical(precincts@, b_before, params.limits);
    }
    let packet_res = decode_private_legacy_tile_precinct_packet(
        params,
        part,
        p,
        coordinate,
        expected,
        &mut precincts[precinct_index],
        blocks,
        contributions_buf,
    );
    let Some((decoded, tile_bytes, packed_bytes)) = packet_res else {
        return false;
    };
    if account_progression_packet(p, decoded, tile_bytes, packed_bytes, expected, seen_index)
        .is_err()
    {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let b_after = private_legacy_blocks_view(blocks@);
        let prec_after = private_legacy_precincts_logical(precincts@, b_after, params.limits);
        reveal(private_legacy_slot_decoders);
        assert forall|i: int| 0 <= i < precincts.len() && i != precinct_index as int implies
            prec_after[i] == prec_before[i] by {
            let q = precincts@[i];
            assert forall|j: int| 0 <= j < q.block_count implies
                #[trigger] prec_after[i].decoders[j] == prec_before[i].decoders[j] by {
                assert(b_after[q.block_base as int + j] == b_before[q.block_base as int + j]);
            }
            assert(prec_after[i].decoders =~= prec_before[i].decoders);
        }
        assert(prec_after =~= prec_before.update(precinct_index as int, prec_after[precinct_index as int]));
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_precincts_layout_ok(old(precincts)@, old(blocks).len() as nat),
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), params.limits),
    ensures
        final(precincts).len() == old(precincts).len(),
        final(blocks).len() == old(blocks).len(),
        forall|i: int| 0 <= i < old(precincts).len() ==> {
            final(precincts)@[i].block_base == old(precincts)@[i].block_base
                && final(precincts)@[i].block_count == old(precincts)@[i].block_count
        },
        result ==> {
            let b0 = private_legacy_blocks_view(old(blocks)@);
            let b1 = private_legacy_blocks_view(final(blocks)@);
            private_legacy_precincts_layout_ok(final(precincts)@, final(blocks).len() as nat)
                && private_legacy_blocks_fields_ok(final(blocks)@)
                && private_legacy_blocks_extends(b0, b1)
                && private_legacy_blocks_valid(b1, params.limits)
                && forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
                    private_legacy_blocks_extends(b1, end_blocks)
                        && private_legacy_blocks_all_segments_ok(end_blocks, params.limits) ==> {
                    let exec0 = crate::specs::Part1TilePacketExecution {
                        progress: super::progression_tile_progress_view(old(p)),
                        precincts: private_legacy_precincts_logical(old(precincts)@, b0, params.limits),
                    };
                    let exec1 = crate::specs::Part1TilePacketExecution {
                        progress: super::progression_tile_progress_view(final(p)),
                        precincts: private_legacy_precincts_logical(final(precincts)@, b1, params.limits),
                    };
                    crate::specs::part1_tile_run(
                        super::progression_tile_parameters_view(params),
                        exec0,
                    ) == (Ok::<(), DecodeError>(()), exec1)
                }
        },
))]
fn run_private_legacy_tile_packets<'a, 'data>(
    params: &ProgressionTileParameters<'a, 'data>,
    precincts: &mut [PrivateLegacyPrecinct],
    blocks: &mut [PrivateLegacyBlock<'data>],
    contributions_buf: &mut Vec<Option<CodeBlockContribution>>,
    p: &mut ProgressionTileProgress<'a>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost p_view_init = super::progression_tile_progress_view(p);
        let ghost params_view = super::progression_tile_parameters_view(params);
        let ghost b_init = private_legacy_blocks_view(blocks@);
        let ghost prec_init = private_legacy_precincts_logical(precincts@, b_init, params.limits);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part1_tile_run);
        private_legacy_blocks_extends_refl(b_init);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            precincts.len() == old(precincts).len(),
            blocks.len() == old(blocks).len(),
            p_view_init == super::progression_tile_progress_view(old(p)),
            params_view == super::progression_tile_parameters_view(params),
            b_init == private_legacy_blocks_view(old(blocks)@),
            prec_init == private_legacy_precincts_logical(old(precincts)@, b_init, params.limits),
            forall|i: int| 0 <= i < precincts.len() ==> {
                precincts@[i].block_base == old(precincts)@[i].block_base
                    && precincts@[i].block_count == old(precincts)@[i].block_count
            },
            private_legacy_precincts_layout_ok(precincts@, blocks.len() as nat),
            private_legacy_blocks_fields_ok(blocks@),
            private_legacy_blocks_extends(b_init, private_legacy_blocks_view(blocks@)),
            private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), params.limits),
            forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
                private_legacy_blocks_extends(private_legacy_blocks_view(blocks@), end_blocks)
                    && private_legacy_blocks_all_segments_ok(end_blocks, params.limits) ==> {
                let exec_init = crate::specs::Part1TilePacketExecution { progress: p_view_init, precincts: prec_init };
                let exec_cur = crate::specs::Part1TilePacketExecution {
                    progress: super::progression_tile_progress_view(p),
                    precincts: private_legacy_precincts_logical(precincts@, private_legacy_blocks_view(blocks@), params.limits),
                };
                crate::specs::part1_tile_run(params_view, exec_init)
                    == crate::specs::part1_tile_run(params_view, exec_cur)
            },
        decreases p.remaining_packets,
    ))]
    loop {
        #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
        if crate::deadline::checkpoint().is_err() {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b_before = private_legacy_blocks_view(blocks@);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(crate::specs::part1_tile_run);
        }
        if advance_progression_tile_part(params, p).is_err() {
            return false;
        }
        if p.current_tile_part == params.tile_parts.len()
            && p.packets == params.grid.packet_count
            && all_progression_packets_seen(&p.seen)
        {
            return true;
        }
        let Ok(next_coord) = p.iterator.next_packet() else {
            return false;
        };
        let Some(coordinate) = next_coord else {
            return true;
        };
        if p.remaining_packets == 0 {
            return false;
        }
        p.remaining_packets -= 1;
        if p.current_tile_part == params.tile_parts.len() {
            if omit_progression_packet(params, p, coordinate, precincts.len()).is_err() {
                return false;
            }
            continue;
        }
        if !execute_private_legacy_packet(
            params,
            precincts,
            blocks,
            contributions_buf,
            p,
            coordinate,
        ) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let b_after = private_legacy_blocks_view(blocks@);
            private_legacy_blocks_extends_trans(b_init, b_before, b_after);
            assert forall|end_blocks: Seq<crate::specs::PrivateLegacyBlockSpec>|
                private_legacy_blocks_extends(b_after, end_blocks)
                    && private_legacy_blocks_all_segments_ok(end_blocks, params.limits) implies {
                let exec_init = crate::specs::Part1TilePacketExecution { progress: p_view_init, precincts: prec_init };
                let exec_cur = crate::specs::Part1TilePacketExecution {
                    progress: super::progression_tile_progress_view(p),
                    precincts: private_legacy_precincts_logical(precincts@, b_after, params.limits),
                };
                crate::specs::part1_tile_run(params_view, exec_init)
                    == crate::specs::part1_tile_run(params_view, exec_cur)
            } by {
                private_legacy_blocks_extends_trans(b_before, b_after, end_blocks);
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_precincts_layout_ok(old(precincts)@, old(blocks).len() as nat),
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
    ensures
        final(precincts).len() == old(precincts).len(),
        final(blocks).len() == old(blocks).len(),
        forall|i: int| 0 <= i < old(precincts).len() ==> {
            final(precincts)@[i].block_base == old(precincts)@[i].block_base
                && final(precincts)@[i].block_count == old(precincts)@[i].block_count
        },
        result ==> {
            let b0 = private_legacy_blocks_view(old(blocks)@);
            let b1 = private_legacy_blocks_view(final(blocks)@);
            private_legacy_precincts_layout_ok(final(precincts)@, final(blocks).len() as nat)
                && private_legacy_blocks_fields_ok(final(blocks)@)
                && private_legacy_blocks_extends(b0, b1)
                && private_legacy_blocks_valid(b1, limits)
                && (private_legacy_blocks_all_segments_ok(b1, limits) ==> {
                    let res = crate::specs::part1_progression_tile_decode_owned(
                        crate::codestream::tile_parts_owned_view(tile_parts@),
                        super::packet_grid_view(grid),
                        private_legacy_precincts_logical(old(precincts)@, b0, limits),
                        super::packet_selection_view(selection),
                        limits,
                    );
                    res.0.is_ok()
                        && res.1 == private_legacy_precincts_logical(final(precincts)@, b1, limits)
                })
        },
))]
pub(crate) fn collect_private_legacy_packets_with_buf<'data>(
    tile_parts: &[TilePartPayload<'data>],
    grid: &PacketGrid,
    precincts: &mut [PrivateLegacyPrecinct],
    blocks: &mut [PrivateLegacyBlock<'data>],
    selection: Option<&[u8]>,
    contributions_buf: &mut Vec<Option<CodeBlockContribution>>,
    limits: &ResourceLimits,
) -> bool {
    if validate_progression_layout(tile_parts, grid, selection, limits).is_err() {
        return false;
    }
    let Ok(total_precincts_u64) = grid.total_precinct_count() else {
        return false;
    };
    let Ok(total_precincts) = usize::try_from(total_precincts_u64) else {
        return false;
    };
    if precincts.len() != total_precincts {
        return false;
    }
    if !verify_private_legacy_precinct_indices(grid, precincts) {
        return false;
    }
    let Some(first) = tile_parts.first() else {
        return false;
    };
    let Ok(input) = prepare_progression_payloads(tile_parts, first.tile_index, limits) else {
        return false;
    };
    if input.all_lengths && input.declared_packets > grid.packet_count() {
        return false;
    }
    let params = ProgressionTileParameters {
        tile_parts,
        grid,
        input: &input,
        selection,
        limits,
    };
    let Ok(mut p) = progression_tile_progress_new(&params) else {
        return false;
    };
    if !run_private_legacy_tile_packets(&params, precincts, blocks, contributions_buf, &mut p) {
        return false;
    }
    if finish_progression_tile_packets(&params, &mut p).is_err() {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::progression_tile_parameters_view);
        reveal(super::progression_tile_progress_view);
        reveal(crate::codestream::tile_part_owned_view);
        let b0 = private_legacy_blocks_view(old(blocks)@);
        let prec0 = private_legacy_precincts_logical(old(precincts)@, b0, limits);
        prove_precinct_indices_ok(super::packet_grid_view(grid), prec0, 0);
        let b_final = private_legacy_blocks_view(blocks@);
        private_legacy_blocks_extends_refl(b_final);
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_precincts_layout_ok(old(precincts)@, old(blocks).len() as nat),
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
    ensures
        final(precincts).len() == old(precincts).len(),
        final(blocks).len() == old(blocks).len(),
        forall|i: int| 0 <= i < old(precincts).len() ==> {
            final(precincts)@[i].block_base == old(precincts)@[i].block_base
                && final(precincts)@[i].block_count == old(precincts)@[i].block_count
        },
        result ==> {
            let b0 = private_legacy_blocks_view(old(blocks)@);
            let b1 = private_legacy_blocks_view(final(blocks)@);
            private_legacy_precincts_layout_ok(final(precincts)@, final(blocks).len() as nat)
                && private_legacy_blocks_fields_ok(final(blocks)@)
                && private_legacy_blocks_extends(b0, b1)
                && private_legacy_blocks_valid(b1, limits)
                && (private_legacy_blocks_all_segments_ok(b1, limits) ==> {
                    let res = crate::specs::part1_progression_tile_decode_owned(
                        crate::codestream::tile_parts_owned_view(tile_parts@),
                        super::packet_grid_view(grid),
                        private_legacy_precincts_logical(old(precincts)@, b0, limits),
                        super::packet_selection_view(selection),
                        limits,
                    );
                    res.0.is_ok()
                        && res.1 == private_legacy_precincts_logical(final(precincts)@, b1, limits)
                })
        },
))]
pub(crate) fn collect_private_legacy_packets<'data>(
    tile_parts: &[TilePartPayload<'data>],
    grid: &PacketGrid,
    precincts: &mut [PrivateLegacyPrecinct],
    blocks: &mut [PrivateLegacyBlock<'data>],
    selection: Option<&[u8]>,
    limits: &ResourceLimits,
) -> bool {
    let mut contributions_buf: Vec<Option<CodeBlockContribution>> = Vec::new();
    collect_private_legacy_packets_with_buf(
        tile_parts,
        grid,
        precincts,
        blocks,
        selection,
        &mut contributions_buf,
        limits,
    )
}
