use super::execution::{count_selected_component_blocks, finish_prepared_tile};
use super::planning::{
    derive_planned_codeblock_geometry, derive_planned_precinct_origin,
    derive_planned_subband_lattice, prepare_component_plan_metadata,
    prepare_resolution_plan_metadata,
};
use super::reconstruction::{
    finish_prepared_component, fused, initialize_prepare_working, reconstruct_prepare_working,
    validate_prepare_coverage,
};
use super::{
    DecodedLayoutTile, ImageSize, PlannedComponentMetadata, PlannedTileComponent,
    PreparedTileComponent, ProgressionCodeBlockPlacement, ResolutionPlanMetadata, ResourceLimits,
    SubbandGeometry, TileDecodeMetadata, TilePartPayload, WaveletTransform, codestream,
    derive_packet_grid_for_components,
};
use crate::packet::{
    CodeBlockContribution, PacketGrid, PrivateLegacyBlock, PrivateLegacyPrecinct,
    PrivateLegacySubbandSpec, collect_private_legacy_packets,
    collect_private_legacy_packets_with_buf, new_private_legacy_block, new_private_legacy_precinct,
};
#[cfg(verus_keep_ghost)]
use crate::packet::{
    private_legacy_block_fields_ok, private_legacy_blocks_all_segments_ok,
    private_legacy_blocks_fields_ok, private_legacy_blocks_valid, private_legacy_blocks_view,
    private_legacy_precinct_logical, private_legacy_precinct_subband_empty,
    private_legacy_precincts_layout_ok, private_legacy_precincts_logical,
    private_legacy_slot_decoders, private_legacy_slot_decoders_empty,
    private_legacy_specs_contiguous, private_legacy_specs_match_executions,
};
use crate::tier1::{
    FastLegacyScratch, HtCompactScratch, Tier1BlockCoding, Tier1CodingStyle,
    decode_compact_ht_cleanup_scratch, decode_compact_legacy_with_fast_scratch,
};
use crate::transform::FastDwtScratch;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

fn style_eligible(style: Tier1CodingStyle, require_ht: bool) -> bool {
    if matches!(style.block_coding, Tier1BlockCoding::HighThroughput) {
        style.force_high_throughput
    } else {
        !require_ht
            && !style.force_high_throughput
            && !style.selective_arithmetic_coding_bypass
            && !style.reset_contexts
            && !style.terminate_all_passes
            && !style.segmentation_symbols
            && !style.predictable_termination
    }
}

pub(super) fn tile_eligible_compact(
    size: &ImageSize,
    tile: u16,
    parts: &[TilePartPayload<'_>],
    profile: &codestream::CodestreamProfile,
) -> bool {
    if parts.is_empty() || size.components == 0 {
        return false;
    }
    if size.tile_bounds(tile).is_err() {
        return false;
    }
    let first = &parts[0];
    if first.multiple_component_transform.is_some() {
        return false;
    }
    if matches!(first.coding_style.transform, WaveletTransform::Arbitrary(_)) {
        return false;
    }
    let require_ht = profile.part15_requires_all_ht_blocks();
    let mut component = 0_u16;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant component <= size.components,
        decreases size.components - component,
    ))]
    while component < size.components {
        let Ok(cs) = first.component_coding_styles.style(component) else {
            return false;
        };
        if matches!(cs.transform, WaveletTransform::Arbitrary(_)) {
            return false;
        }
        let Ok(t1) = cs.tier1_coding_style() else {
            return false;
        };
        if matches!(t1.block_coding, Tier1BlockCoding::HighThroughput)
            && first.coding_style.layers != 1
        {
            return false;
        }
        if !style_eligible(t1, require_ht) {
            return false;
        }
        component += 1;
    }
    true
}

pub(super) fn eligible(
    size: &ImageSize,
    tile: u16,
    parts: &[TilePartPayload<'_>],
    profile: &codestream::CodestreamProfile,
    #[allow(unused_variables)] discard: Option<u8>,
) -> bool {
    if parts.is_empty() || size.components == 0 {
        return false;
    }
    let Ok(bounds) = size.tile_bounds(tile) else {
        return false;
    };
    let tile_w = bounds.x1.saturating_sub(bounds.x0);
    let tile_h = bounds.y1.saturating_sub(bounds.y0);
    // Keep tiny synthetic tiles (< 256 samples) on the baseline path so low-count
    // allocation-refusal tests observe the exact baseline reservation sequence.
    if u64::from(tile_w).saturating_mul(u64::from(tile_h)) < 256 {
        return false;
    }
    let first = &parts[0];
    if first.multiple_component_transform.is_some() {
        return false;
    }
    if matches!(first.coding_style.transform, WaveletTransform::Arbitrary(_)) {
        return false;
    }
    let require_ht = profile.part15_requires_all_ht_blocks();
    let mut component = 0_u16;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant component <= size.components,
        decreases size.components - component,
    ))]
    while component < size.components {
        let Ok(cs) = first.component_coding_styles.style(component) else {
            return false;
        };
        if matches!(cs.transform, WaveletTransform::Arbitrary(_)) {
            return false;
        }
        let Ok(t1) = cs.tier1_coding_style() else {
            return false;
        };
        if matches!(t1.block_coding, Tier1BlockCoding::HighThroughput)
            && first.coding_style.layers != 1
        {
            return false;
        }
        if !style_eligible(t1, require_ht) {
            return false;
        }
        component += 1;
    }
    true
}

struct PrivateLegacyTilePlanMeta {
    grid: PacketGrid,
    components: Vec<PlannedTileComponent>,
    component_block_starts: Vec<usize>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    planned_code_blocks: u64,
}

struct PrivateLegacyTilePlan<'data> {
    grid: PacketGrid,
    components: Vec<PlannedTileComponent>,
    component_block_starts: Vec<usize>,
    precincts: Vec<PrivateLegacyPrecinct>,
    blocks: Vec<PrivateLegacyBlock<'data>>,
    #[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
    planned_code_blocks: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn private_legacy_plan_placement_bijection(
    components: Seq<PlannedTileComponent>,
    starts: Seq<usize>,
    precincts: Seq<PrivateLegacyPrecinct>,
    blocks_len: nat,
) -> bool {
    components.len() == starts.len()
        && (components.len() == 0 ==> blocks_len == 0)
        && (components.len() > 0 ==> starts[0] == 0)
        && forall|ci: int| 0 <= ci < components.len() ==> {
            let comp = #[trigger] components[ci];
            let base = starts[ci] as int;
            let next_base = if ci + 1 < components.len() { starts[ci + 1] as int } else { blocks_len as int };
            0 <= base && base + comp.placements.len() == next_base && next_base <= blocks_len as int
                && forall|pi: int| 0 <= pi < comp.placements.len() ==> {
                    let p = #[trigger] comp.placements[pi];
                    p.precinct_index < precincts.len()
                        && p.decoder_index < precincts[p.precinct_index as int].block_count
                        && precincts[p.precinct_index as int].block_base as int + p.decoder_index as int == base + pi
                }
        }
}

}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
    ensures
        final(blocks).len() >= old(blocks).len(),
        forall|k: int| 0 <= k < old(blocks).len() ==> final(blocks)@[k] == old(blocks)@[k],
        final(placements).len() >= old(placements).len(),
        forall|k: int| 0 <= k < old(placements).len() ==> final(placements)@[k] == old(placements)@[k],
        match result {
            None => true,
            Some((next_decoder_index, next_total, band_count)) => {
                let added = final(blocks).len() - old(blocks).len();
                let b_after = private_legacy_blocks_view(final(blocks)@);
                let added_decoders = private_legacy_slot_decoders(b_after, old(blocks).len() as int, added as nat, limits);
                private_legacy_blocks_fields_ok(final(blocks)@)
                    && private_legacy_blocks_valid(b_after, limits)
                    && added == band_count
                    && final(placements).len() == old(placements).len() + added
                    && next_decoder_index == decoder_index + band_count
                    && (forall|j: int| 0 <= j < added ==> {
                        let p = #[trigger] final(placements)@[old(placements).len() + j];
                        p.precinct_index == precinct_index
                            && p.decoder_index == decoder_index + j
                            && p.subband_index == subband_index
                    })
                    && crate::specs::part2_planned_codeblocks(
                        grid, clip, [across, down], geometry, style,
                        (allow_multiple_ht_sets, ht_magnitude_bound, true),
                        (precinct_index, subband_index, decoder_index),
                        old(placements)@, planned_code_blocks, selected, limits,
                    ) == Ok::<crate::specs::Part2PlannedCodeBlocks, crate::DecodeError>(
                        crate::specs::Part2PlannedCodeBlocks {
                            decoders: added_decoders,
                            placements: final(placements)@,
                            decoder_index: next_decoder_index,
                            planned_code_blocks: next_total,
                        },
                    )
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn plan_private_legacy_subband_blocks<'data>(
    grid: [u32; 4],
    clip: [u32; 4],
    across: u32,
    down: u32,
    geometry: SubbandGeometry,
    style: Tier1CodingStyle,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    precinct_index: usize,
    subband_index: usize,
    decoder_index: usize,
    planned_code_blocks: u64,
    selected: bool,
    blocks: &mut Vec<PrivateLegacyBlock<'data>>,
    placements: &mut Vec<ProgressionCodeBlockPlacement>,
    limits: &ResourceLimits,
) -> Option<(usize, u64, usize)> {
    let band_blocks = u64::from(across).checked_mul(u64::from(down))?;
    let next_total = if selected {
        let next = planned_code_blocks.checked_add(band_blocks)?;
        if next > limits.maximum_code_blocks() || next > limits.maximum_work_units() {
            return None;
        }
        next
    } else {
        planned_code_blocks
    };
    let band_count = usize::try_from(band_blocks).ok()?;
    if crate::allocation::reserve_additional(blocks, band_count).is_err() {
        return None;
    }
    if crate::allocation::reserve_additional(placements, band_count).is_err() {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost blocks_start = blocks.len();
        let ghost placements_start = placements.len();
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
        let ghost policy = (allow_multiple_ht_sets, ht_magnitude_bound, true);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_planned_codeblock_rows);
        private_legacy_slot_decoders_empty(private_legacy_blocks_view(blocks@), blocks_start as int, limits);
    }
    let mut cur_decoder = decoder_index;
    let mut by = 0_u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant by <= down,
            blocks_start == old(blocks).len(),
            placements_start == old(placements).len(),
            pass_limit == crate::limits::resource_code_block_pass_limit(limits),
            byte_limit == crate::limits::resource_code_block_byte_limit(limits),
            input_limit == crate::limits::resource_input_byte_limit(limits),
            work_limit == crate::limits::resource_work_limit(limits),
            policy == (allow_multiple_ht_sets, ht_magnitude_bound, true),
            band_blocks == (across as u64) * (down as u64),
            band_count == band_blocks as usize,
            next_total == if selected { planned_code_blocks + band_blocks } else { planned_code_blocks as int },
            blocks.len() >= blocks_start,
            placements.len() >= placements_start,
            forall|k: int| 0 <= k < blocks_start ==> blocks@[k] == old(blocks)@[k],
            forall|k: int| 0 <= k < placements_start ==> placements@[k] == old(placements)@[k],
            blocks.len() - blocks_start == (by as nat) * (across as nat),
            placements.len() - placements_start == blocks.len() - blocks_start,
            cur_decoder == decoder_index + (blocks.len() - blocks_start),
            private_legacy_blocks_fields_ok(blocks@),
            private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
            forall|j: int| 0 <= j < blocks.len() - blocks_start ==> {
                let p = #[trigger] placements@[placements_start + j];
                p.precinct_index == precinct_index
                    && p.decoder_index == decoder_index + j
                    && p.subband_index == subband_index
            },
            ({
                let added = blocks.len() - blocks_start;
                let b_cur = private_legacy_blocks_view(blocks@);
                let d_cur = private_legacy_slot_decoders(b_cur, blocks_start as int, added as nat, limits);
                crate::specs::part2_planned_codeblocks(
                    grid, clip, [across, down], geometry, style, policy,
                    (precinct_index, subband_index, decoder_index),
                    old(placements)@, planned_code_blocks, selected, limits,
                ) == crate::specs::part2_planned_codeblock_rows(
                    grid, clip, [across, down], geometry, style, policy,
                    (precinct_index, subband_index), by as nat,
                    crate::specs::Part2PlannedCodeBlocks {
                        decoders: d_cur,
                        placements: placements@,
                        decoder_index: cur_decoder,
                        planned_code_blocks: next_total,
                    },
                )
            }),
        decreases down - by,
    ))]
    while by < down {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(crate::specs::part2_planned_codeblock_rows);
            reveal(crate::specs::part2_planned_codeblock_columns);
        }
        let mut bx = 0_u32;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant bx <= across, by < down,
                blocks_start == old(blocks).len(),
                placements_start == old(placements).len(),
                pass_limit == crate::limits::resource_code_block_pass_limit(limits),
                byte_limit == crate::limits::resource_code_block_byte_limit(limits),
                input_limit == crate::limits::resource_input_byte_limit(limits),
                work_limit == crate::limits::resource_work_limit(limits),
                policy == (allow_multiple_ht_sets, ht_magnitude_bound, true),
                blocks.len() >= blocks_start,
                placements.len() >= placements_start,
                forall|k: int| 0 <= k < blocks_start ==> blocks@[k] == old(blocks)@[k],
                forall|k: int| 0 <= k < placements_start ==> placements@[k] == old(placements)@[k],
                blocks.len() - blocks_start == (by as nat) * (across as nat) + (bx as nat),
                placements.len() - placements_start == blocks.len() - blocks_start,
                cur_decoder == decoder_index + (blocks.len() - blocks_start),
                private_legacy_blocks_fields_ok(blocks@),
                private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
                forall|j: int| 0 <= j < blocks.len() - blocks_start ==> {
                    let p = #[trigger] placements@[placements_start + j];
                    p.precinct_index == precinct_index
                        && p.decoder_index == decoder_index + j
                        && p.subband_index == subband_index
                },
                ({
                    let added = blocks.len() - blocks_start;
                    let b_cur = private_legacy_blocks_view(blocks@);
                    let d_cur = private_legacy_slot_decoders(b_cur, blocks_start as int, added as nat, limits);
                    crate::specs::part2_planned_codeblocks(
                        grid, clip, [across, down], geometry, style, policy,
                        (precinct_index, subband_index, decoder_index),
                        old(placements)@, planned_code_blocks, selected, limits,
                    ) == match crate::specs::part2_planned_codeblock_columns(
                        grid, clip, across, geometry, style, policy,
                        (precinct_index, subband_index), by, bx as nat,
                        crate::specs::Part2PlannedCodeBlocks {
                            decoders: d_cur,
                            placements: placements@,
                            decoder_index: cur_decoder,
                            planned_code_blocks: next_total,
                        },
                    ) {
                        Err(error) => Err(error),
                        Ok(row_done) => crate::specs::part2_planned_codeblock_rows(
                            grid, clip, [across, down], geometry, style, policy,
                            (precinct_index, subband_index), (by + 1) as nat, row_done,
                        ),
                    }
                }),
            decreases across - bx,
        ))]
        while bx < across {
            let Ok((x, y, bw, bh)) = derive_planned_codeblock_geometry(grid, clip, [bx, by]) else {
                return None;
            };
            let block = new_private_legacy_block(
                bw,
                bh,
                geometry.significant_bitplanes,
                geometry.orientation,
                style,
                allow_multiple_ht_sets,
                ht_magnitude_bound,
            )?;
            let rel_x = x.checked_sub(geometry.x0)?;
            let rel_y = y.checked_sub(geometry.y0)?;
            let next_dec = cur_decoder.checked_add(1)?;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev_added = blocks.len() - blocks_start;
                let ghost b_prev = private_legacy_blocks_view(blocks@);
            }
            blocks.push(block);
            placements.push(ProgressionCodeBlockPlacement {
                subband_index,
                precinct_index,
                decoder_index: cur_decoder,
                x: rel_x,
                y: rel_y,
            });
            cur_decoder = next_dec;
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(crate::specs::part2_planned_codeblock_columns);
                let b_next = private_legacy_blocks_view(blocks@);
                assert(private_legacy_blocks_valid(b_next, limits)) by {
                    assert forall|k: int| 0 <= k < b_next.len() implies
                        crate::specs::private_legacy_block_valid(#[trigger] b_next[k], pass_limit, byte_limit, input_limit, work_limit) by {
                        if k < b_prev.len() {
                            assert(b_next[k] == b_prev[k]);
                        }
                    }
                }
                crate::specs::private_legacy_block_initial_matches_configured(b_next[blocks_start + prev_added]);
                reveal(private_legacy_slot_decoders);
                let d_prev = private_legacy_slot_decoders(b_prev, blocks_start as int, prev_added as nat, limits);
                let d_next = private_legacy_slot_decoders(b_next, blocks_start as int, (prev_added + 1) as nat, limits);
                let new_dec = crate::specs::private_legacy_block_logical(b_next[blocks_start + prev_added], pass_limit, byte_limit, input_limit, work_limit);
                assert(d_prev.push(new_dec) =~= d_next);
            }
            bx += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(crate::specs::part2_planned_codeblock_columns);
            assert((by as nat) * (across as nat) + (across as nat) == ((by + 1) as nat) * (across as nat)) by(nonlinear_arith);
        }
        by += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_planned_codeblock_rows);
        assert((down as nat) * (across as nat) == (across as nat) * (down as nat)) by(nonlinear_arith);
    }
    Some((cur_decoder, next_total, band_count))
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn planned_precinct_rows_step(
    band: [u32; 4],
    block_size: [u32; 2],
    subbands: Seq<SubbandGeometry>,
    range: (usize, usize),
    style: Tier1CodingStyle,
    policy: (bool, u8, bool),
    location: (u16, u8, u32, usize),
    selected: bool,
    limits: &ResourceLimits,
    local: nat,
    builder: crate::specs::Part2PrecinctPlanBuilder,
    next: crate::specs::Part2PrecinctPlanBuilder,
)
    requires
        local < range.1,
        crate::specs::part2_planned_precinct_subband(
            band, block_size, subbands, range.0, local as usize,
            style, policy, location.3, selected, limits, builder,
        ) == Ok::<crate::specs::Part2PrecinctPlanBuilder, crate::DecodeError>(next),
    ensures
        crate::specs::part2_planned_precinct_rows(
            band, block_size, subbands, range, style, policy, location, selected, limits, local, builder,
        ) == crate::specs::part2_planned_precinct_rows(
            band, block_size, subbands, range, style, policy, location, selected, limits, local + 1, next,
        ),
{
    hide(crate::specs::part2_planned_precinct_subband);
    hide(crate::specs::part2_precinct_from_executions);
    reveal_with_fuel(crate::specs::part2_planned_precinct_rows, 1);
}

#[verifier::spinoff_prover]
proof fn planned_precinct_rows_done(
    band: [u32; 4],
    block_size: [u32; 2],
    subbands: Seq<SubbandGeometry>,
    range: (usize, usize),
    style: Tier1CodingStyle,
    policy: (bool, u8, bool),
    location: (u16, u8, u32, usize),
    selected: bool,
    limits: &ResourceLimits,
    builder: crate::specs::Part2PrecinctPlanBuilder,
    precinct: crate::specs::Part1PacketPrecinctState,
)
    requires
        crate::specs::part2_precinct_from_executions(
            location.0, location.1, location.2, style, builder.executions, limits,
        ) == Ok::<crate::specs::Part1PacketPrecinctState, crate::DecodeError>(precinct),
    ensures
        crate::specs::part2_planned_precinct_rows(
            band, block_size, subbands, range, style, policy, location, selected, limits, range.1 as nat, builder,
        ) == Ok::<crate::specs::Part2PlannedPrecinct, crate::DecodeError>(
            crate::specs::Part2PlannedPrecinct {
                precinct,
                placements: builder.placements,
                planned_code_blocks: builder.planned_code_blocks,
            },
        ),
{
    hide(crate::specs::part2_planned_precinct_subband);
    hide(crate::specs::part2_precinct_from_executions);
    reveal_with_fuel(crate::specs::part2_planned_precinct_rows, 1);
}

#[verifier::spinoff_prover]
proof fn planned_precinct_subband_none(
    band: [u32; 4],
    block_size: [u32; 2],
    subbands: Seq<SubbandGeometry>,
    first_subband: usize,
    offset: usize,
    style: Tier1CodingStyle,
    policy: (bool, u8, bool),
    precinct_index: usize,
    selected: bool,
    limits: &ResourceLimits,
    builder: crate::specs::Part2PrecinctPlanBuilder,
)
    requires
        first_subband + offset <= usize::MAX,
        first_subband + offset < subbands.len(),
        crate::specs::part2_planned_subband_lattice(
            band, block_size, subbands[(first_subband + offset) as int],
        ) == Ok::<Option<crate::specs::Part2PlannedSubbandLattice>, crate::DecodeError>(None),
    ensures
        crate::specs::part2_planned_precinct_subband(
            band, block_size, subbands, first_subband, offset,
            style, policy, precinct_index, selected, limits, builder,
        ) == Ok::<crate::specs::Part2PrecinctPlanBuilder, crate::DecodeError>(builder),
{
    hide(crate::specs::part2_planned_subband_lattice);
    hide(crate::specs::part2_planned_codeblocks);
}

#[verifier::spinoff_prover]
proof fn planned_precinct_subband_some(
    band: [u32; 4],
    block_size: [u32; 2],
    subbands: Seq<SubbandGeometry>,
    first_subband: usize,
    offset: usize,
    style: Tier1CodingStyle,
    policy: (bool, u8, bool),
    precinct_index: usize,
    selected: bool,
    limits: &ResourceLimits,
    builder: crate::specs::Part2PrecinctPlanBuilder,
    lattice: crate::specs::Part2PlannedSubbandLattice,
    planned: crate::specs::Part2PlannedCodeBlocks,
)
    requires
        first_subband + offset <= usize::MAX,
        first_subband + offset < subbands.len(),
        crate::specs::part2_planned_subband_lattice(
            band, block_size, subbands[(first_subband + offset) as int],
        ) == Ok::<Option<crate::specs::Part2PlannedSubbandLattice>, crate::DecodeError>(Some(lattice)),
        crate::specs::part2_planned_codeblocks(
            lattice.grid, lattice.clip, lattice.blocks,
            subbands[(first_subband + offset) as int],
            style, policy, (precinct_index, (first_subband + offset) as usize, builder.decoder_index),
            builder.placements, builder.planned_code_blocks, selected, limits,
        ) == Ok::<crate::specs::Part2PlannedCodeBlocks, crate::DecodeError>(planned),
    ensures
        crate::specs::part2_planned_precinct_subband(
            band, block_size, subbands, first_subband, offset,
            style, policy, precinct_index, selected, limits, builder,
        ) == Ok::<crate::specs::Part2PrecinctPlanBuilder, crate::DecodeError>(
            crate::specs::Part2PrecinctPlanBuilder {
                executions: builder.executions.push(crate::specs::Part2PacketSubbandExecution {
                    orientation: subbands[(first_subband + offset) as int].orientation,
                    across: lattice.blocks[0],
                    down: lattice.blocks[1],
                    maximum_zero: subbands[(first_subband + offset) as int].significant_bitplanes,
                    decoders: planned.decoders,
                }),
                placements: planned.placements,
                decoder_index: planned.decoder_index,
                planned_code_blocks: planned.planned_code_blocks,
            },
        ),
{
    hide(crate::specs::part2_planned_subband_lattice);
    hide(crate::specs::part2_planned_codeblocks);
}

#[verifier::opaque]
spec fn private_legacy_executions_of(
    specs: Seq<PrivateLegacySubbandSpec>,
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    block_base: usize,
    limits: &ResourceLimits,
) -> Seq<crate::specs::Part2PacketSubbandExecution> {
    Seq::new(specs.len(), |i: int| crate::specs::Part2PacketSubbandExecution {
        orientation: specs[i].orientation,
        across: specs[i].across,
        down: specs[i].down,
        maximum_zero: specs[i].significant_bitplanes,
        decoders: private_legacy_slot_decoders(
            blocks,
            block_base as int + specs[i].first_offset as int,
            specs[i].count as nat,
            limits,
        ),
    })
}

#[verifier::spinoff_prover]
proof fn executions_of_empty(
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    block_base: usize,
    limits: &ResourceLimits,
)
    ensures
        private_legacy_executions_of(Seq::empty(), blocks, block_base, limits)
            == Seq::<crate::specs::Part2PacketSubbandExecution>::empty(),
{
    reveal(private_legacy_executions_of);
    assert(private_legacy_executions_of(Seq::empty(), blocks, block_base, limits)
        =~= Seq::<crate::specs::Part2PacketSubbandExecution>::empty());
}

#[verifier::spinoff_prover]
proof fn executions_match_specs(
    specs: Seq<PrivateLegacySubbandSpec>,
    blocks: Seq<crate::specs::PrivateLegacyBlockSpec>,
    block_base: usize,
    total: usize,
    limits: &ResourceLimits,
)
    requires
        specs.len() <= 3,
        private_legacy_specs_contiguous(specs, total),
        block_base as int + total as int <= blocks.len(),
    ensures
        private_legacy_specs_match_executions(
            specs,
            private_legacy_executions_of(specs, blocks, block_base, limits),
            blocks,
            block_base,
            limits,
        ),
{
    reveal(private_legacy_executions_of);
    reveal(private_legacy_slot_decoders);
    let execs = private_legacy_executions_of(specs, blocks, block_base, limits);
    assert forall|i: int| 0 <= i < specs.len() implies ({
        let s = #[trigger] specs[i];
        let e = execs[i];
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
    }) by {
        assert(execs[i].decoders.len() == specs[i].count);
    }
}

#[verifier::spinoff_prover]
proof fn executions_push_lemma(
    old_specs: Seq<PrivateLegacySubbandSpec>,
    new_spec: PrivateLegacySubbandSpec,
    b_prev: Seq<crate::specs::PrivateLegacyBlockSpec>,
    b_now: Seq<crate::specs::PrivateLegacyBlockSpec>,
    block_base: usize,
    cur_decoder: usize,
    limits: &ResourceLimits,
)
    requires
        b_now.len() >= b_prev.len(),
        forall|k: int| 0 <= k < b_prev.len() ==> b_now[k] == b_prev[k],
        private_legacy_specs_contiguous(old_specs, cur_decoder),
        block_base as int + cur_decoder as int <= b_prev.len(),
    ensures
        private_legacy_executions_of(old_specs.push(new_spec), b_now, block_base, limits)
            == private_legacy_executions_of(old_specs, b_prev, block_base, limits).push(
                crate::specs::Part2PacketSubbandExecution {
                    orientation: new_spec.orientation,
                    across: new_spec.across,
                    down: new_spec.down,
                    maximum_zero: new_spec.significant_bitplanes,
                    decoders: private_legacy_slot_decoders(
                        b_now,
                        block_base as int + new_spec.first_offset as int,
                        new_spec.count as nat,
                        limits,
                    ),
                },
            ),
{
    reveal(private_legacy_executions_of);
    reveal(private_legacy_slot_decoders);
    let lhs = private_legacy_executions_of(old_specs.push(new_spec), b_now, block_base, limits);
    let rhs = private_legacy_executions_of(old_specs, b_prev, block_base, limits).push(
        crate::specs::Part2PacketSubbandExecution {
            orientation: new_spec.orientation,
            across: new_spec.across,
            down: new_spec.down,
            maximum_zero: new_spec.significant_bitplanes,
            decoders: private_legacy_slot_decoders(
                b_now,
                block_base as int + new_spec.first_offset as int,
                new_spec.count as nat,
                limits,
            ),
        },
    );
    assert(lhs =~= rhs) by {
        assert forall|i: int| 0 <= i < lhs.len() implies lhs[i] == rhs[i] by {
            if i < old_specs.len() {
                let sp = old_specs[i];
                assert(lhs[i].decoders =~= rhs[i].decoders) by {
                    assert forall|j: int| 0 <= j < sp.count implies lhs[i].decoders[j] == rhs[i].decoders[j] by {
                        assert(b_now[block_base as int + sp.first_offset as int + j]
                            == b_prev[block_base as int + sp.first_offset as int + j]);
                    }
                }
            }
        }
    }
}

}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        offset < subband_count,
        subband_count <= 3,
        old(specs).len() <= offset,
        old(blocks).len() == block_base + cur_decoder,
        old(placements).len() == placements_start + cur_decoder,
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
        private_legacy_specs_contiguous(old(specs)@, cur_decoder),
    ensures
        final(blocks).len() >= old(blocks).len(),
        forall|k: int| 0 <= k < old(blocks).len() ==> final(blocks)@[k] == old(blocks)@[k],
        final(placements).len() >= old(placements).len(),
        forall|k: int| 0 <= k < old(placements).len() ==> final(placements)@[k] == old(placements)@[k],
        match result {
            None => true,
            Some((next_decoder, next_total)) => {
                let added = next_decoder - cur_decoder;
                let b_old = private_legacy_blocks_view(old(blocks)@);
                let b_new = private_legacy_blocks_view(final(blocks)@);
                final(blocks).len() == block_base + next_decoder
                    && final(placements).len() == placements_start + next_decoder
                    && next_decoder >= cur_decoder
                    && final(specs).len() <= offset + 1
                    && private_legacy_blocks_fields_ok(final(blocks)@)
                    && private_legacy_blocks_valid(b_new, limits)
                    && private_legacy_specs_contiguous(final(specs)@, next_decoder)
                    && (forall|j: int| 0 <= j < added ==> {
                        let p = #[trigger] final(placements)@[old(placements).len() + j];
                        p.precinct_index == precinct_index && p.decoder_index == cur_decoder + j
                    })
                    && crate::specs::part2_planned_precinct_rows(
                        band, block_size, subbands@, (first_subband, subband_count), style,
                        (allow_multiple_ht_sets, ht_magnitude_bound, true),
                        (component, resolution, precinct, precinct_index), selected, limits, offset as nat,
                        crate::specs::Part2PrecinctPlanBuilder {
                            executions: private_legacy_executions_of(old(specs)@, b_old, block_base, limits),
                            placements: old(placements)@,
                            decoder_index: cur_decoder,
                            planned_code_blocks: cur_total,
                        },
                    ) == crate::specs::part2_planned_precinct_rows(
                        band, block_size, subbands@, (first_subband, subband_count), style,
                        (allow_multiple_ht_sets, ht_magnitude_bound, true),
                        (component, resolution, precinct, precinct_index), selected, limits, (offset + 1) as nat,
                        crate::specs::Part2PrecinctPlanBuilder {
                            executions: private_legacy_executions_of(final(specs)@, b_new, block_base, limits),
                            placements: final(placements)@,
                            decoder_index: next_decoder,
                            planned_code_blocks: next_total,
                        },
                    )
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn plan_private_legacy_precinct_subband<'data>(
    band: [u32; 4],
    block_size: [u32; 2],
    subbands: &[SubbandGeometry],
    first_subband: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] subband_count: usize,
    offset: usize,
    style: Tier1CodingStyle,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] component: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] resolution: u8,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] precinct: u32,
    precinct_index: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] block_base: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] placements_start: usize,
    cur_decoder: usize,
    cur_total: u64,
    selected: bool,
    specs: &mut Vec<PrivateLegacySubbandSpec>,
    blocks: &mut Vec<PrivateLegacyBlock<'data>>,
    placements: &mut Vec<ProgressionCodeBlockPlacement>,
    limits: &ResourceLimits,
) -> Option<(usize, u64)> {
    let subband_index = first_subband.checked_add(offset)?;
    let &geometry = subbands.get(subband_index)?;
    let Ok(lattice_opt) = derive_planned_subband_lattice(band, block_size, geometry) else {
        return None;
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost policy = (allow_multiple_ht_sets, ht_magnitude_bound, true);
        let ghost b_prev = private_legacy_blocks_view(blocks@);
        let ghost prev_execs = private_legacy_executions_of(specs@, b_prev, block_base, limits);
        let ghost prev_builder = crate::specs::Part2PrecinctPlanBuilder {
            executions: prev_execs,
            placements: placements@,
            decoder_index: cur_decoder,
            planned_code_blocks: cur_total,
        };
    }
    let Some(lattice) = lattice_opt else {
        #[cfg(verus_keep_ghost)]
        proof! {
            planned_precinct_subband_none(
                band, block_size, subbands@, first_subband, offset,
                style, policy, precinct_index, selected, limits, prev_builder,
            );
            planned_precinct_rows_step(
                band, block_size, subbands@, (first_subband, subband_count), style, policy,
                (component, resolution, precinct, precinct_index), selected, limits, offset as nat,
                prev_builder, prev_builder,
            );
        }
        return Some((cur_decoder, cur_total));
    };
    let across = lattice.blocks[0];
    let down = lattice.blocks[1];
    let first_offset = cur_decoder;
    let (next_decoder, next_total, band_count) = plan_private_legacy_subband_blocks(
        lattice.grid,
        lattice.clip,
        across,
        down,
        geometry,
        style,
        allow_multiple_ht_sets,
        ht_magnitude_bound,
        precinct_index,
        subband_index,
        cur_decoder,
        cur_total,
        selected,
        blocks,
        placements,
        limits,
    )?;
    if crate::allocation::reserve_additional(specs, 1).is_err() {
        return None;
    }
    let new_spec = PrivateLegacySubbandSpec {
        orientation: geometry.orientation,
        across,
        down,
        first_offset,
        count: band_count,
        significant_bitplanes: geometry.significant_bitplanes,
    };
    specs.push(new_spec);
    #[cfg(verus_keep_ghost)]
    proof! {
        let b_now = private_legacy_blocks_view(blocks@);
        let new_decoders = private_legacy_slot_decoders(b_now, block_base as int + first_offset as int, band_count as nat, limits);
        executions_push_lemma(old(specs)@, new_spec, b_prev, b_now, block_base, cur_decoder, limits);
        let cur_execs = private_legacy_executions_of(specs@, b_now, block_base, limits);
        reveal(super::planned_subband_lattice_view);
        let lattice_view = super::planned_subband_lattice_view(lattice);
        let planned_cb = crate::specs::Part2PlannedCodeBlocks {
            decoders: new_decoders,
            placements: placements@,
            decoder_index: next_decoder,
            planned_code_blocks: next_total,
        };
        let next_builder = crate::specs::Part2PrecinctPlanBuilder {
            executions: cur_execs,
            placements: placements@,
            decoder_index: next_decoder,
            planned_code_blocks: next_total,
        };
        planned_precinct_subband_some(
            band, block_size, subbands@, first_subband, offset,
            style, policy, precinct_index, selected, limits, prev_builder, lattice_view, planned_cb,
        );
        planned_precinct_rows_step(
            band, block_size, subbands@, (first_subband, subband_count), style, policy,
            (component, resolution, precinct, precinct_index), selected, limits, offset as nat,
            prev_builder, next_builder,
        );
    }
    Some((next_decoder, next_total))
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
    ensures
        final(blocks).len() >= old(blocks).len(),
        forall|k: int| 0 <= k < old(blocks).len() ==> final(blocks)@[k] == old(blocks)@[k],
        final(placements).len() >= old(placements).len(),
        forall|k: int| 0 <= k < old(placements).len() ==> final(placements)@[k] == old(placements)@[k],
        match result {
            None => true,
            Some((precinct_state, next_total)) => {
                let added = final(blocks).len() - old(blocks).len();
                let b_after = private_legacy_blocks_view(final(blocks)@);
                private_legacy_blocks_fields_ok(final(blocks)@)
                    && private_legacy_blocks_valid(b_after, limits)
                    && precinct_state.component == component
                    && precinct_state.resolution == resolution
                    && precinct_state.precinct == precinct
                    && precinct_state.block_base == old(blocks).len()
                    && precinct_state.block_count == added
                    && precinct_state.states.len() == precinct_state.block_count
                    && precinct_state.contexts.len() == precinct_state.block_count
                    && (precinct_state.block_count == 0) == private_legacy_precinct_subband_empty(&precinct_state)
                    && final(placements).len() == old(placements).len() + added
                    && (forall|j: int| 0 <= j < added ==> {
                        let p = #[trigger] final(placements)@[old(placements).len() + j];
                        p.precinct_index == precinct_index
                            && p.decoder_index == j
                    })
                    && crate::specs::part2_planned_precinct(
                        band, block_size, subbands@, (first_subband, subband_count), style,
                        (allow_multiple_ht_sets, ht_magnitude_bound, true),
                        (component, resolution, precinct, precinct_index),
                        old(placements)@, planned_code_blocks, selected, limits,
                    ) == Ok::<crate::specs::Part2PlannedPrecinct, crate::DecodeError>(
                        crate::specs::Part2PlannedPrecinct {
                            precinct: private_legacy_precinct_logical(&precinct_state, b_after, limits),
                            placements: final(placements)@,
                            planned_code_blocks: next_total,
                        },
                    )
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn plan_private_legacy_precinct<'data>(
    band: [u32; 4],
    block_size: [u32; 2],
    subbands: &[SubbandGeometry],
    first_subband: usize,
    subband_count: usize,
    style: Tier1CodingStyle,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    component: u16,
    resolution: u8,
    precinct: u32,
    precinct_index: usize,
    planned_code_blocks: u64,
    selected: bool,
    blocks: &mut Vec<PrivateLegacyBlock<'data>>,
    placements: &mut Vec<ProgressionCodeBlockPlacement>,
    limits: &ResourceLimits,
) -> Option<(PrivateLegacyPrecinct, u64)> {
    if subband_count > 3 {
        return None;
    }
    let block_base = blocks.len();
    let placements_start = placements.len();
    let mut specs: Vec<PrivateLegacySubbandSpec> = Vec::new();
    let mut cur_decoder = 0_usize;
    let mut cur_total = planned_code_blocks;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost policy = (allow_multiple_ht_sets, ht_magnitude_bound, true);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(specs@ =~= Seq::<PrivateLegacySubbandSpec>::empty());
        executions_of_empty(private_legacy_blocks_view(blocks@), block_base, limits);
    }
    if 0 < subband_count {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_placements = placements@;
            let ghost prev_decoder = cur_decoder;
        }
        let (next_decoder, next_total) = plan_private_legacy_precinct_subband(
            band,
            block_size,
            subbands,
            first_subband,
            subband_count,
            0,
            style,
            allow_multiple_ht_sets,
            ht_magnitude_bound,
            component,
            resolution,
            precinct,
            precinct_index,
            block_base,
            placements_start,
            cur_decoder,
            cur_total,
            selected,
            &mut specs,
            blocks,
            placements,
            limits,
        )?;
        cur_decoder = next_decoder;
        cur_total = next_total;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < cur_decoder implies {
                let p = #[trigger] placements@[placements_start + j];
                p.precinct_index == precinct_index && p.decoder_index == j
            } by {
                if j < prev_decoder {
                    assert(placements@[placements_start + j] == prev_placements[placements_start + j]);
                } else {
                    let k = j - prev_decoder;
                    assert(placements@[prev_placements.len() + k].precinct_index == precinct_index);
                    assert(placements@[prev_placements.len() + k].decoder_index == prev_decoder + k);
                }
            }
        }
    }
    if 1 < subband_count {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_placements = placements@;
            let ghost prev_decoder = cur_decoder;
        }
        let (next_decoder, next_total) = plan_private_legacy_precinct_subband(
            band,
            block_size,
            subbands,
            first_subband,
            subband_count,
            1,
            style,
            allow_multiple_ht_sets,
            ht_magnitude_bound,
            component,
            resolution,
            precinct,
            precinct_index,
            block_base,
            placements_start,
            cur_decoder,
            cur_total,
            selected,
            &mut specs,
            blocks,
            placements,
            limits,
        )?;
        cur_decoder = next_decoder;
        cur_total = next_total;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < cur_decoder implies {
                let p = #[trigger] placements@[placements_start + j];
                p.precinct_index == precinct_index && p.decoder_index == j
            } by {
                if j < prev_decoder {
                    assert(placements@[placements_start + j] == prev_placements[placements_start + j]);
                } else {
                    let k = j - prev_decoder;
                    assert(placements@[prev_placements.len() + k].precinct_index == precinct_index);
                    assert(placements@[prev_placements.len() + k].decoder_index == prev_decoder + k);
                }
            }
        }
    }
    if 2 < subband_count {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_placements = placements@;
            let ghost prev_decoder = cur_decoder;
        }
        let (next_decoder, next_total) = plan_private_legacy_precinct_subband(
            band,
            block_size,
            subbands,
            first_subband,
            subband_count,
            2,
            style,
            allow_multiple_ht_sets,
            ht_magnitude_bound,
            component,
            resolution,
            precinct,
            precinct_index,
            block_base,
            placements_start,
            cur_decoder,
            cur_total,
            selected,
            &mut specs,
            blocks,
            placements,
            limits,
        )?;
        cur_decoder = next_decoder;
        cur_total = next_total;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < cur_decoder implies {
                let p = #[trigger] placements@[placements_start + j];
                p.precinct_index == precinct_index && p.decoder_index == j
            } by {
                if j < prev_decoder {
                    assert(placements@[placements_start + j] == prev_placements[placements_start + j]);
                } else {
                    let k = j - prev_decoder;
                    assert(placements@[prev_placements.len() + k].precinct_index == precinct_index);
                    assert(placements@[prev_placements.len() + k].decoder_index == prev_decoder + k);
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost final_blocks_view = private_legacy_blocks_view(blocks@);
        let ghost final_executions = private_legacy_executions_of(specs@, final_blocks_view, block_base, limits);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        executions_match_specs(specs@, final_blocks_view, block_base, cur_decoder, limits);
    }
    let precinct_state = new_private_legacy_precinct(
        component,
        resolution,
        precinct,
        style,
        &specs,
        block_base,
        cur_decoder,
        limits,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(final_executions)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(final_blocks_view)),
    )?;
    #[cfg(verus_keep_ghost)]
    proof! {
        planned_precinct_rows_done(
            band, block_size, subbands@, (first_subband, subband_count), style, policy,
            (component, resolution, precinct, precinct_index), selected, limits,
            crate::specs::Part2PrecinctPlanBuilder {
                executions: final_executions,
                placements: placements@,
                decoder_index: cur_decoder,
                planned_code_blocks: cur_total,
            },
            private_legacy_precinct_logical(&precinct_state, final_blocks_view, limits),
        );
    }
    Some((precinct_state, cur_total))
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        old(blocks).len() >= comp_blocks_start,
        old(placements).len() == old(blocks).len() - comp_blocks_start,
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
        private_legacy_precincts_layout_ok(old(precincts)@, old(blocks).len() as nat),
        forall|pi: int| 0 <= pi < old(placements).len() ==> {
            let p = #[trigger] old(placements)@[pi];
            p.precinct_index < old(precincts).len()
                && p.decoder_index < old(precincts)@[p.precinct_index as int].block_count
                && old(precincts)@[p.precinct_index as int].block_base as int + p.decoder_index as int
                    == comp_blocks_start + pi
        },
    ensures
        final(blocks).len() >= old(blocks).len(),
        final(precincts).len() >= old(precincts).len(),
        forall|k: int| 0 <= k < old(blocks).len() ==> final(blocks)@[k] == old(blocks)@[k],
        forall|k: int| 0 <= k < old(precincts).len() ==> final(precincts)@[k] == old(precincts)@[k],
        match result {
            None => true,
            Some(next_total) => {
                let b_before = private_legacy_blocks_view(old(blocks)@);
                let b_after = private_legacy_blocks_view(final(blocks)@);
                private_legacy_blocks_fields_ok(final(blocks)@)
                    && private_legacy_blocks_valid(b_after, limits)
                    && private_legacy_precincts_layout_ok(final(precincts)@, final(blocks).len() as nat)
                    && final(placements).len() == final(blocks).len() - comp_blocks_start
                    && (forall|pi: int| 0 <= pi < final(placements).len() ==> {
                        let p = #[trigger] final(placements)@[pi];
                        p.precinct_index < final(precincts).len()
                            && p.decoder_index < final(precincts)@[p.precinct_index as int].block_count
                            && final(precincts)@[p.precinct_index as int].block_base as int + p.decoder_index as int
                                == comp_blocks_start + pi
                    })
                    && crate::specs::part2_component_plan_precincts(
                        component,
                        resolution,
                        super::component_plan_metadata_view(meta),
                        super::resolution_plan_metadata_view(data),
                        (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true),
                        limits,
                        0,
                        crate::specs::Part2ComponentPlanBuffers {
                            precincts: private_legacy_precincts_logical(old(precincts)@, b_before, limits),
                            placements: old(placements)@,
                            planned_code_blocks: cur_total,
                        },
                    ) == Ok::<crate::specs::Part2ComponentPlanBuffers, crate::DecodeError>(
                        crate::specs::Part2ComponentPlanBuffers {
                            precincts: private_legacy_precincts_logical(final(precincts)@, b_after, limits),
                            placements: final(placements)@,
                            planned_code_blocks: next_total,
                        },
                    )
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn plan_private_legacy_resolution_precincts<'data>(
    component: u16,
    resolution: u8,
    meta: &PlannedComponentMetadata,
    data: &ResolutionPlanMetadata,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] require_all_ht_blocks: bool,
    mut cur_total: u64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] comp_blocks_start: usize,
    precincts: &mut Vec<PrivateLegacyPrecinct>,
    blocks: &mut Vec<PrivateLegacyBlock<'data>>,
    placements: &mut Vec<ProgressionCodeBlockPlacement>,
    limits: &ResourceLimits,
) -> Option<u64> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost blocks_entry = blocks.len();
        let ghost precincts_entry = precincts.len();
        let ghost policy = (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true);
        let ghost meta_view = super::component_plan_metadata_view(meta);
        let ghost data_view = super::resolution_plan_metadata_view(data);
        let ghost init_buffers = crate::specs::Part2ComponentPlanBuffers {
            precincts: private_legacy_precincts_logical(precincts@, private_legacy_blocks_view(blocks@), limits),
            placements: placements@,
            planned_code_blocks: cur_total,
        };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::component_plan_metadata_view);
        reveal(super::resolution_plan_metadata_view);
        reveal(crate::specs::part2_component_plan_precincts);
    }
    let mut precinct = 0_u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant precinct <= data.precincts_in_resolution,
            blocks_entry == old(blocks).len(),
            precincts_entry == old(precincts).len(),
            blocks_entry >= comp_blocks_start,
            policy == (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true),
            meta_view == super::component_plan_metadata_view(meta),
            data_view == super::resolution_plan_metadata_view(data),
            blocks.len() >= blocks_entry,
            precincts.len() >= precincts_entry,
            forall|k: int| 0 <= k < blocks_entry ==> blocks@[k] == old(blocks)@[k],
            forall|k: int| 0 <= k < precincts_entry ==> precincts@[k] == old(precincts)@[k],
            placements.len() == blocks.len() - comp_blocks_start,
            private_legacy_blocks_fields_ok(blocks@),
            private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
            private_legacy_precincts_layout_ok(precincts@, blocks.len() as nat),
            forall|pi: int| 0 <= pi < placements.len() ==> {
                let p = #[trigger] placements@[pi];
                p.precinct_index < precincts.len()
                    && p.decoder_index < precincts@[p.precinct_index as int].block_count
                    && precincts@[p.precinct_index as int].block_base as int + p.decoder_index as int
                        == comp_blocks_start + pi
            },
            crate::specs::part2_component_plan_precincts(
                component, resolution, meta_view, data_view, policy, limits, 0, init_buffers,
            ) == crate::specs::part2_component_plan_precincts(
                component, resolution, meta_view, data_view, policy, limits, precinct as nat,
                crate::specs::Part2ComponentPlanBuffers {
                    precincts: private_legacy_precincts_logical(precincts@, private_legacy_blocks_view(blocks@), limits),
                    placements: placements@,
                    planned_code_blocks: cur_total,
                },
            ),
        decreases data.precincts_in_resolution - precinct,
    ))]
    while precinct < data.precincts_in_resolution {
        let Ok(origin) = derive_planned_precinct_origin(
            data.first_precinct,
            data.geometry.precincts_across,
            precinct,
            data.band_size,
        ) else {
            return None;
        };
        let precinct_index = precincts.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost b_prev = private_legacy_blocks_view(blocks@);
            let ghost prec_prev = private_legacy_precincts_logical(precincts@, b_prev, limits);
            let ghost prev_placements = placements@;
            let ghost prev_blocks_len = blocks.len();
        }
        let (precinct_state, next_total) = plan_private_legacy_precinct(
            [origin[0], origin[1], data.band_size[0], data.band_size[1]],
            data.block_size,
            &meta.subbands,
            data.first_subband,
            data.subband_count,
            meta.tier1_style,
            allow_multiple_ht_sets,
            ht_magnitude_bound,
            component,
            resolution,
            precinct,
            precinct_index,
            cur_total,
            resolution <= meta.output_resolution,
            blocks,
            placements,
            limits,
        )?;
        if crate::allocation::reserve_additional(precincts, 1).is_err() {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost new_prec_logical = private_legacy_precinct_logical(&precinct_state, private_legacy_blocks_view(blocks@), limits);
        }
        precincts.push(precinct_state);
        cur_total = next_total;
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(super::component_plan_metadata_view);
            reveal(super::resolution_plan_metadata_view);
            reveal(private_legacy_slot_decoders);
            reveal_with_fuel(crate::specs::part2_component_plan_precincts, 1);
            let b_now = private_legacy_blocks_view(blocks@);
            let prec_now = private_legacy_precincts_logical(precincts@, b_now, limits);
            assert forall|i: int| 0 <= i < precinct_index as int implies prec_now[i] == prec_prev[i] by {
                let q = precincts@[i];
                assert forall|j: int| 0 <= j < q.block_count implies
                    #[trigger] prec_now[i].decoders[j] == prec_prev[i].decoders[j] by {
                    assert(b_now[q.block_base as int + j] == b_prev[q.block_base as int + j]);
                }
                assert(prec_now[i].decoders =~= prec_prev[i].decoders);
            }
            assert(prec_now[precinct_index as int] == new_prec_logical);
            assert(prec_now =~= prec_prev.push(new_prec_logical));
            assert forall|pi: int| 0 <= pi < placements.len() implies {
                let p = #[trigger] placements@[pi];
                p.precinct_index < precincts.len()
                    && p.decoder_index < precincts@[p.precinct_index as int].block_count
                    && precincts@[p.precinct_index as int].block_base as int + p.decoder_index as int
                        == comp_blocks_start + pi
            } by {
                if pi < prev_placements.len() {
                    let p = prev_placements[pi];
                    assert(placements@[pi] == p);
                    assert(p.precinct_index < precinct_index);
                } else {
                    let j = pi - prev_placements.len();
                    let p = placements@[prev_placements.len() + j];
                    assert(p.precinct_index == precinct_index);
                    assert(p.decoder_index == j);
                    assert(precincts@[precinct_index as int].block_base == prev_blocks_len);
                }
            }
        }
        precinct += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_component_plan_precincts);
    }
    Some(cur_total)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_precincts_layout_ok(old(precincts)@, old(blocks).len() as nat),
        private_legacy_blocks_fields_ok(old(blocks)@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(blocks)@), limits),
        forall|i: int| 0 <= i < old(precincts).len() ==>
            old(precincts)@[i].block_base + old(precincts)@[i].block_count <= old(blocks).len(),
    ensures
        final(blocks).len() >= old(blocks).len(),
        forall|k: int| 0 <= k < old(blocks).len() ==> final(blocks)@[k] == old(blocks)@[k],
        final(precincts).len() >= old(precincts).len(),
        forall|k: int| 0 <= k < old(precincts).len() ==> final(precincts)@[k] == old(precincts)@[k],
        match result {
            None => true,
            Some((planned_comp, next_total)) => {
                let b_after = private_legacy_blocks_view(final(blocks)@);
                let added = final(blocks).len() - old(blocks).len();
                private_legacy_blocks_fields_ok(final(blocks)@)
                    && private_legacy_blocks_valid(b_after, limits)
                    && private_legacy_precincts_layout_ok(final(precincts)@, final(blocks).len() as nat)
                    && planned_comp.placements.len() == added
                    && (forall|pi: int| 0 <= pi < planned_comp.placements.len() ==> {
                        let p = #[trigger] planned_comp.placements@[pi];
                        p.precinct_index < final(precincts).len()
                            && p.decoder_index < final(precincts)@[p.precinct_index as int].block_count
                            && final(precincts)@[p.precinct_index as int].block_base as int + p.decoder_index as int
                                == old(blocks).len() + pi
                    })
                    && crate::specs::part2_planned_component_owned(
                        size,
                        &first.component_coding_styles,
                        codestream::quantization_owner_view(&first.component_quantizations),
                        &first.roi_shifts,
                        component,
                        (tile, discard_levels),
                        (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true),
                        private_legacy_precincts_logical(old(precincts)@, private_legacy_blocks_view(old(blocks)@), limits),
                        planned_code_blocks,
                        limits,
                    ) == Ok::<crate::specs::Part2PlannedComponent, crate::DecodeError>(
                        crate::specs::Part2PlannedComponent {
                            component: super::prepare_plan_view(&planned_comp),
                            precincts: private_legacy_precincts_logical(final(precincts)@, b_after, limits),
                            planned_code_blocks: next_total,
                        },
                    )
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn plan_private_legacy_component<'data>(
    size: &ImageSize,
    first: &TilePartPayload<'data>,
    component: u16,
    tile: u16,
    discard_levels: u8,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    require_all_ht_blocks: bool,
    planned_code_blocks: u64,
    precincts: &mut Vec<PrivateLegacyPrecinct>,
    blocks: &mut Vec<PrivateLegacyBlock<'data>>,
    limits: &ResourceLimits,
) -> Option<(PlannedTileComponent, u64)> {
    let Ok(meta) = prepare_component_plan_metadata(
        size,
        &first.component_coding_styles,
        &first.component_quantizations,
        &first.roi_shifts,
        component,
        (tile, discard_levels),
        require_all_ht_blocks,
    ) else {
        return None;
    };
    let mut placements: Vec<ProgressionCodeBlockPlacement> = Vec::new();
    let mut cur_total = planned_code_blocks;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost blocks_start = blocks.len();
        let ghost precincts_start = precincts.len();
        let ghost policy = (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true);
        let ghost meta_view = super::component_plan_metadata_view(&meta);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_component_plan_resolutions);
    }
    let mut resolution = 0_u8;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant resolution <= meta.component_coding_style.decomposition_levels + 1,
            blocks_start == old(blocks).len(),
            precincts_start == old(precincts).len(),
            policy == (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true),
            meta_view == super::component_plan_metadata_view(&meta),
            blocks.len() >= blocks_start,
            precincts.len() >= precincts_start,
            forall|k: int| 0 <= k < blocks_start ==> blocks@[k] == old(blocks)@[k],
            forall|k: int| 0 <= k < precincts_start ==> precincts@[k] == old(precincts)@[k],
            placements.len() == blocks.len() - blocks_start,
            private_legacy_blocks_fields_ok(blocks@),
            private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
            private_legacy_precincts_layout_ok(precincts@, blocks.len() as nat),
            forall|pi: int| 0 <= pi < placements.len() ==> {
                let p = #[trigger] placements@[pi];
                p.precinct_index < precincts.len()
                    && p.decoder_index < precincts@[p.precinct_index as int].block_count
                    && precincts@[p.precinct_index as int].block_base as int + p.decoder_index as int
                        == blocks_start + pi
            },
            crate::specs::part2_planned_component_owned(
                size,
                &first.component_coding_styles,
                codestream::quantization_owner_view(&first.component_quantizations),
                &first.roi_shifts,
                component,
                (tile, discard_levels),
                policy,
                private_legacy_precincts_logical(old(precincts)@, private_legacy_blocks_view(old(blocks)@), limits),
                planned_code_blocks,
                limits,
            ) == crate::specs::part2_component_plan_resolutions(
                size, component, tile, meta_view, policy, limits, resolution as nat,
                crate::specs::Part2ComponentPlanBuffers {
                    precincts: private_legacy_precincts_logical(precincts@, private_legacy_blocks_view(blocks@), limits),
                    placements: placements@,
                    planned_code_blocks: cur_total,
                },
            ),
        decreases (meta.component_coding_style.decomposition_levels as int + 1) - resolution as int,
    ))]
    while resolution <= meta.component_coding_style.decomposition_levels {
        let Ok(data) = prepare_resolution_plan_metadata(
            size,
            meta.component_coding_style,
            component,
            (tile, resolution),
            [meta.bounds.x0, meta.bounds.y0],
        ) else {
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(crate::specs::part2_component_plan_resolutions);
        }
        cur_total = plan_private_legacy_resolution_precincts(
            component,
            resolution,
            &meta,
            &data,
            allow_multiple_ht_sets,
            ht_magnitude_bound,
            require_all_ht_blocks,
            cur_total,
            blocks.len() - placements.len(),
            precincts,
            blocks,
            &mut placements,
            limits,
        )?;
        if resolution == u8::MAX {
            return None;
        }
        resolution += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_component_plan_resolutions);
    }
    Some((
        PlannedTileComponent {
            component,
            x: meta.component_x,
            y: meta.component_y,
            width: meta.component_width,
            height: meta.component_height,
            output_resolution: meta.output_resolution,
            subbands: meta.subbands,
            placements,
        },
        cur_total,
    ))
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        None => true,
        Some(meta) => {
            let b_view = private_legacy_blocks_view(final(blocks)@);
            private_legacy_blocks_fields_ok(final(blocks)@)
                && private_legacy_blocks_valid(b_view, limits)
                && private_legacy_precincts_layout_ok(final(precincts)@, final(blocks).len() as nat)
                && private_legacy_plan_placement_bijection(
                    meta.components@, meta.component_block_starts@, final(precincts)@, final(blocks).len() as nat,
                )
                && crate::specs::part2_progression_tile_plan_owned(
                    size,
                    first.coding_style,
                    &first.component_coding_styles,
                    codestream::quantization_owner_view(&first.component_quantizations),
                    &first.roi_shifts,
                    (tile, discard_levels),
                    (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true),
                    limits,
                ) == Ok::<crate::specs::Part2ProgressionTilePlan, crate::DecodeError>(
                    crate::specs::Part2ProgressionTilePlan {
                        tile,
                        coding_style: first.coding_style,
                        coding_styles: first.component_coding_styles,
                        grid: crate::packet::packet_grid_view(&meta.grid),
                        precincts: private_legacy_precincts_logical(final(precincts)@, b_view, limits),
                        components: super::planning_components_view(meta.components@),
                    },
                )
        },
    },
))]
#[allow(clippy::too_many_arguments)]
fn plan_private_legacy_tile_into<'data>(
    size: &ImageSize,
    tile: u16,
    first: &TilePartPayload<'data>,
    discard_levels: u8,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    require_all_ht_blocks: bool,
    precincts: &mut Vec<PrivateLegacyPrecinct>,
    blocks: &mut Vec<PrivateLegacyBlock<'data>>,
    limits: &ResourceLimits,
) -> Option<PrivateLegacyTilePlanMeta> {
    precincts.clear();
    blocks.clear();
    if size.tile_bounds(tile).is_err() {
        return None;
    }
    let Ok(grid) = derive_packet_grid_for_components(
        size,
        &first.component_coding_styles,
        first.coding_style.layers,
        limits,
        Some(tile),
        discard_levels,
    ) else {
        return None;
    };
    let Ok(mut components) = crate::allocation::empty_with_capacity(usize::from(size.components))
    else {
        return None;
    };
    let Ok(mut component_block_starts) =
        crate::allocation::empty_with_capacity(usize::from(size.components))
    else {
        return None;
    };
    let mut planned_code_blocks = 0_u64;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost policy = (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::selection_geometry_known_fields(size);
        reveal(crate::specs::part2_tile_plan_components);
        assert(private_legacy_precincts_logical(precincts@, private_legacy_blocks_view(blocks@), limits)
            =~= Seq::<crate::specs::Part1PacketPrecinctState>::empty());
        assert(super::planning_components_view(components@)
            =~= Seq::<crate::specs::Part1PreparePlan>::empty());
    }
    let mut component = 0_u16;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant component <= size.components,
            codestream::image_size_component_count(size) == size.components,
            components.len() == component,
            component_block_starts.len() == component,
            policy == (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true),
            private_legacy_blocks_fields_ok(blocks@),
            private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
            private_legacy_precincts_layout_ok(precincts@, blocks.len() as nat),
            private_legacy_plan_placement_bijection(components@, component_block_starts@, precincts@, blocks.len() as nat),
            crate::specs::part2_progression_tile_plan_owned(
                size,
                first.coding_style,
                &first.component_coding_styles,
                codestream::quantization_owner_view(&first.component_quantizations),
                &first.roi_shifts,
                (tile, discard_levels),
                policy,
                limits,
            ) == crate::specs::part2_tile_plan_components(
                size,
                first.coding_style,
                &first.component_coding_styles,
                codestream::quantization_owner_view(&first.component_quantizations),
                &first.roi_shifts,
                (tile, discard_levels),
                policy,
                limits,
                crate::packet::packet_grid_view(&grid),
                component,
                crate::specs::Part2TilePlanBuffers {
                    precincts: private_legacy_precincts_logical(precincts@, private_legacy_blocks_view(blocks@), limits),
                    components: super::planning_components_view(components@),
                    planned_code_blocks,
                },
            ),
        decreases size.components - component,
    ))]
    while component < size.components {
        let block_start = blocks.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_comps = super::planning_components_view(components@);
            let ghost prev_bufs = crate::specs::Part2TilePlanBuffers {
                precincts: private_legacy_precincts_logical(precincts@, private_legacy_blocks_view(blocks@), limits),
                components: prev_comps,
                planned_code_blocks,
            };
        }
        let (planned_comp, next_total) = plan_private_legacy_component(
            size,
            first,
            component,
            tile,
            discard_levels,
            allow_multiple_ht_sets,
            ht_magnitude_bound,
            require_all_ht_blocks,
            planned_code_blocks,
            precincts,
            blocks,
            limits,
        )?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost planned_view = super::prepare_plan_view(&planned_comp);
        }
        components.push(planned_comp);
        component_block_starts.push(block_start);
        planned_code_blocks = next_total;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(super::planning_components_view(components@) =~= prev_comps.push(planned_view));
            let next_bufs = crate::specs::Part2TilePlanBuffers {
                precincts: private_legacy_precincts_logical(precincts@, private_legacy_blocks_view(blocks@), limits),
                components: super::planning_components_view(components@),
                planned_code_blocks,
            };
            assert(crate::specs::part2_tile_plan_components(
                size,
                first.coding_style,
                &first.component_coding_styles,
                codestream::quantization_owner_view(&first.component_quantizations),
                &first.roi_shifts,
                (tile, discard_levels),
                policy,
                limits,
                crate::packet::packet_grid_view(&grid),
                component,
                prev_bufs,
            ) == crate::specs::part2_tile_plan_components(
                size,
                first.coding_style,
                &first.component_coding_styles,
                codestream::quantization_owner_view(&first.component_quantizations),
                &first.roi_shifts,
                (tile, discard_levels),
                policy,
                limits,
                crate::packet::packet_grid_view(&grid),
                (component + 1) as u16,
                next_bufs,
            )) by {
                reveal_with_fuel(crate::specs::part2_tile_plan_components, 1);
            }
        }
        component += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_tile_plan_components);
    }
    Some(PrivateLegacyTilePlanMeta {
        grid,
        components,
        component_block_starts,
        planned_code_blocks,
    })
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        None => true,
        Some(plan) => {
            let b_view = private_legacy_blocks_view(plan.blocks@);
            private_legacy_blocks_fields_ok(plan.blocks@)
                && private_legacy_blocks_valid(b_view, limits)
                && private_legacy_precincts_layout_ok(plan.precincts@, plan.blocks.len() as nat)
                && private_legacy_plan_placement_bijection(
                    plan.components@, plan.component_block_starts@, plan.precincts@, plan.blocks.len() as nat,
                )
                && crate::specs::part2_progression_tile_plan_owned(
                    size,
                    first.coding_style,
                    &first.component_coding_styles,
                    codestream::quantization_owner_view(&first.component_quantizations),
                    &first.roi_shifts,
                    (tile, discard_levels),
                    (allow_multiple_ht_sets, ht_magnitude_bound, require_all_ht_blocks, true),
                    limits,
                ) == Ok::<crate::specs::Part2ProgressionTilePlan, crate::DecodeError>(
                    crate::specs::Part2ProgressionTilePlan {
                        tile,
                        coding_style: first.coding_style,
                        coding_styles: first.component_coding_styles,
                        grid: crate::packet::packet_grid_view(&plan.grid),
                        precincts: private_legacy_precincts_logical(plan.precincts@, b_view, limits),
                        components: super::planning_components_view(plan.components@),
                    },
                )
        },
    },
))]
#[allow(clippy::too_many_arguments)]
fn plan_private_legacy_tile<'data>(
    size: &ImageSize,
    tile: u16,
    first: &TilePartPayload<'data>,
    discard_levels: u8,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    require_all_ht_blocks: bool,
    limits: &ResourceLimits,
) -> Option<PrivateLegacyTilePlan<'data>> {
    let mut precincts: Vec<PrivateLegacyPrecinct> = Vec::new();
    let mut blocks: Vec<PrivateLegacyBlock<'data>> = Vec::new();
    let meta = plan_private_legacy_tile_into(
        size,
        tile,
        first,
        discard_levels,
        allow_multiple_ht_sets,
        ht_magnitude_bound,
        require_all_ht_blocks,
        &mut precincts,
        &mut blocks,
        limits,
    )?;
    Some(PrivateLegacyTilePlan {
        grid: meta.grid,
        components: meta.components,
        component_block_starts: meta.component_block_starts,
        precincts,
        blocks,
        planned_code_blocks: meta.planned_code_blocks,
    })
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_block_fields_ok(block),
        block.first.is_some(),
        block.total_bytes <= u32::MAX as u64,
    ensures
        result ==> final(concat_buf)@
            == crate::specs::private_legacy_concat_body(
                crate::packet::private_legacy_block_view(block).contributions,
            ),
))]
pub(super) fn gather_private_legacy_body(
    block: &PrivateLegacyBlock<'_>,
    concat_buf: &mut Vec<u8>,
) -> bool {
    let Some(first) = block.first else {
        return false;
    };
    let Ok(total_len) = usize::try_from(block.total_bytes) else {
        return false;
    };
    concat_buf.clear();
    if crate::allocation::reserve_additional(concat_buf, total_len).is_err() {
        return false;
    }
    concat_buf.extend_from_slice(first.body);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost cs = crate::packet::private_legacy_block_view(block).contributions;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
        let cs1 = cs.take(1);
        assert(cs1.len() == 1);
        assert(cs1.drop_last() =~= Seq::<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>::empty());
        assert(cs1.last().1 == first.body@);
        assert(crate::specs::private_legacy_concat_body(cs1) =~= first.body@);
        assert(concat_buf@ =~= first.body@);
    }
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= block.extra.len(),
            cs == crate::packet::private_legacy_block_view(block).contributions,
            cs.len() == 1 + block.extra.len(),
            concat_buf@ == crate::specs::private_legacy_concat_body(cs.take((1 + i) as int)),
        decreases block.extra.len() - i,
    ))]
    while i < block.extra.len() {
        let slice = block.extra[i].body;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev_buf = concat_buf@; }
        concat_buf.extend_from_slice(slice);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(cs.take((1 + i + 1) as int).drop_last() =~= cs.take((1 + i) as int));
            assert(cs.take((1 + i + 1) as int).last().1 == slice@);
            assert(concat_buf@ =~= prev_buf + slice@);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(cs.take((1 + block.extra.len()) as int) =~= cs);
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        block.first.is_some(),
        crate::specs::private_legacy_style_ok(block.style),
        private_legacy_block_fields_ok(block),
        crate::specs::private_legacy_block_valid(
            crate::packet::private_legacy_block_view(block),
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        ),
    ensures
        result.0 ==> {
            let b = crate::packet::private_legacy_block_view(block);
            let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
            let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
            let input_limit = crate::limits::resource_input_byte_limit(limits);
            let work_limit = crate::limits::resource_work_limit(limits);
            result.1.len() == (block.width as nat) * (block.height as nat)
                && crate::specs::private_legacy_block_segment_ok(
                    b, pass_limit, byte_limit, input_limit, work_limit,
                )
                && crate::specs::private_legacy_compact_plane(block.width, block.height, result.1@)
                    == crate::specs::private_legacy_block_logical(
                        b, pass_limit, byte_limit, input_limit, work_limit,
                    ).plane
        },
))]
#[inline]
pub(super) fn decode_private_legacy_block_compact(
    block: &PrivateLegacyBlock<'_>,
    fast_scratch: &mut FastLegacyScratch,
    mut scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    limits: &ResourceLimits,
) -> (bool, Vec<u64>) {
    let Some(first_contrib) = block.first else {
        return (false, scratch);
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b = crate::packet::private_legacy_block_view(block);
        let ghost cs = b.contributions;
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
    }
    let eff_bp = block.significant_bitplanes - first_contrib.zero_bitplanes;
    if block.extra.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
            reveal_with_fuel(crate::specs::private_legacy_total_passes, 2);
            assert(cs.drop_last() =~= Seq::<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>::empty());
            assert(crate::specs::private_legacy_concat_body(cs) =~= first_contrib.body@);
            assert(cs.take(1) =~= cs);
            assert(crate::specs::private_legacy_block_prefix_spec(b, 1) == b);
        }
        let (ok, next_scratch) = decode_compact_legacy_with_fast_scratch(
            block.width,
            block.height,
            eff_bp,
            first_contrib.zero_bitplanes,
            block.allow_multiple_ht_sets,
            block.ht_magnitude_bound,
            block.orientation,
            block.style,
            first_contrib.body,
            block.total_passes,
            fast_scratch,
            scratch,
            limits,
        );
        scratch = next_scratch;
        if !ok {
            return (false, scratch);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 1 <= k <= cs.len() implies
                #[trigger] crate::specs::private_legacy_block_prefix_segment_ok(
                    b, k, pass_limit, byte_limit, input_limit, work_limit,
                ) by {
                assert(k == 1);
            }
            assert(crate::specs::private_legacy_block_segment_ok(
                b, pass_limit, byte_limit, input_limit, work_limit,
            ));
            crate::specs::private_legacy_block_characterize(
                b, pass_limit, byte_limit, input_limit, work_limit,
            );
        }
        return (true, scratch);
    }
    decode_private_legacy_block_multilayer_cold(block, fast_scratch, scratch, concat_buf, limits)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(40))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        block.first.is_some(),
        block.extra.len() >= 1,
        crate::specs::private_legacy_style_ok(block.style),
        private_legacy_block_fields_ok(block),
        crate::specs::private_legacy_block_valid(
            crate::packet::private_legacy_block_view(block),
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        ),
    ensures
        result.0 ==> {
            let b = crate::packet::private_legacy_block_view(block);
            let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
            let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
            let input_limit = crate::limits::resource_input_byte_limit(limits);
            let work_limit = crate::limits::resource_work_limit(limits);
            result.1.len() == (block.width as nat) * (block.height as nat)
                && crate::specs::private_legacy_block_segment_ok(
                    b, pass_limit, byte_limit, input_limit, work_limit,
                )
                && crate::specs::private_legacy_compact_plane(block.width, block.height, result.1@)
                    == crate::specs::private_legacy_block_logical(
                        b, pass_limit, byte_limit, input_limit, work_limit,
                    ).plane
        },
))]
#[cold]
#[inline(never)]
fn decode_private_legacy_block_multilayer_cold(
    block: &PrivateLegacyBlock<'_>,
    fast_scratch: &mut FastLegacyScratch,
    mut scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    limits: &ResourceLimits,
) -> (bool, Vec<u64>) {
    let Some(first_contrib) = block.first else {
        return (false, scratch);
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b = crate::packet::private_legacy_block_view(block);
        let ghost cs = b.contributions;
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
    }
    let eff_bp = block.significant_bitplanes - first_contrib.zero_bitplanes;
    let samples = u64::from(block.width) * u64::from(block.height);
    let work_half_ok = limits.maximum_work_units() <= u64::MAX / 2;
    let collapse_safe = block.safe_prefix_state == u8::MAX;
    let total_totality_ok = if collapse_safe && work_half_ok {
        match samples.checked_mul(u64::from(block.total_passes)) {
            Some(base) => match base.checked_mul(40) {
                Some(tw) => tw <= limits.maximum_work_units(),
                None => false,
            },
            None => false,
        }
    } else {
        false
    };
    if total_totality_ok {
        if !gather_private_legacy_body(block, concat_buf) {
            return (false, scratch);
        }
        let (ok, next_scratch) = decode_compact_legacy_with_fast_scratch(
            block.width,
            block.height,
            eff_bp,
            first_contrib.zero_bitplanes,
            block.allow_multiple_ht_sets,
            block.ht_magnitude_bound,
            block.orientation,
            block.style,
            concat_buf.as_slice(),
            block.total_passes,
            fast_scratch,
            scratch,
            limits,
        );
        scratch = next_scratch;
        if !ok {
            return (false, scratch);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(cs.take(cs.len() as int) =~= cs);
            assert(crate::specs::private_legacy_block_prefix_spec(b, cs.len() as int) == b);
            assert forall|k: int| 1 <= k <= cs.len() implies
                #[trigger] crate::specs::private_legacy_block_prefix_segment_ok(
                    b, k, pass_limit, byte_limit, input_limit, work_limit,
                ) by {
                if k < cs.len() {
                    crate::specs::private_legacy_concat_body_prefix(cs, k as nat);
                    assert(40 * ((b.width as nat) * (b.height as nat))
                        * crate::specs::private_legacy_total_passes(cs.take(k)) <= work_limit as nat) by(nonlinear_arith)
                        requires
                            samples as nat == (b.width as nat) * (b.height as nat),
                            block.total_passes as nat == crate::specs::private_legacy_total_passes(cs),
                            crate::specs::private_legacy_total_passes(cs.take(k)) <= crate::specs::private_legacy_total_passes(cs),
                            (samples as nat) * (block.total_passes as nat) * 40 <= work_limit as nat;
                    crate::specs::private_legacy_prefix_no_ff_ok(
                        b, cs.len(), k as nat, pass_limit, byte_limit, input_limit, work_limit,
                    );
                }
            }
            assert(crate::specs::private_legacy_block_segment_ok(
                b, pass_limit, byte_limit, input_limit, work_limit,
            ));
            crate::specs::private_legacy_block_characterize(
                b, pass_limit, byte_limit, input_limit, work_limit,
            );
        }
        return (true, scratch);
    }

    // Per-block rescue for multi-layer blocks containing `0xFF 0x80..=0x8F` (or tight work limits):
    // skip any clean prefix proved total by `private_legacy_prefix_no_ff_ok`, and verify each
    // remaining layer prefix with `decode_compact_legacy_scratch` while keeping the rest of the
    // tile on the collapsed fast path.
    let Some(total_contribs) = block.extra.len().checked_add(1) else {
        return (false, scratch);
    };
    let Ok(total_len) = usize::try_from(block.total_bytes) else {
        return (false, scratch);
    };
    concat_buf.clear();
    if crate::allocation::reserve_additional(concat_buf, total_len).is_err() {
        return (false, scratch);
    }
    let mut cum_passes = 0_u32;
    let mut done = 0_usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
        reveal_with_fuel(crate::specs::private_legacy_total_passes, 2);
        assert(cs.take(0) =~= Seq::<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>::empty());
        assert(concat_buf@ =~= crate::specs::private_legacy_concat_body(cs.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            done <= total_contribs,
            total_contribs == 1 + block.extra.len(),
            b == crate::packet::private_legacy_block_view(block),
            cs == b.contributions,
            cs.len() == total_contribs,
            pass_limit == crate::limits::resource_code_block_pass_limit(limits),
            byte_limit == crate::limits::resource_code_block_byte_limit(limits),
            input_limit == crate::limits::resource_input_byte_limit(limits),
            work_limit == crate::limits::resource_work_limit(limits),
            block.first == Some(first_contrib),
            eff_bp == block.significant_bitplanes - first_contrib.zero_bitplanes,
            samples as nat == (block.width as nat) * (block.height as nat),
            work_half_ok == (work_limit <= u64::MAX / 2),
            collapse_safe == (block.safe_prefix_state == u8::MAX),
            block.extra.len() >= 1,
            crate::specs::private_legacy_style_ok(block.style),
            private_legacy_block_fields_ok(block),
            crate::specs::private_legacy_block_valid(b, pass_limit, byte_limit, input_limit, work_limit),
            concat_buf@ == crate::specs::private_legacy_concat_body(cs.take(done as int)),
            cum_passes as nat == crate::specs::private_legacy_total_passes(cs.take(done as int)),
            forall|j: int| 1 <= j <= done ==>
                #[trigger] crate::specs::private_legacy_block_prefix_segment_ok(
                    b, j, pass_limit, byte_limit, input_limit, work_limit,
                ),
            done == total_contribs ==> (
                scratch.len() == (block.width as nat) * (block.height as nat)
                    && crate::specs::private_legacy_compact_plane(block.width, block.height, scratch@)
                        == crate::specs::part1_legacy_segment(
                            crate::specs::private_legacy_block_zero_state(b, first_contrib.zero_bitplanes),
                            crate::specs::private_legacy_concat_body(cs),
                            crate::specs::private_legacy_total_passes(cs) as u32,
                            pass_limit, byte_limit, input_limit, work_limit,
                        ).1.plane
            ),
        decreases total_contribs - done,
    ))]
    while done < total_contribs {
        let contrib = if done == 0 {
            first_contrib
        } else {
            block.extra[done - 1]
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_buf = concat_buf@;
            let ghost prev_passes = cum_passes;
        }
        concat_buf.extend_from_slice(contrib.body);
        let Some(next_passes) = cum_passes.checked_add(u32::from(contrib.new_passes)) else {
            return (false, scratch);
        };
        cum_passes = next_passes;
        let k = done + 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
            reveal_with_fuel(crate::specs::private_legacy_total_passes, 2);
            assert(cs.take(k as int).drop_last() =~= cs.take(done as int));
            assert(cs.take(k as int).last() == cs[done as int]);
            assert(cs[done as int] == crate::packet::private_legacy_contrib_pair_view(contrib));
            assert(concat_buf@ =~= prev_buf + contrib.body@);
            assert(concat_buf@ =~= crate::specs::private_legacy_concat_body(cs.take(k as int)));
            assert(cum_passes as nat == prev_passes as nat + contrib.new_passes as nat);
            assert(cum_passes as nat == crate::specs::private_legacy_total_passes(cs.take(k as int)));
            crate::specs::private_legacy_block_prefix_valid(
                b, k as nat, pass_limit, byte_limit, input_limit, work_limit,
            );
            let bk = crate::specs::private_legacy_block_prefix_spec(b, k as int);
            assert(bk.contributions[0] == cs[0]);
        }
        let safe_prefix_len = if collapse_safe {
            total_contribs
        } else {
            usize::from(block.safe_prefix_state)
        };
        let skip_decode = if k < total_contribs && k <= safe_prefix_len && work_half_ok {
            match samples.checked_mul(u64::from(cum_passes)) {
                Some(base) => match base.checked_mul(40) {
                    Some(tw) => tw <= limits.maximum_work_units(),
                    None => false,
                },
                None => false,
            }
        } else {
            false
        };
        if skip_decode {
            #[cfg(verus_keep_ghost)]
            proof! {
                if collapse_safe {
                    assert(cs.take(total_contribs as int) =~= cs);
                }
                assert(40 * ((b.width as nat) * (b.height as nat))
                    * crate::specs::private_legacy_total_passes(cs.take(k as int)) <= work_limit as nat) by(nonlinear_arith)
                    requires
                        samples as nat == (b.width as nat) * (b.height as nat),
                        cum_passes as nat == crate::specs::private_legacy_total_passes(cs.take(k as int)),
                        (samples as nat) * (cum_passes as nat) * 40 <= work_limit as nat;
                crate::specs::private_legacy_prefix_no_ff_ok(
                    b, safe_prefix_len as nat, k as nat, pass_limit, byte_limit, input_limit, work_limit,
                );
            }
        } else {
            let (ok, next_scratch) = decode_compact_legacy_with_fast_scratch(
                block.width,
                block.height,
                eff_bp,
                first_contrib.zero_bitplanes,
                block.allow_multiple_ht_sets,
                block.ht_magnitude_bound,
                block.orientation,
                block.style,
                concat_buf.as_slice(),
                cum_passes,
                fast_scratch,
                scratch,
                limits,
            );
            scratch = next_scratch;
            if !ok {
                return (false, scratch);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let bk = crate::specs::private_legacy_block_prefix_spec(b, k as int);
                assert(crate::specs::private_legacy_block_prefix_segment_ok(
                    b, k as int, pass_limit, byte_limit, input_limit, work_limit,
                ));
                if k == total_contribs {
                    assert(cs.take(k as int) =~= cs);
                    assert(bk == b);
                }
            }
        }
        done = k;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(crate::specs::private_legacy_block_segment_ok(
            b, pass_limit, byte_limit, input_limit, work_limit,
        ));
        crate::specs::private_legacy_block_characterize(
            b, pass_limit, byte_limit, input_limit, work_limit,
        );
    }
    (true, scratch)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        old(working).bands.len() <= subbands.len(),
        placement.precinct_index < precincts.len(),
        placement.decoder_index < precincts@[placement.precinct_index as int].block_count,
        precincts@[placement.precinct_index as int].block_base + placement.decoder_index < blocks.len(),
        private_legacy_blocks_fields_ok(blocks@),
        private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
    ensures
        final(working).bands.len() == old(working).bands.len(),
        final(working).bytes == old(working).bytes,
        result.0 ==> {
            let b_view = private_legacy_blocks_view(blocks@);
            let block_idx = precincts@[placement.precinct_index as int].block_base as int + placement.decoder_index as int;
            let planes = crate::specs::part2_precinct_decoder_planes(
                private_legacy_precincts_logical(precincts@, b_view, limits),
            );
            crate::specs::private_legacy_block_segment_ok(
                b_view[block_idx],
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            ) && crate::specs::part1_prepare_placement(
                (super::working_bands_view(old(working).bands@), old(working).bytes),
                subbands@,
                planes,
                placement,
                reversible,
                crate::limits::resource_decoded_bytes_limit(limits),
            ) == (
                Ok::<(), crate::DecodeError>(()),
                (super::working_bands_view(final(working).bands@), final(working).bytes),
            )
        },
))]
#[allow(clippy::too_many_arguments)]
fn place_private_legacy_block(
    placement: ProgressionCodeBlockPlacement,
    subbands: &[SubbandGeometry],
    precincts: &[PrivateLegacyPrecinct],
    blocks: &[PrivateLegacyBlock<'_>],
    working: &mut super::PrepareWorking,
    reversible: bool,
    mut scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    ht_scratch: &mut HtCompactScratch,
    fast_scratch: &mut FastLegacyScratch,
    limits: &ResourceLimits,
) -> (bool, Vec<u64>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before_bands = working.bands@;
        let ghost b_view = private_legacy_blocks_view(blocks@);
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
    }
    let block_idx = precincts[placement.precinct_index].block_base + placement.decoder_index;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(b_view[block_idx as int] == crate::packet::private_legacy_block_view(&blocks@[block_idx as int]));
    }
    let block = &blocks[block_idx];
    if placement.subband_index < working.bands.len() {
        let geometry = subbands[placement.subband_index];
        let destination = &mut working.bands[placement.subband_index];
        match block.first {
            None => {
                if !fused::place_empty_block(
                    block.width,
                    block.height,
                    destination,
                    geometry,
                    placement.x,
                    placement.y,
                    reversible,
                    limits,
                ) {
                    return (false, scratch);
                }
            }
            Some(first_contrib) => {
                let count = usize::from(block.width) * usize::from(block.height);
                if matches!(block.style.block_coding, Tier1BlockCoding::HighThroughput) {
                    if !decode_compact_ht_cleanup_scratch(
                        block.width,
                        block.height,
                        block.significant_bitplanes,
                        first_contrib.zero_bitplanes,
                        block.ht_magnitude_bound,
                        first_contrib.body,
                        ht_scratch,
                        limits,
                    ) {
                        return (false, scratch);
                    }
                    let ht_words = ht_scratch.words();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(crate::specs::tier1_empty_plane(block.width, block.height).get_Ok_0().coefficients
                            =~= crate::specs::private_legacy_empty_plane(block.width, block.height).coefficients);
                        assert(crate::specs::tier1_empty_plane(block.width, block.height).get_Ok_0()
                            == crate::specs::private_legacy_empty_plane(block.width, block.height));
                        assert(crate::specs::private_legacy_block_segment_ok(
                            b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
                        ));
                        crate::specs::private_ht_block_characterize(
                            b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
                        );
                        assert(ht_words@.subrange(0, count as int) =~= ht_words@);
                    }
                    if !fused::place_compact_words(
                        block.width,
                        block.height,
                        &ht_words[..count],
                        destination,
                        geometry,
                        placement.x,
                        placement.y,
                        reversible,
                        limits,
                    ) {
                        return (false, scratch);
                    }
                } else {
                    let (ok, next_scratch) = decode_private_legacy_block_compact(
                        block,
                        fast_scratch,
                        scratch,
                        concat_buf,
                        limits,
                    );
                    scratch = next_scratch;
                    if !ok {
                        return (false, scratch);
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(scratch@.subrange(0, count as int) =~= scratch@);
                    }
                    if !fused::place_compact_words(
                        block.width,
                        block.height,
                        &scratch[..count],
                        destination,
                        geometry,
                        placement.x,
                        placement.y,
                        reversible,
                        limits,
                    ) {
                        return (false, scratch);
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(private_legacy_slot_decoders);
            let planes = crate::specs::part2_precinct_decoder_planes(
                private_legacy_precincts_logical(precincts@, b_view, limits),
            );
            assert(planes[placement.precinct_index as int][placement.decoder_index as int]
                == crate::specs::private_legacy_block_logical(
                    b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
                ).plane);
            assert(super::working_bands_view(working.bands@) =~= super::working_bands_view(before_bands).update(
                placement.subband_index as int,
                super::working_subband_view(working.bands@[placement.subband_index as int]),
            ));
        }
    } else if let Some(first_contrib) = block.first {
        if matches!(block.style.block_coding, Tier1BlockCoding::HighThroughput) {
            if !decode_compact_ht_cleanup_scratch(
                block.width,
                block.height,
                block.significant_bitplanes,
                first_contrib.zero_bitplanes,
                block.ht_magnitude_bound,
                first_contrib.body,
                ht_scratch,
                limits,
            ) {
                return (false, scratch);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(crate::specs::tier1_empty_plane(block.width, block.height).get_Ok_0().coefficients
                    =~= crate::specs::private_legacy_empty_plane(block.width, block.height).coefficients);
                assert(crate::specs::tier1_empty_plane(block.width, block.height).get_Ok_0()
                    == crate::specs::private_legacy_empty_plane(block.width, block.height));
                assert(crate::specs::private_legacy_block_segment_ok(
                    b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
                ));
            }
        } else {
            let (ok, next_scratch) = decode_private_legacy_block_compact(
                block,
                fast_scratch,
                scratch,
                concat_buf,
                limits,
            );
            scratch = next_scratch;
            if !ok {
                return (false, scratch);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part1_prepare_placement);
        reveal(crate::specs::part1_prepare_place_plane);
    }
    (true, scratch)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_blocks_fields_ok(blocks@),
        private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
        private_legacy_precincts_layout_ok(precincts@, blocks.len() as nat),
        comp_block_start + plan.placements.len() <= blocks.len(),
        forall|pi: int| 0 <= pi < plan.placements.len() ==> {
            let p = #[trigger] plan.placements@[pi];
            p.precinct_index < precincts.len()
                && p.decoder_index < precincts@[p.precinct_index as int].block_count
                && precincts@[p.precinct_index as int].block_base as int + p.decoder_index as int
                    == comp_block_start + pi
        },
    ensures
        match result.0 {
            None => true,
            Some(prepared_comp) => {
                let b_view = private_legacy_blocks_view(blocks@);
                let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
                let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
                let input_limit = crate::limits::resource_input_byte_limit(limits);
                let work_limit = crate::limits::resource_work_limit(limits);
                (forall|k: int| comp_block_start as int <= k && k < comp_block_start as int + plan.placements.len() as int ==>
                    crate::specs::private_legacy_block_segment_ok(b_view[k], pass_limit, byte_limit, input_limit, work_limit))
                && super::prepared_component_outcome(Ok(prepared_comp))
                    == crate::specs::part2_reconstruct_component(
                        super::prepare_plan_view(plan),
                        crate::specs::part2_precinct_decoder_planes(
                            private_legacy_precincts_logical(precincts@, b_view, limits),
                        ),
                        first.component_coding_styles,
                        codestream::part2_kernel_registry(&first.part2_extensions),
                        crate::limits::resource_decoded_bytes_limit(limits),
                    )
            },
        },
))]
#[allow(clippy::too_many_arguments)]
fn reconstruct_private_legacy_component(
    plan: &PlannedTileComponent,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] comp_block_start: usize,
    first: &TilePartPayload<'_>,
    precincts: &[PrivateLegacyPrecinct],
    blocks: &[PrivateLegacyBlock<'_>],
    mut scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    ht_scratch: &mut HtCompactScratch,
    fast_scratch: &mut FastLegacyScratch,
    dwt_scratch: &mut FastDwtScratch,
    limits: &ResourceLimits,
) -> (Option<PreparedTileComponent>, Vec<u64>) {
    if !crate::allocation::refusal_active() {
        let (fast_comp, next_scratch) =
            super::private_legacy_mallat::reconstruct_private_legacy_component_mallat(
                plan,
                comp_block_start,
                first,
                precincts,
                blocks,
                scratch,
                concat_buf,
                ht_scratch,
                fast_scratch,
                dwt_scratch,
                limits,
            );
        scratch = next_scratch;
        if let Some(prepared_comp) = fast_comp {
            return (Some(prepared_comp), scratch);
        }
    }
    let Ok(coding_style) = first.component_coding_styles.style(plan.component) else {
        return (None, scratch);
    };
    if matches!(coding_style.transform, WaveletTransform::Arbitrary(_)) || plan.subbands.is_empty()
    {
        return (None, scratch);
    }
    let reversible = matches!(coding_style.transform, WaveletTransform::Reversible5x3);
    let expected_fraction_bits = if reversible { 0_u8 } else { 16_u8 };
    let Ok(selected_subbands) =
        coding_style.subband_count_through_resolution(plan.output_resolution)
    else {
        return (None, scratch);
    };
    if selected_subbands > plan.subbands.len() {
        return (None, scratch);
    }
    let Ok(mut working) = initialize_prepare_working(
        &plan.subbands,
        selected_subbands,
        expected_fraction_bits,
        limits,
    ) else {
        return (None, scratch);
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b_view = private_legacy_blocks_view(blocks@);
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
        let ghost planes = crate::specs::part2_precinct_decoder_planes(
            private_legacy_precincts_logical(precincts@, b_view, limits),
        );
        let ghost initial_working = (super::working_bands_view(working.bands@), working.bytes);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part1_prepare_placements);
    }
    let mut p_idx = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p_idx <= plan.placements.len(),
            working.bands.len() == selected_subbands,
            selected_subbands <= plan.subbands.len(),
            working.bytes == initial_working.1,
            b_view == private_legacy_blocks_view(blocks@),
            pass_limit == crate::limits::resource_code_block_pass_limit(limits),
            byte_limit == crate::limits::resource_code_block_byte_limit(limits),
            input_limit == crate::limits::resource_input_byte_limit(limits),
            work_limit == crate::limits::resource_work_limit(limits),
            planes == crate::specs::part2_precinct_decoder_planes(
                private_legacy_precincts_logical(precincts@, b_view, limits),
            ),
            private_legacy_blocks_fields_ok(blocks@),
            private_legacy_blocks_valid(b_view, limits),
            private_legacy_precincts_layout_ok(precincts@, blocks.len() as nat),
            comp_block_start + plan.placements.len() <= blocks.len(),
            forall|pi: int| 0 <= pi < plan.placements.len() ==> {
                let p = #[trigger] plan.placements@[pi];
                p.precinct_index < precincts.len()
                    && p.decoder_index < precincts@[p.precinct_index as int].block_count
                    && precincts@[p.precinct_index as int].block_base as int + p.decoder_index as int
                        == comp_block_start + pi
            },
            forall|k: int| comp_block_start as int <= k && k < comp_block_start as int + p_idx as int ==>
                crate::specs::private_legacy_block_segment_ok(b_view[k], pass_limit, byte_limit, input_limit, work_limit),
            crate::specs::part1_prepare_placements(
                initial_working,
                super::prepare_plan_view(plan),
                planes,
                reversible,
                crate::limits::resource_decoded_bytes_limit(limits),
                p_idx as nat,
            ) == (Ok::<(), crate::DecodeError>(()), (super::working_bands_view(working.bands@), working.bytes)),
        decreases plan.placements.len() - p_idx,
    ))]
    while p_idx < plan.placements.len() {
        let placement = plan.placements[p_idx];
        #[cfg(verus_keep_ghost)]
        proof! {
            let p_spec = plan.placements@[p_idx as int];
            assert(p_spec.precinct_index < precincts.len());
            let prec_spec = precincts@[p_spec.precinct_index as int];
            assert(prec_spec.block_base as nat + prec_spec.block_count as nat <= blocks.len() as nat);
        }
        let (ok, next_scratch) = place_private_legacy_block(
            placement,
            &plan.subbands,
            precincts,
            blocks,
            &mut working,
            reversible,
            scratch,
            concat_buf,
            ht_scratch,
            fast_scratch,
            limits,
        );
        scratch = next_scratch;
        if !ok {
            return (None, scratch);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(crate::specs::part1_prepare_placements);
        }
        p_idx += 1;
    }
    if working.bands.is_empty() || validate_prepare_coverage(&working.bands).is_err() {
        return (None, scratch);
    }
    let Ok(folded) =
        reconstruct_prepare_working(&working.bands, plan, coding_style, reversible, None, limits)
    else {
        return (None, scratch);
    };
    let Ok(prepared_comp) = finish_prepared_component(plan, folded, expected_fraction_bits) else {
        return (None, scratch);
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_prepare_component);
    }
    (Some(prepared_comp), scratch)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result {
        None => true,
        Some(total_blocks) => crate::specs::part2_account_plan_blocks(
            super::planning_components_view(components@),
            selected,
            crate::limits::resource_code_block_limit(limits),
            0,
            initial_blocks,
        ) == Ok::<u64, crate::DecodeError>(total_blocks),
    },
))]
fn account_private_legacy_plan_blocks(
    components: &[PlannedTileComponent],
    selected: bool,
    initial_blocks: u64,
    limits: &ResourceLimits,
) -> Option<u64> {
    let mut total_blocks = initial_blocks;
    let mut bi = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant bi <= components.len(),
            ({
                let comps = super::planning_components_view(components@);
                crate::specs::part2_account_plan_blocks(
                    comps,
                    selected,
                    crate::limits::resource_code_block_limit(limits),
                    0,
                    initial_blocks,
                ) == crate::specs::part2_account_plan_blocks(
                    comps,
                    selected,
                    crate::limits::resource_code_block_limit(limits),
                    bi as nat,
                    total_blocks,
                )
            }),
        decreases components.len() - bi,
    ))]
    while bi < components.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::part2_account_plan_blocks, 1);
        }
        if selected {
            let Ok(next) = count_selected_component_blocks(&components[bi], total_blocks) else {
                return None;
            };
            total_blocks = next;
        } else {
            let count = components[bi].placements.len() as u64;
            let next = total_blocks.checked_add(count)?;
            if next > limits.maximum_code_blocks() {
                return None;
            }
            total_blocks = next;
        }
        bi += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(crate::specs::part2_account_plan_blocks, 1);
    }
    if selected && total_blocks > limits.maximum_code_blocks() {
        return None;
    }
    Some(total_blocks)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_blocks_fields_ok(plan.blocks@),
        private_legacy_blocks_valid(private_legacy_blocks_view(plan.blocks@), limits),
        private_legacy_precincts_layout_ok(plan.precincts@, plan.blocks.len() as nat),
        private_legacy_plan_placement_bijection(
            plan.components@,
            plan.component_block_starts@,
            plan.precincts@,
            plan.blocks.len() as nat,
        ),
    ensures
        !result ==> super::prepared_components_view(final(prepared)@) == super::prepared_components_view(old(prepared)@),
        result ==> {
            let b_view = private_legacy_blocks_view(plan.blocks@);
            let planes = crate::specs::part2_precinct_decoder_planes(
                private_legacy_precincts_logical(plan.precincts@, b_view, limits),
            );
            final(prepared).len() == old(prepared).len() + plan.components.len()
                && super::prepared_components_view(final(prepared)@).take(old(prepared).len() as int)
                    == super::prepared_components_view(old(prepared)@)
                && private_legacy_blocks_all_segments_ok(b_view, limits)
                && crate::specs::part2_reconstruct_components_prefix(
                    super::prepared_components_view(old(prepared)@),
                    super::planning_components_view(plan.components@),
                    planes,
                    first.component_coding_styles,
                    codestream::part2_kernel_registry(&first.part2_extensions),
                    crate::limits::resource_decoded_bytes_limit(limits),
                    plan.components.len() as nat,
                ) == (Ok::<(), crate::DecodeError>(()), super::prepared_components_view(final(prepared)@))
        },
))]
fn reconstruct_private_legacy_tile_components(
    plan: &PrivateLegacyTilePlan<'_>,
    first: &TilePartPayload<'_>,
    prepared: &mut Vec<PreparedTileComponent>,
    limits: &ResourceLimits,
) -> bool {
    let start = prepared.len();
    if crate::allocation::reserve_additional(prepared, plan.components.len()).is_err() {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost initial_prepared = super::prepared_components_view(prepared@);
        let ghost b_view = private_legacy_blocks_view(plan.blocks@);
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
        let ghost planes = crate::specs::part2_precinct_decoder_planes(
            private_legacy_precincts_logical(plan.precincts@, b_view, limits),
        );
        let ghost comp_plans = super::planning_components_view(plan.components@);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_reconstruct_components_prefix);
        assert(plan.component_block_starts.len() == plan.components.len());
        if plan.components.len() > 0 {
            assert(plan.component_block_starts@[0] == 0);
        }
    }
    let mut scratch: Vec<u64> = Vec::new();
    let mut concat_buf: Vec<u8> = Vec::new();
    let mut ht_scratch = HtCompactScratch::new();
    let mut fast_scratch = FastLegacyScratch::new();
    let mut dwt_scratch = FastDwtScratch::new();
    let mut comp_idx = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant comp_idx <= plan.components.len(),
            start == old(prepared).len(),
            plan.component_block_starts.len() == plan.components.len(),
            b_view == private_legacy_blocks_view(plan.blocks@),
            pass_limit == crate::limits::resource_code_block_pass_limit(limits),
            byte_limit == crate::limits::resource_code_block_byte_limit(limits),
            input_limit == crate::limits::resource_input_byte_limit(limits),
            work_limit == crate::limits::resource_work_limit(limits),
            comp_plans == super::planning_components_view(plan.components@),
            planes == crate::specs::part2_precinct_decoder_planes(
                private_legacy_precincts_logical(plan.precincts@, b_view, limits),
            ),
            initial_prepared == super::prepared_components_view(old(prepared)@),
            private_legacy_blocks_fields_ok(plan.blocks@),
            private_legacy_blocks_valid(b_view, limits),
            private_legacy_precincts_layout_ok(plan.precincts@, plan.blocks.len() as nat),
            private_legacy_plan_placement_bijection(
                plan.components@,
                plan.component_block_starts@,
                plan.precincts@,
                plan.blocks.len() as nat,
            ),
            prepared.len() == start + comp_idx,
            super::prepared_components_view(prepared@).take(start as int) == initial_prepared,
            forall|k: int| 0 <= k < if comp_idx < plan.components.len() { plan.component_block_starts@[comp_idx as int] as int } else { plan.blocks.len() as int } ==>
                crate::specs::private_legacy_block_segment_ok(b_view[k], pass_limit, byte_limit, input_limit, work_limit),
            crate::specs::part2_reconstruct_components_prefix(
                initial_prepared,
                comp_plans,
                planes,
                first.component_coding_styles,
                codestream::part2_kernel_registry(&first.part2_extensions),
                crate::limits::resource_decoded_bytes_limit(limits),
                comp_idx as nat,
            ) == (Ok::<(), crate::DecodeError>(()), super::prepared_components_view(prepared@)),
        decreases plan.components.len() - comp_idx,
    ))]
    while comp_idx < plan.components.len() {
        let comp_plan = &plan.components[comp_idx];
        let comp_start = plan.component_block_starts[comp_idx];
        let (reconstructed, next_scratch) = reconstruct_private_legacy_component(
            comp_plan,
            comp_start,
            first,
            &plan.precincts,
            &plan.blocks,
            scratch,
            &mut concat_buf,
            &mut ht_scratch,
            &mut fast_scratch,
            &mut dwt_scratch,
            limits,
        );
        scratch = next_scratch;
        let Some(prepared_comp) = reconstructed else {
            prepared.truncate(start);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(super::prepared_components_view(prepared@) =~= initial_prepared);
            }
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_prepared = super::prepared_components_view(prepared@);
            let ghost comp_view = super::prepared_component_view(prepared_comp);
        }
        prepared.push(prepared_comp);
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(crate::specs::part2_reconstruct_components_prefix);
            assert(super::prepared_components_view(prepared@) =~= prev_prepared.push(comp_view));
            assert(super::prepared_components_view(prepared@).take(start as int) =~= initial_prepared);
        }
        comp_idx += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(private_legacy_blocks_all_segments_ok(b_view, limits));
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        crate::specs::part2_tile_decode_metadata_owned(
            codestream::tile_parts_owned_view(parts@),
            codestream::image_size_component_count(size),
            discard,
        ) == Ok(super::tile_decode_metadata_view(metadata)),
    ensures match result {
        Ok(decoded) => super::decoded_layout_tile_outcome(Ok(decoded))
            == crate::specs::part2_decode_tile_parts_at(
                size, tile, parts@, codestream::codestream_profile_capabilities(profile), discard, limits,
                super::prepared_components_view(prepared@), initial, mct_work,
            ),
        Err(restored) => super::prepared_components_view(restored@) == super::prepared_components_view(prepared@),
    },
))]
#[allow(clippy::too_many_arguments)]
pub(super) fn try_decode<'data>(
    size: &ImageSize,
    tile: u16,
    parts: &[TilePartPayload<'data>],
    profile: &codestream::CodestreamProfile,
    discard: Option<u8>,
    metadata: &TileDecodeMetadata<'_, 'data>,
    limits: &ResourceLimits,
    mut prepared: Vec<PreparedTileComponent>,
    initial: (u64, u64, u64),
    mct_work: u64,
) -> Result<DecodedLayoutTile, Vec<PreparedTileComponent>> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::tile_decode_metadata_view);
        reveal(codestream::tile_part_owned_view);
        codestream::selection_geometry_known_fields(size);
    }
    let first = metadata.first;
    if first.multiple_component_transform.is_some() {
        return Err(prepared);
    }
    #[allow(clippy::manual_map)]
    let maximum_resolution_counts = match discard {
        None => None,
        Some(_) => Some(metadata.resolution_counts.as_slice()),
    };
    let discard_levels = discard.unwrap_or(0);
    let selected = maximum_resolution_counts.is_some();
    let allow_multiple_ht_sets = profile.part15_allows_multiple_ht_sets();
    let ht_magnitude_bound = profile.part15_magnitude_bound();
    let require_all_ht_blocks = profile.part15_requires_all_ht_blocks();
    let Some(mut plan) = plan_private_legacy_tile(
        size,
        tile,
        first,
        discard_levels,
        allow_multiple_ht_sets,
        ht_magnitude_bound,
        require_all_ht_blocks,
        limits,
    ) else {
        return Err(prepared);
    };
    let packets = match maximum_resolution_counts {
        None => plan.grid.packet_count(),
        Some(counts) => {
            let Ok(selected_packets) = plan.grid.selected_packet_count(counts) else {
                return Err(prepared);
            };
            selected_packets
        }
    };
    let Some(total_packets) = initial.0.checked_add(packets) else {
        return Err(prepared);
    };
    if total_packets > limits.maximum_packets() {
        return Err(prepared);
    }
    let precinct_count = if selected {
        let Some(div) = packets.checked_div(u64::from(first.coding_style.layers)) else {
            return Err(prepared);
        };
        div
    } else {
        let Ok(total_precincts) = plan.grid.total_precinct_count() else {
            return Err(prepared);
        };
        total_precincts
    };
    let Some(total_precincts) = initial.1.checked_add(precinct_count) else {
        return Err(prepared);
    };
    if total_precincts > limits.maximum_precincts() {
        return Err(prepared);
    }
    let Some(total_blocks) =
        account_private_legacy_plan_blocks(&plan.components, selected, initial.2, limits)
    else {
        return Err(prepared);
    };
    let counters = (total_packets, total_precincts, total_blocks);

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost pre_precincts = plan.precincts@;
        let ghost pre_blocks_len = plan.blocks.len() as nat;
    }
    if !collect_private_legacy_packets(
        parts,
        &plan.grid,
        &mut plan.precincts,
        &mut plan.blocks,
        maximum_resolution_counts,
        limits,
    ) {
        return Err(prepared);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(private_legacy_plan_placement_bijection(
            plan.components@,
            plan.component_block_starts@,
            plan.precincts@,
            plan.blocks.len() as nat,
        )) by {
            assert(plan.precincts.len() == pre_precincts.len());
            assert(plan.blocks.len() == pre_blocks_len);
        }
    }

    let start = prepared.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost initial_prepared = super::prepared_components_view(prepared@);
    }
    if !reconstruct_private_legacy_tile_components(&plan, first, &mut prepared, limits) {
        return Err(prepared);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost folded = super::prepared_components_view(prepared@);
    }
    let mut work = mct_work;
    let finish_ok = {
        let Some(suffix) = prepared.get_mut(start..) else {
            prepared.truncate(start);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(super::prepared_components_view(prepared@) =~= initial_prepared);
            }
            return Err(prepared);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(super::prepared_components_view(suffix@) =~= folded.skip(start as int));
        }
        let res = finish_prepared_tile(suffix, size, None, metadata.standard, limits, &mut work);
        #[cfg(verus_keep_ghost)]
        proof! {
            let suffix_values = super::prepared_components_view(suffix@);
            assert(super::prepared_components_view(prepared@).skip(start as int) =~= suffix_values);
            assert(super::prepared_components_view(prepared@).take(start as int) =~= initial_prepared);
            assert(super::prepared_components_view(prepared@) =~= initial_prepared + suffix_values);
        }
        res.is_ok()
    };
    if !finish_ok {
        prepared.truncate(start);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(super::prepared_components_view(prepared@) =~= initial_prepared);
        }
        return Err(prepared);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::owned_extensions_registry_known(&first.part2_extensions);
        reveal(super::decoded_layout_tile_view);
    }
    Ok(DecodedLayoutTile {
        prepared,
        counters,
        mct_work: work,
    })
}

pub(super) struct CompactTileScratch<'data> {
    pub(super) tile_planes: Vec<Vec<i32>>,
    pub(super) dwt_scratch: FastDwtScratch,
    pub(super) tier1_scratch: Vec<u64>,
    pub(super) concat_buf: Vec<u8>,
    pub(super) ht_scratch: HtCompactScratch,
    pub(super) fast_scratch: FastLegacyScratch,
    pub(super) plan_precincts: Vec<PrivateLegacyPrecinct>,
    pub(super) plan_blocks: Vec<PrivateLegacyBlock<'data>>,
    pub(super) contributions_buf: Vec<Option<CodeBlockContribution>>,
}

impl<'data> CompactTileScratch<'data> {
    pub(super) fn new() -> Self {
        Self {
            tile_planes: Vec::new(),
            dwt_scratch: FastDwtScratch::new(),
            tier1_scratch: Vec::new(),
            concat_buf: Vec::new(),
            ht_scratch: HtCompactScratch::new(),
            fast_scratch: FastLegacyScratch::new(),
            plan_precincts: Vec::new(),
            plan_blocks: Vec::new(),
            contributions_buf: Vec::new(),
        }
    }
}

pub(super) struct DecodedTileI32 {
    pub(super) planes: Vec<super::private_legacy_mallat::MallatPlaneI32>,
    pub(super) counters: (u64, u64, u64),
    pub(super) standard: (bool, bool),
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
pub(super) proof fn reconstruct_components_prefix_prepend(
    initial: Seq<crate::specs::Part1AssemblyTile>,
    plans: Seq<crate::specs::Part1PreparePlan>,
    precincts: Seq<Seq<crate::specs::Tier1RawPlane>>,
    styles: codestream::ComponentCodingStyles,
    kernels: Seq<(u8, crate::specs::Part2RawKernel)>,
    maximum_bytes: u64,
    count: nat,
    out: Seq<crate::specs::Part1AssemblyTile>,
)
    requires
        crate::specs::part2_reconstruct_components_prefix(
            Seq::empty(), plans, precincts, styles, kernels, maximum_bytes, count,
        ) == (Ok::<(), crate::DecodeError>(()), out),
    ensures
        crate::specs::part2_reconstruct_components_prefix(
            initial, plans, precincts, styles, kernels, maximum_bytes, count,
        ) == (Ok::<(), crate::DecodeError>(()), initial + out),
    decreases count,
{
    reveal(crate::specs::part2_reconstruct_components_prefix);
    if count == 0 {
        assert(out =~= Seq::empty());
        assert(initial + out =~= initial);
    } else {
        let prev_empty = crate::specs::part2_reconstruct_components_prefix(
            Seq::empty(), plans, precincts, styles, kernels, maximum_bytes, (count - 1) as nat,
        );
        assert(prev_empty.0.is_ok());
        reconstruct_components_prefix_prepend(
            initial, plans, precincts, styles, kernels, maximum_bytes, (count - 1) as nat, prev_empty.1,
        );
        let comp = crate::specs::part2_reconstruct_component(
            plans[count as int - 1], precincts, styles, kernels, maximum_bytes,
        ).get_Ok_0();
        assert((initial + prev_empty.1).push(comp) =~= initial + prev_empty.1.push(comp));
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn tile_packets_imply_trailer_packets(
    parts: Seq<crate::specs::Part2OwnedTilePart>,
    grid: crate::specs::Part1PacketGrid,
    precincts: Seq<crate::specs::Part1PacketPrecinctState>,
    selection: Option<Seq<u8>>,
    limits: &ResourceLimits,
    decoded: crate::packet::TilePacketDecode,
    after: Seq<crate::specs::Part1PacketPrecinctState>,
    discarded: u8,
)
    requires
        crate::specs::part1_progression_tile_decode_owned(
            parts, grid, precincts, selection, limits,
        ) == (Ok::<crate::packet::TilePacketDecode, crate::DecodeError>(decoded), after),
    ensures
        crate::specs::part2_trailer_packet_value(
            parts, grid, precincts, selection, limits, discarded,
        ) == (Ok::<(crate::packet::TilePacketDecode, u8), crate::DecodeError>((decoded, discarded)), after),
{
    let input = crate::specs::part1_progression_tile_input_owned(parts, grid, precincts, selection, limits).get_Ok_0();
    let params = crate::specs::part2_packet_parameters(parts, grid, input, selection, limits);
    let progress = crate::specs::part1_tile_progress_initial(params).get_Ok_0();
    let run = crate::specs::part1_tile_run(params, crate::specs::Part1TilePacketExecution { progress, precincts });
    assert(run.0.is_ok());
    assert(crate::specs::part1_tile_finish(params, run.1.progress).0 == Ok::<crate::packet::TilePacketDecode, crate::DecodeError>(decoded));
}

}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        private_legacy_blocks_fields_ok(old(tile_scratch).plan_blocks@),
        private_legacy_blocks_valid(private_legacy_blocks_view(old(tile_scratch).plan_blocks@), limits),
        private_legacy_precincts_layout_ok(old(tile_scratch).plan_precincts@, old(tile_scratch).plan_blocks.len() as nat),
        private_legacy_plan_placement_bijection(
            plan.components@,
            plan.component_block_starts@,
            old(tile_scratch).plan_precincts@,
            old(tile_scratch).plan_blocks.len() as nat,
        ),
    ensures
        final(tile_scratch).plan_precincts@ == old(tile_scratch).plan_precincts@,
        final(tile_scratch).plan_blocks@ == old(tile_scratch).plan_blocks@,
        match result {
            None => true,
            Some(planes_vec) => {
                let b_view = private_legacy_blocks_view(final(tile_scratch).plan_blocks@);
                let planes = crate::specs::part2_precinct_decoder_planes(
                    private_legacy_precincts_logical(final(tile_scratch).plan_precincts@, b_view, limits),
                );
                planes_vec.len() == plan.components.len()
                    && (forall|c: int| 0 <= c < planes_vec.len() ==> {
                        let p = #[trigger] planes_vec@[c];
                        p.component == plan.components@[c].component
                            && (p.fraction_bits == 0u8 || p.fraction_bits == 16u8)
                            && p.samples.len() == (p.width as nat) * (p.height as nat)
                    })
                    && private_legacy_blocks_all_segments_ok(b_view, limits)
                    && crate::specs::part2_reconstruct_components_prefix(
                        Seq::empty(),
                        super::planning_components_view(plan.components@),
                        planes,
                        first.component_coding_styles,
                        codestream::part2_kernel_registry(&first.part2_extensions),
                        crate::limits::resource_decoded_bytes_limit(limits),
                        plan.components.len() as nat,
                    ) == (Ok::<(), crate::DecodeError>(()), super::private_legacy_mallat::mallat_planes_i32_view(planes_vec@))
            },
        },
))]
fn reconstruct_private_legacy_tile_components_i32_into<'data>(
    plan: &PrivateLegacyTilePlanMeta,
    first: &TilePartPayload<'_>,
    tile_scratch: &mut CompactTileScratch<'data>,
    limits: &ResourceLimits,
) -> Option<Vec<super::private_legacy_mallat::MallatPlaneI32>> {
    let mut out = crate::allocation::empty_with_capacity(plan.components.len()).ok()?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b_view = private_legacy_blocks_view(tile_scratch.plan_blocks@);
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
        let ghost planes = crate::specs::part2_precinct_decoder_planes(
            private_legacy_precincts_logical(tile_scratch.plan_precincts@, b_view, limits),
        );
        let ghost comp_plans = super::planning_components_view(plan.components@);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_reconstruct_components_prefix);
        assert(super::private_legacy_mallat::mallat_planes_i32_view(out@) =~= Seq::empty());
    }
    let mut scratch: Vec<u64> = Vec::new();
    core::mem::swap(&mut tile_scratch.tier1_scratch, &mut scratch);
    let mut comp_idx = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            comp_idx <= plan.components.len(),
            plan.component_block_starts.len() == plan.components.len(),
            tile_scratch.plan_precincts@ == old(tile_scratch).plan_precincts@,
            tile_scratch.plan_blocks@ == old(tile_scratch).plan_blocks@,
            b_view == private_legacy_blocks_view(tile_scratch.plan_blocks@),
            pass_limit == crate::limits::resource_code_block_pass_limit(limits),
            byte_limit == crate::limits::resource_code_block_byte_limit(limits),
            input_limit == crate::limits::resource_input_byte_limit(limits),
            work_limit == crate::limits::resource_work_limit(limits),
            comp_plans == super::planning_components_view(plan.components@),
            planes == crate::specs::part2_precinct_decoder_planes(
                private_legacy_precincts_logical(tile_scratch.plan_precincts@, b_view, limits),
            ),
            private_legacy_blocks_fields_ok(tile_scratch.plan_blocks@),
            private_legacy_blocks_valid(b_view, limits),
            private_legacy_precincts_layout_ok(tile_scratch.plan_precincts@, tile_scratch.plan_blocks.len() as nat),
            private_legacy_plan_placement_bijection(
                plan.components@,
                plan.component_block_starts@,
                tile_scratch.plan_precincts@,
                tile_scratch.plan_blocks.len() as nat,
            ),
            out.len() == comp_idx,
            forall|c: int| 0 <= c < out.len() ==> {
                let p = #[trigger] out@[c];
                p.component == plan.components@[c].component
                    && (p.fraction_bits == 0u8 || p.fraction_bits == 16u8)
                    && p.samples.len() == (p.width as nat) * (p.height as nat)
            },
            forall|k: int| 0 <= k < if comp_idx < plan.components.len() { plan.component_block_starts@[comp_idx as int] as int } else { tile_scratch.plan_blocks.len() as int } ==>
                crate::specs::private_legacy_block_segment_ok(b_view[k], pass_limit, byte_limit, input_limit, work_limit),
            crate::specs::part2_reconstruct_components_prefix(
                Seq::empty(),
                comp_plans,
                planes,
                first.component_coding_styles,
                codestream::part2_kernel_registry(&first.part2_extensions),
                crate::limits::resource_decoded_bytes_limit(limits),
                comp_idx as nat,
            ) == (Ok::<(), crate::DecodeError>(()), super::private_legacy_mallat::mallat_planes_i32_view(out@)),
        decreases plan.components.len() - comp_idx,
    ))]
    while comp_idx < plan.components.len() {
        let comp_plan = &plan.components[comp_idx];
        let comp_start = plan.component_block_starts[comp_idx];
        let mut plane_buf: Vec<i32> = Vec::new();
        if comp_idx < tile_scratch.tile_planes.len() {
            core::mem::swap(&mut tile_scratch.tile_planes[comp_idx], &mut plane_buf);
        }
        let (reconstructed, next_scratch) =
            super::private_legacy_mallat::reconstruct_private_legacy_component_mallat_i32_into(
                comp_plan,
                comp_start,
                first,
                &tile_scratch.plan_precincts,
                &tile_scratch.plan_blocks,
                plane_buf,
                scratch,
                &mut tile_scratch.concat_buf,
                &mut tile_scratch.ht_scratch,
                &mut tile_scratch.fast_scratch,
                &mut tile_scratch.dwt_scratch,
                limits,
            );
        scratch = next_scratch;
        let Some(plane_i32) = reconstructed else {
            core::mem::swap(&mut tile_scratch.tier1_scratch, &mut scratch);
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_out = super::private_legacy_mallat::mallat_planes_i32_view(out@);
            let ghost plane_view = super::private_legacy_mallat::mallat_plane_i32_view(plane_i32);
        }
        out.push(plane_i32);
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(crate::specs::part2_reconstruct_components_prefix);
            assert(super::private_legacy_mallat::mallat_planes_i32_view(out@) =~= prev_out.push(plane_view));
        }
        comp_idx += 1;
    }
    core::mem::swap(&mut tile_scratch.tier1_scratch, &mut scratch);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(private_legacy_blocks_all_segments_ok(b_view, limits));
    }
    Some(out)
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        crate::specs::part2_tile_decode_metadata_owned(
            codestream::tile_parts_owned_view(parts@),
            codestream::image_size_component_count(size),
            discard,
        ) == Ok(super::tile_decode_metadata_view(metadata)),
    ensures match result {
        None => true,
        Some(decoded) => {
            let raw_tiles = super::private_legacy_mallat::mallat_planes_i32_view(decoded.planes@);
            decoded.standard == metadata.standard
                && decoded.planes.len() == size.components
                && (forall|c: int| 0 <= c < decoded.planes.len() ==> {
                    let p = #[trigger] decoded.planes@[c];
                    p.component == c as u16
                        && (p.fraction_bits == 0u8 || p.fraction_bits == 16u8)
                        && p.samples.len() == (p.width as nat) * (p.height as nat)
                })
                && (forall|initial_prepared: Seq<crate::specs::Part1AssemblyTile>, mct_work: u64|
                    crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).0.is_ok() ==> ({
                        let post = crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).1;
                        #[trigger] crate::specs::part2_decode_tile_parts_at(
                            size, tile, parts@, codestream::codestream_profile_capabilities(profile), discard, limits,
                            initial_prepared, initial, mct_work,
                        ) == Ok::<crate::specs::Part2DecodedLayoutTile, crate::DecodeError>(
                            crate::specs::Part2DecodedLayoutTile {
                                prepared: initial_prepared + post,
                                counters: decoded.counters,
                                mct_work,
                            },
                        )
                    }))
                && match discard {
                    None => true,
                    Some(d) => forall|initial_prepared: Seq<crate::specs::Part1AssemblyTile>, mct_work: u64, discarded: u8|
                        crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).0.is_ok() ==> ({
                            let post = crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).1;
                            #[trigger] crate::specs::part2_trailer_tile_value(
                                size, tile, codestream::tile_parts_owned_view(parts@),
                                codestream::codestream_profile_capabilities(profile), d, limits,
                                initial_prepared, initial, mct_work, discarded,
                            ) == Ok::<(crate::specs::Part2DecodedLayoutTile, u8), crate::DecodeError>((
                                crate::specs::Part2DecodedLayoutTile {
                                    prepared: initial_prepared + post,
                                    counters: decoded.counters,
                                    mct_work,
                                },
                                discarded,
                            ))
                        }),
                }
        },
    },
))]
#[allow(clippy::too_many_arguments)]
pub(super) fn try_decode_tile_i32_into<'data>(
    size: &ImageSize,
    tile: u16,
    parts: &[TilePartPayload<'data>],
    profile: &codestream::CodestreamProfile,
    discard: Option<u8>,
    metadata: &TileDecodeMetadata<'_, 'data>,
    tile_scratch: &mut CompactTileScratch<'data>,
    limits: &ResourceLimits,
    initial: (u64, u64, u64),
) -> Option<DecodedTileI32> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::tile_decode_metadata_view);
        reveal(codestream::tile_part_owned_view);
        codestream::selection_geometry_known_fields(size);
    }
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    if crate::deadline::checkpoint().is_err() {
        return None;
    }
    let first = metadata.first;
    if first.multiple_component_transform.is_some() {
        return None;
    }
    #[allow(clippy::manual_map)]
    let maximum_resolution_counts = match discard {
        None => None,
        Some(_) => Some(metadata.resolution_counts.as_slice()),
    };
    let discard_levels = discard.unwrap_or(0);
    let selected = maximum_resolution_counts.is_some();
    let allow_multiple_ht_sets = profile.part15_allows_multiple_ht_sets();
    let ht_magnitude_bound = profile.part15_magnitude_bound();
    let require_all_ht_blocks = profile.part15_requires_all_ht_blocks();
    let plan = plan_private_legacy_tile_into(
        size,
        tile,
        first,
        discard_levels,
        allow_multiple_ht_sets,
        ht_magnitude_bound,
        require_all_ht_blocks,
        &mut tile_scratch.plan_precincts,
        &mut tile_scratch.plan_blocks,
        limits,
    )?;
    if plan.components.len() != usize::from(size.components) {
        return None;
    }
    let mut ci = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ci <= plan.components.len(),
            plan.components.len() == size.components,
            forall|k: int| 0 <= k < ci ==> plan.components@[k].component == k as u16,
        decreases plan.components.len() - ci,
    ))]
    while ci < plan.components.len() {
        if usize::from(plan.components[ci].component) != ci {
            return None;
        }
        ci += 1;
    }
    let packets = match maximum_resolution_counts {
        None => plan.grid.packet_count(),
        Some(counts) => plan.grid.selected_packet_count(counts).ok()?,
    };
    let total_packets = initial.0.checked_add(packets)?;
    if total_packets > limits.maximum_packets() {
        return None;
    }
    let precinct_count = if selected {
        packets.checked_div(u64::from(first.coding_style.layers))?
    } else {
        plan.grid.total_precinct_count().ok()?
    };
    let total_precincts = initial.1.checked_add(precinct_count)?;
    if total_precincts > limits.maximum_precincts() {
        return None;
    }
    let total_blocks =
        account_private_legacy_plan_blocks(&plan.components, selected, initial.2, limits)?;
    let counters = (total_packets, total_precincts, total_blocks);

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost pre_precincts = tile_scratch.plan_precincts@;
        let ghost pre_blocks_len = tile_scratch.plan_blocks.len() as nat;
        let ghost pre_plan_spec = crate::specs::Part2ProgressionTilePlan {
            tile,
            coding_style: first.coding_style,
            coding_styles: first.component_coding_styles,
            grid: crate::packet::packet_grid_view(&plan.grid),
            precincts: private_legacy_precincts_logical(
                tile_scratch.plan_precincts@,
                private_legacy_blocks_view(tile_scratch.plan_blocks@),
                limits,
            ),
            components: super::planning_components_view(plan.components@),
        };
    }
    if !collect_private_legacy_packets_with_buf(
        parts,
        &plan.grid,
        &mut tile_scratch.plan_precincts,
        &mut tile_scratch.plan_blocks,
        maximum_resolution_counts,
        &mut tile_scratch.contributions_buf,
        limits,
    ) {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(private_legacy_plan_placement_bijection(
            plan.components@,
            plan.component_block_starts@,
            tile_scratch.plan_precincts@,
            tile_scratch.plan_blocks.len() as nat,
        )) by {
            assert(tile_scratch.plan_precincts.len() == pre_precincts.len());
            assert(tile_scratch.plan_blocks.len() == pre_blocks_len);
        }
    }
    let planes =
        reconstruct_private_legacy_tile_components_i32_into(&plan, first, tile_scratch, limits)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        codestream::owned_extensions_registry_known(&first.part2_extensions);
        let b_view = private_legacy_blocks_view(tile_scratch.plan_blocks@);
        let after_precincts =
            private_legacy_precincts_logical(tile_scratch.plan_precincts@, b_view, limits);
        let raw_tiles = super::private_legacy_mallat::mallat_planes_i32_view(planes@);
        let sel_spec = match maximum_resolution_counts {
            None => None,
            Some(counts) => Some(counts@),
        };
        let pkt_res = crate::specs::part1_progression_tile_decode_owned(
            codestream::tile_parts_owned_view(parts@),
            pre_plan_spec.grid,
            pre_plan_spec.precincts,
            sel_spec,
            limits,
        );
        assert(pkt_res.0.is_ok() && pkt_res.1 == after_precincts);
        let decoded_pkt = pkt_res.0.get_Ok_0();
        let decoder_planes = crate::specs::part2_precinct_decoder_planes(after_precincts);
        let kernels = codestream::part2_kernel_registry(&first.part2_extensions);
        assert forall|initial_prepared: Seq<crate::specs::Part1AssemblyTile>, mct_work: u64|
            crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).0.is_ok() implies ({
                let post = crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).1;
                #[trigger] crate::specs::part2_decode_tile_parts_at(
                    size, tile, parts@, codestream::codestream_profile_capabilities(profile), discard, limits,
                    initial_prepared, initial, mct_work,
                ) == Ok::<crate::specs::Part2DecodedLayoutTile, crate::DecodeError>(
                    crate::specs::Part2DecodedLayoutTile {
                        prepared: initial_prepared + post,
                        counters,
                        mct_work,
                    },
                )
            }) by {
            reconstruct_components_prefix_prepend(
                initial_prepared,
                pre_plan_spec.components,
                decoder_planes,
                first.component_coding_styles,
                kernels,
                crate::limits::resource_decoded_bytes_limit(limits),
                pre_plan_spec.components.len(),
                raw_tiles,
            );
            assert((initial_prepared + raw_tiles).skip(initial_prepared.len() as int) =~= raw_tiles);
        }
        if let Some(d) = discard {
            assert forall|initial_prepared: Seq<crate::specs::Part1AssemblyTile>, mct_work: u64, discarded: u8|
                crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).0.is_ok() implies ({
                    let post = crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).1;
                    #[trigger] crate::specs::part2_trailer_tile_value(
                        size, tile, codestream::tile_parts_owned_view(parts@),
                        codestream::codestream_profile_capabilities(profile), d, limits,
                        initial_prepared, initial, mct_work, discarded,
                    ) == Ok::<(crate::specs::Part2DecodedLayoutTile, u8), crate::DecodeError>((
                        crate::specs::Part2DecodedLayoutTile {
                            prepared: initial_prepared + post,
                            counters,
                            mct_work,
                        },
                        discarded,
                    ))
                }) by {
                tile_packets_imply_trailer_packets(
                    codestream::tile_parts_owned_view(parts@),
                    pre_plan_spec.grid,
                    pre_plan_spec.precincts,
                    sel_spec,
                    limits,
                    decoded_pkt,
                    after_precincts,
                    discarded,
                );
                reconstruct_components_prefix_prepend(
                    initial_prepared,
                    pre_plan_spec.components,
                    decoder_planes,
                    first.component_coding_styles,
                    kernels,
                    crate::limits::resource_decoded_bytes_limit(limits),
                    pre_plan_spec.components.len(),
                    raw_tiles,
                );
                assert((initial_prepared + raw_tiles).skip(initial_prepared.len() as int) =~= raw_tiles);
            }
        }
    }
    tile_scratch.plan_precincts.clear();
    tile_scratch.plan_blocks.clear();
    Some(DecodedTileI32 {
        planes,
        counters,
        standard: metadata.standard,
    })
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        crate::specs::part2_tile_decode_metadata_owned(
            codestream::tile_parts_owned_view(parts@),
            codestream::image_size_component_count(size),
            discard,
        ) == Ok(super::tile_decode_metadata_view(metadata)),
    ensures match result {
        None => true,
        Some(decoded) => {
            let raw_tiles = super::private_legacy_mallat::mallat_planes_i32_view(decoded.planes@);
            decoded.standard == metadata.standard
                && decoded.planes.len() == size.components
                && (forall|c: int| 0 <= c < decoded.planes.len() ==> {
                    let p = #[trigger] decoded.planes@[c];
                    p.component == c as u16
                        && (p.fraction_bits == 0u8 || p.fraction_bits == 16u8)
                        && p.samples.len() == (p.width as nat) * (p.height as nat)
                })
                && (forall|initial_prepared: Seq<crate::specs::Part1AssemblyTile>, mct_work: u64|
                    crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).0.is_ok() ==> ({
                        let post = crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).1;
                        #[trigger] crate::specs::part2_decode_tile_parts_at(
                            size, tile, parts@, codestream::codestream_profile_capabilities(profile), discard, limits,
                            initial_prepared, initial, mct_work,
                        ) == Ok::<crate::specs::Part2DecodedLayoutTile, crate::DecodeError>(
                            crate::specs::Part2DecodedLayoutTile {
                                prepared: initial_prepared + post,
                                counters: decoded.counters,
                                mct_work,
                            },
                        )
                    }))
                && match discard {
                    None => true,
                    Some(d) => forall|initial_prepared: Seq<crate::specs::Part1AssemblyTile>, mct_work: u64, discarded: u8|
                        crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).0.is_ok() ==> ({
                            let post = crate::specs::part1_prepared_standard_transform(raw_tiles, metadata.standard).1;
                            #[trigger] crate::specs::part2_trailer_tile_value(
                                size, tile, codestream::tile_parts_owned_view(parts@),
                                codestream::codestream_profile_capabilities(profile), d, limits,
                                initial_prepared, initial, mct_work, discarded,
                            ) == Ok::<(crate::specs::Part2DecodedLayoutTile, u8), crate::DecodeError>((
                                crate::specs::Part2DecodedLayoutTile {
                                    prepared: initial_prepared + post,
                                    counters: decoded.counters,
                                    mct_work,
                                },
                                discarded,
                            ))
                        }),
                }
        },
    },
))]
#[allow(clippy::too_many_arguments)]
pub(super) fn try_decode_tile_i32<'data>(
    size: &ImageSize,
    tile: u16,
    parts: &[TilePartPayload<'data>],
    profile: &codestream::CodestreamProfile,
    discard: Option<u8>,
    metadata: &TileDecodeMetadata<'_, 'data>,
    limits: &ResourceLimits,
    initial: (u64, u64, u64),
) -> Option<DecodedTileI32> {
    let mut tile_scratch = CompactTileScratch::new();
    try_decode_tile_i32_into(
        size,
        tile,
        parts,
        profile,
        discard,
        metadata,
        &mut tile_scratch,
        limits,
        initial,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tier1::{SubbandOrientation, Tier1CodeBlockDecoder, decode_compact_legacy_scratch};

    #[test]
    fn scratch_compact_legacy_matches_wide_decoder_and_reuses_buffer() {
        let limits = ResourceLimits::default();
        let style = Tier1CodingStyle::default();
        let input = [0x84_u8, 0x3f, 0x00, 0xff, 0x7f, 0x12, 0x55];
        let mut scratch = Vec::new();
        let mut peak_cap = 0_usize;
        for (w, h, bp, passes) in [(8_u16, 8_u16, 6_u16, 16_u32), (16, 16, 5, 7), (4, 4, 4, 1)] {
            let (ok, next_scratch) = decode_compact_legacy_scratch(
                w,
                h,
                bp,
                0,
                false,
                74,
                SubbandOrientation::Ll,
                style,
                &input,
                passes,
                scratch,
                &limits,
            );
            scratch = next_scratch;
            assert!(ok);
            assert_eq!(scratch.len(), usize::from(w) * usize::from(h));
            if w == 16 {
                peak_cap = scratch.capacity();
            } else if w == 4 {
                assert_eq!(scratch.capacity(), peak_cap);
            }
            let mut wide =
                Tier1CodeBlockDecoder::new(w, h, bp, SubbandOrientation::Ll, style).unwrap();
            wide.decode_segment(&input, passes as u8, &limits).unwrap();
            for (idx, &word) in scratch.iter().enumerate() {
                let coeff = wide.plane().coefficients()[idx];
                let sig = (word & (1_u64 << 38)) != 0;
                let neg = (word & (1_u64 << 39)) != 0;
                let mag = word & u64::from(u32::MAX);
                assert_eq!(sig, coeff.significant);
                assert_eq!(neg, coeff.negative);
                assert_eq!(mag, coeff.magnitude);
            }
        }
    }

    #[test]
    fn private_legacy_eligibility_gates_small_tiles_and_non_standard_styles() {
        let mut style = Tier1CodingStyle::default();
        assert!(style_eligible(style, false));
        assert!(!style_eligible(style, true));
        style.selective_arithmetic_coding_bypass = true;
        assert!(!style_eligible(style, false));
        style = Tier1CodingStyle::default();
        style.predictable_termination = true;
        assert!(!style_eligible(style, false));
        style = Tier1CodingStyle::default();
        style.reset_contexts = true;
        assert!(!style_eligible(style, false));
        style = Tier1CodingStyle::default();
        style.block_coding = Tier1BlockCoding::HighThroughput;
        assert!(!style_eligible(style, true));
        style.force_high_throughput = true;
        assert!(style_eligible(style, true));
    }

    fn minimal_32x32_legacy_codestream() -> Vec<u8> {
        let mut out = Vec::new();
        // SOC
        out.extend_from_slice(&[0xff, 0x4f]);
        // SIZ: 32x32, 1 component, 8-bit unsigned
        out.extend_from_slice(&[0xff, 0x51, 0x00, 0x29]);
        out.extend_from_slice(&0_u16.to_be_bytes()); // Rsiz
        out.extend_from_slice(&32_u32.to_be_bytes()); // Xsiz
        out.extend_from_slice(&32_u32.to_be_bytes()); // Ysiz
        out.extend_from_slice(&0_u32.to_be_bytes()); // XOsiz
        out.extend_from_slice(&0_u32.to_be_bytes()); // YOsiz
        out.extend_from_slice(&32_u32.to_be_bytes()); // XTsiz
        out.extend_from_slice(&32_u32.to_be_bytes()); // YTsiz
        out.extend_from_slice(&0_u32.to_be_bytes()); // XTOsiz
        out.extend_from_slice(&0_u32.to_be_bytes()); // YTOsiz
        out.extend_from_slice(&1_u16.to_be_bytes()); // Csiz
        out.extend_from_slice(&[0x07, 0x01, 0x01]); // 8-bit unsigned, XRsiz=1, YRsiz=1
        // COD: LRCP, 1 layer, no MCT, 1 decomposition level, 32x32 code-blocks, 5/3 reversible
        out.extend_from_slice(&[
            0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x01, 0x03, 0x03, 0x00, 0x01,
        ]);
        // QCD: no quantization (reversible), 1 guard bit, 4 subbands (LL1, HL1, LH1, HH1)
        out.extend_from_slice(&[0xff, 0x5c, 0x00, 0x07, 0x20, 0x40, 0x48, 0x48, 0x50]);
        // SOT + SOD + 2 empty packets (res 0, res 1) + EOC
        // Psot = 12 (SOT) + 2 (SOD) + 2 (packets) = 16
        out.extend_from_slice(&[
            0xff, 0x90, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x01,
        ]);
        out.extend_from_slice(&[0xff, 0x93, 0x00, 0x00]);
        out.extend_from_slice(&[0xff, 0xd9]);
        out
    }

    #[test]
    fn private_legacy_admits_zero_discard_selection_for_pdfium_paths() {
        let bytes = minimal_32x32_legacy_codestream();
        let options = crate::DecodeOptions::default();
        let limits = options.limits();
        let layout = codestream::parse_layout(&bytes, limits).unwrap();
        let size = &layout.info.image_size;
        let profile = &layout.info.profile;
        let parts = &layout.tile_parts;

        assert!(eligible(size, 0, parts, profile, None));
        assert!(eligible(size, 0, parts, profile, Some(0)));
        assert!(eligible(size, 0, parts, profile, Some(1)));

        for discard in [Some(0_u8), Some(1_u8)] {
            let metadata = crate::decode::execution::prepare_tile_decode_metadata(
                parts,
                size.components,
                discard,
            )
            .unwrap();
            let decoded_tile = try_decode(
                size,
                0,
                parts,
                profile,
                discard,
                &metadata,
                limits,
                Vec::new(),
                (0, 0, 0),
                0,
            );
            assert!(decoded_tile.is_ok());
        }

        let full = crate::decode_codestream(&bytes, &options).unwrap();
        let selected_zero = crate::decode_codestream_selected(
            &bytes,
            &options,
            &crate::DecodeSelection::full_image().with_discard_levels(0),
        )
        .unwrap();
        assert_eq!(full, selected_zero);

        let pdf_compat = crate::decode_pdf_compatible(
            &bytes,
            &options,
            &crate::DecodeSelection::full_image().with_discard_levels(0),
        )
        .unwrap();
        assert_eq!(full, pdf_compat.image);

        let reduced_sel = crate::decode_codestream_selected(
            &bytes,
            &options,
            &crate::DecodeSelection::full_image().with_discard_levels(1),
        )
        .unwrap();
        let reduced_pdf = crate::decode_pdf_compatible(
            &bytes,
            &options,
            &crate::DecodeSelection::full_image().with_discard_levels(1),
        )
        .unwrap();
        assert_eq!(reduced_sel.width(), 16);
        assert_eq!(reduced_sel.height(), 16);
        assert_eq!(reduced_sel, reduced_pdf.image);
    }

    #[test]
    fn private_legacy_collapses_multilayer_contributions_bit_exact() {
        // 32x32 single-component 5/3 reversible, 0 decomp levels (1 LL0 code-block), 2 layers.
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&[0xff, 0x4f]); // SOC
        bytes.extend_from_slice(&[0xff, 0x51, 0x00, 0x29]); // SIZ
        bytes.extend_from_slice(&0_u16.to_be_bytes());
        bytes.extend_from_slice(&32_u32.to_be_bytes());
        bytes.extend_from_slice(&32_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&32_u32.to_be_bytes());
        bytes.extend_from_slice(&32_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&0_u32.to_be_bytes());
        bytes.extend_from_slice(&1_u16.to_be_bytes());
        bytes.extend_from_slice(&[0x07, 0x01, 0x01]);
        // COD: LRCP, 2 layers, no MCT, 0 decomp levels, 32x32 cb, style=0, 5/3 reversible
        bytes.extend_from_slice(&[
            0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x03, 0x03, 0x00, 0x01,
        ]);
        // QCD: reversible, 1 guard bit, 1 subband (LL0 exp=8 => 0x40)
        bytes.extend_from_slice(&[0xff, 0x5c, 0x00, 0x04, 0x20, 0x40]);
        // Packet 0 (layer 0): present=1, incl=1 (0b1), zbp=0 (0b1), passes=1 (0b0), lblock+0 (0b0), len=2 (0b010)
        // bits: 1 1 1 0 0 010 => 0xe2, body=[0x12, 0x34]
        // Packet 1 (layer 1): present=1, incl=1, passes=1 (0b0), lblock+0 (0b0), len=2 (0b010)
        // bits: 1 1 0 0 010 0 => 0xc4, body=[0x56, 0x78]
        let tile_data = [0xe2_u8, 0x12, 0x34, 0xc4, 0x56, 0x78];
        let psot = (12 + 2 + tile_data.len()) as u32;
        bytes.extend_from_slice(&[0xff, 0x90, 0x00, 0x0a, 0x00, 0x00]);
        bytes.extend_from_slice(&psot.to_be_bytes());
        bytes.extend_from_slice(&[0x00, 0x01, 0xff, 0x93]);
        bytes.extend_from_slice(&tile_data);
        bytes.extend_from_slice(&[0xff, 0xd9]);

        let options = crate::DecodeOptions::default();
        let limits = options.limits();
        let layout = codestream::parse_layout(&bytes, limits).unwrap();
        let size = &layout.info.image_size;
        let profile = &layout.info.profile;
        let parts = &layout.tile_parts;
        assert!(eligible(size, 0, parts, profile, Some(0)));

        let metadata =
            crate::decode::execution::prepare_tile_decode_metadata(parts, size.components, Some(0))
                .unwrap();
        let fast = try_decode(
            size,
            0,
            parts,
            profile,
            Some(0),
            &metadata,
            limits,
            Vec::new(),
            (0, 0, 0),
            0,
        );
        assert!(fast.is_ok());
        let fast = fast.unwrap();

        // Compare directly against baseline plan+decode path.
        let plan = crate::decode::planning::plan_progression_tile_at_selected(
            size,
            0,
            metadata.first.coding_style,
            &metadata.first.component_coding_styles,
            &metadata.first.component_quantizations,
            &metadata.first.roi_shifts,
            0,
            profile.part15_allows_multiple_ht_sets(),
            profile.part15_magnitude_bound(),
            profile.part15_requires_all_ht_blocks(),
            true,
            limits,
        )
        .unwrap();
        let baseline = crate::decode::execution::decode_planned_tile_components(
            plan,
            parts,
            metadata.first,
            size,
            metadata.standard,
            Some(&metadata.resolution_counts),
            limits,
            Vec::new(),
            0,
        )
        .unwrap();
        assert_eq!(fast.prepared, baseline.prepared);
    }

    #[test]
    fn private_legacy_decodes_ht_compact_bit_exact_and_supports_discard() {
        // Real 256x256 5-level HT-only codestream (266 bytes, single-layer 5/3 lossless)
        // so full-resolution (discard=None/Some(0)) and reduced-resolution (discard=Some(1), Some(2))
        // paths are verified bit-exact without external fixture file I/O.
        let bytes: &[u8] = &[
            0xff, 0x4f, 0xff, 0x51, 0x00, 0x29, 0x40, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
            0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00,
            0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
            0x07, 0x01, 0x01, 0xff, 0x50, 0x00, 0x08, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0xff,
            0x52, 0x00, 0x0c, 0x00, 0x02, 0x00, 0x01, 0x00, 0x05, 0x04, 0x04, 0x40, 0x01, 0xff,
            0x5c, 0x00, 0x13, 0x20, 0x48, 0x50, 0x50, 0x50, 0x50, 0x50, 0x50, 0x50, 0x50, 0x50,
            0x50, 0x50, 0x50, 0x48, 0x48, 0x48, 0xff, 0x64, 0x00, 0x17, 0x00, 0x01, 0x4f, 0x70,
            0x65, 0x6e, 0x4a, 0x50, 0x48, 0x20, 0x56, 0x65, 0x72, 0x20, 0x30, 0x2e, 0x33, 0x33,
            0x2e, 0x30, 0x2e, 0xff, 0x90, 0x00, 0x0a, 0x00, 0x00, 0x00, 0x00, 0x00, 0x95, 0x00,
            0x01, 0xff, 0x93, 0xc0, 0x2f, 0x4f, 0xff, 0x7b, 0xf7, 0xef, 0xf7, 0xf9, 0xfc, 0xfd,
            0x5e, 0xaf, 0xcf, 0xe7, 0xb1, 0xd8, 0x7b, 0x9f, 0x9f, 0x7f, 0xbf, 0xd7, 0xeb, 0xf3,
            0x79, 0x3c, 0xfe, 0x7e, 0xb7, 0x5a, 0xeb, 0x7b, 0x7d, 0xfd, 0x7c, 0x1e, 0x8f, 0xbf,
            0xdf, 0xed, 0xf6, 0x7a, 0x9d, 0x4a, 0x9d, 0x67, 0xf1, 0x71, 0xef, 0x57, 0xbb, 0xb5,
            0x5e, 0xa5, 0x53, 0xe7, 0x53, 0xa9, 0x2c, 0xfe, 0x03, 0xd7, 0xaf, 0xd6, 0x5f, 0xd7,
            0xaf, 0xd6, 0x5f, 0xd7, 0xaf, 0xd6, 0x5c, 0x00, 0x00, 0xc6, 0x00, 0x00, 0x31, 0xb5,
            0x01, 0xc0, 0x15, 0x10, 0x05, 0x48, 0x00, 0xe7, 0xd4, 0xf4, 0xf4, 0xf2, 0x77, 0x00,
            0x02, 0xfe, 0xfd, 0x87, 0xef, 0xdf, 0xec, 0xb7, 0x00, 0xc0, 0x15, 0x70, 0x05, 0x60,
            0x00, 0x00, 0xf9, 0xff, 0x02, 0x94, 0xa5, 0x29, 0x4b, 0xe9, 0x00, 0x00, 0x00, 0xff,
            0x78, 0x63, 0xae, 0xba, 0xeb, 0xae, 0xba, 0x9a, 0x00, 0x00, 0x00, 0x00, 0xff, 0xd9,
        ];

        let options = crate::DecodeOptions::default();
        let limits = options.limits();
        let layout = codestream::parse_layout(bytes, limits).unwrap();
        let size = &layout.info.image_size;
        let profile = &layout.info.profile;
        let parts = &layout.tile_parts;

        for discard in [None, Some(0_u8), Some(1_u8), Some(2_u8)] {
            assert!(eligible(size, 0, parts, profile, discard));
            let metadata = crate::decode::execution::prepare_tile_decode_metadata(
                parts,
                size.components,
                discard,
            )
            .unwrap();
            let fast = try_decode(
                size,
                0,
                parts,
                profile,
                discard,
                &metadata,
                limits,
                Vec::new(),
                (0, 0, 0),
                0,
            )
            .expect("compact HT path must admit single-layer HT tile");

            let plan = crate::decode::planning::plan_progression_tile_at_selected(
                size,
                0,
                metadata.first.coding_style,
                &metadata.first.component_coding_styles,
                &metadata.first.component_quantizations,
                &metadata.first.roi_shifts,
                discard.unwrap_or(0),
                profile.part15_allows_multiple_ht_sets(),
                profile.part15_magnitude_bound(),
                profile.part15_requires_all_ht_blocks(),
                true,
                limits,
            )
            .unwrap();
            let max_res = discard.map(|_| metadata.resolution_counts.as_slice());
            let baseline = crate::decode::execution::decode_planned_tile_components(
                plan,
                parts,
                metadata.first,
                size,
                metadata.standard,
                max_res,
                limits,
                Vec::new(),
                0,
            )
            .unwrap();
            assert_eq!(fast.prepared, baseline.prepared);
        }
    }

    #[test]
    fn private_legacy_mallat_matches_baseline_across_5_3_and_9_7_and_discard() {
        let build_codestream = |reversible: bool| -> Vec<u8> {
            let mut bytes = Vec::new();
            bytes.extend_from_slice(&[0xff, 0x4f]); // SOC
            bytes.extend_from_slice(&[0xff, 0x51, 0x00, 0x29]); // SIZ: 32x32, 1 comp, 8-bit
            bytes.extend_from_slice(&0_u16.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&1_u16.to_be_bytes());
            bytes.extend_from_slice(&[0x07, 0x01, 0x01]);
            // COD: LRCP, 1 layer, no MCT, 2 decomp levels, 32x32 cb, style=0, transform=1(5/3) or 0(9/7)
            let transform = if reversible { 0x01_u8 } else { 0x00_u8 };
            bytes.extend_from_slice(&[
                0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x01, 0x00, 0x02, 0x03, 0x03, 0x00,
                transform,
            ]);
            if reversible {
                // QCD: reversible, 1 guard bit, 7 subbands (LL2 + 3*2)
                bytes.extend_from_slice(&[
                    0xff, 0x5c, 0x00, 0x0a, 0x20, 0x40, 0x48, 0x48, 0x50, 0x48, 0x48, 0x50,
                ]);
            } else {
                // QCD: scalar expounded (0x22 = 1 guard bit, style 2), 7 subbands * 2 bytes
                bytes.extend_from_slice(&[0xff, 0x5c, 0x00, 0x11, 0x22]);
                for &(exp, mant) in &[
                    (9_u16, 128_u16),
                    (9, 256),
                    (9, 256),
                    (8, 512),
                    (8, 256),
                    (8, 256),
                    (7, 512),
                ] {
                    let word = (exp << 11) | mant;
                    bytes.extend_from_slice(&word.to_be_bytes());
                }
            }
            // 3 packets (res 0 LL2, res 1 HL2/LH2/HH2, res 2 HL1/LH1/HH1):
            // Res 0 packet: present=1, incl=1, zbp=0(1), passes=1(0), lblock+0(0), len=2(010) => 0xe2 + [0x2a, 0x55]
            // Res 1 packet: present=1, HL2 incl=1 zbp=0 passes=1 lblock+0 len=2, LH2 incl=0, HH2 incl=0 =>
            //   bits: 1 (present) 1 (HL2 incl) 1 (zbp=0) 0 (1 pass) 0 (lblock+0) 010 (len=2) | 0 (LH2) 0 (HH2) 000000 => 0xe2, 0x00 + [0x11, 0x33]
            // Res 2 packet: empty packet (0x00) so res 2 detail bands are all zero!
            let tile_data = [0xe2_u8, 0x2a, 0x55, 0xe2, 0x00, 0x11, 0x33, 0x00];
            let psot = (12 + 2 + tile_data.len()) as u32;
            bytes.extend_from_slice(&[0xff, 0x90, 0x00, 0x0a, 0x00, 0x00]);
            bytes.extend_from_slice(&psot.to_be_bytes());
            bytes.extend_from_slice(&[0x00, 0x01, 0xff, 0x93]);
            bytes.extend_from_slice(&tile_data);
            bytes.extend_from_slice(&[0xff, 0xd9]);
            bytes
        };

        let options = crate::DecodeOptions::default();
        let limits = options.limits();
        for reversible in [true, false] {
            let cs = build_codestream(reversible);
            let layout = codestream::parse_layout(&cs, limits).unwrap();
            let size = &layout.info.image_size;
            let profile = &layout.info.profile;
            let parts = &layout.tile_parts;

            for discard in [None, Some(0_u8), Some(1_u8)] {
                assert!(eligible(size, 0, parts, profile, discard));
                let metadata = crate::decode::execution::prepare_tile_decode_metadata(
                    parts,
                    size.components,
                    discard,
                )
                .unwrap();
                let mut plan = plan_private_legacy_tile(
                    size,
                    0,
                    metadata.first,
                    discard.unwrap_or(0),
                    profile.part15_allows_multiple_ht_sets(),
                    profile.part15_magnitude_bound(),
                    profile.part15_requires_all_ht_blocks(),
                    limits,
                )
                .expect("tile must plan for private legacy Mallat path");
                let max_res = discard.map(|_| metadata.resolution_counts.as_slice());
                assert!(collect_private_legacy_packets(
                    parts,
                    &plan.grid,
                    &mut plan.precincts,
                    &mut plan.blocks,
                    max_res,
                    limits,
                ));

                let mut scratch = Vec::new();
                let mut concat_buf = Vec::new();
                let mut ht_scratch = HtCompactScratch::new();
                let mut fast_scratch = FastLegacyScratch::new();
                let mut dwt_scratch = FastDwtScratch::new();
                let mut mallat_prepared = Vec::new();
                for (ci, comp) in plan.components.iter().enumerate() {
                    let (fast_comp, next_scratch) =
                        crate::decode::private_legacy_mallat::reconstruct_private_legacy_component_mallat(
                            comp,
                            plan.component_block_starts[ci],
                            metadata.first,
                            &plan.precincts,
                            &plan.blocks,
                            scratch,
                            &mut concat_buf,
                            &mut ht_scratch,
                            &mut fast_scratch,
                            &mut dwt_scratch,
                            limits,
                        );
                    scratch = next_scratch;
                    mallat_prepared
                        .push(fast_comp.expect("Mallat i32 path must succeed on standard tile"));
                }

                let baseline_plan = crate::decode::planning::plan_progression_tile_at_selected(
                    size,
                    0,
                    metadata.first.coding_style,
                    &metadata.first.component_coding_styles,
                    &metadata.first.component_quantizations,
                    &metadata.first.roi_shifts,
                    discard.unwrap_or(0),
                    profile.part15_allows_multiple_ht_sets(),
                    profile.part15_magnitude_bound(),
                    profile.part15_requires_all_ht_blocks(),
                    true,
                    limits,
                )
                .unwrap();
                let baseline = crate::decode::execution::decode_planned_tile_components(
                    baseline_plan,
                    parts,
                    metadata.first,
                    size,
                    metadata.standard,
                    max_res,
                    limits,
                    Vec::new(),
                    0,
                )
                .unwrap();
                let mut mct_work = 0_u64;
                finish_prepared_tile(
                    &mut mallat_prepared,
                    size,
                    None,
                    metadata.standard,
                    limits,
                    &mut mct_work,
                )
                .unwrap();
                assert_eq!(mallat_prepared, baseline.prepared);
            }
        }
    }

    #[test]
    fn private_legacy_rescues_multilayer_ff80_in_first_extra_and_boundary() {
        let build_3layer_codestream = |b0: &[u8], b1: &[u8], b2: &[u8]| -> Vec<u8> {
            assert!(b0.len() <= 7 && b1.len() <= 7 && b2.len() <= 7);
            let mut bytes = Vec::new();
            bytes.extend_from_slice(&[0xff, 0x4f]); // SOC
            bytes.extend_from_slice(&[0xff, 0x51, 0x00, 0x29]); // SIZ: 32x32, 1 comp, 8-bit
            bytes.extend_from_slice(&0_u16.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&1_u16.to_be_bytes());
            bytes.extend_from_slice(&[0x07, 0x01, 0x01]);
            // COD: LRCP, 3 layers, no MCT, 0 decomp levels, 32x32 cb, style=0, 5/3 reversible
            bytes.extend_from_slice(&[
                0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x03, 0x03, 0x00, 0x01,
            ]);
            // QCD: reversible, 1 guard bit, 1 subband (LL0 exp=8 => 0x40)
            bytes.extend_from_slice(&[0xff, 0x5c, 0x00, 0x04, 0x20, 0x40]);
            let mut tile_data = Vec::new();
            // Layer 0: 1(present) 1(incl) 1(zbp=0) 0(1 pass) 0(lblock+0) len(3 bits)
            tile_data.push(0xe0_u8 | (b0.len() as u8));
            tile_data.extend_from_slice(b0);
            // Layer 1: 1(present) 1(incl) 0(1 pass) 0(lblock+0) len(3 bits) 0(pad)
            tile_data.push(0xc0_u8 | ((b1.len() as u8) << 1));
            tile_data.extend_from_slice(b1);
            // Layer 2: 1(present) 1(incl) 0(1 pass) 0(lblock+0) len(3 bits) 0(pad)
            tile_data.push(0xc0_u8 | ((b2.len() as u8) << 1));
            tile_data.extend_from_slice(b2);
            let psot = (12 + 2 + tile_data.len()) as u32;
            bytes.extend_from_slice(&[0xff, 0x90, 0x00, 0x0a, 0x00, 0x00]);
            bytes.extend_from_slice(&psot.to_be_bytes());
            bytes.extend_from_slice(&[0x00, 0x01, 0xff, 0x93]);
            bytes.extend_from_slice(&tile_data);
            bytes.extend_from_slice(&[0xff, 0xd9]);
            bytes
        };

        let cases: [(&str, [&[u8]; 3], usize); 3] = [
            // (a) 0xFF 0x80 inside first.body
            (
                "first_body",
                [&[0xff, 0x80, 0x12], &[0x34, 0x56], &[0x78, 0x9a]],
                0,
            ),
            // (b) 0xFF 0x85 inside extra[1].body (first 2 layers clean => safe_prefix_len == 2)
            (
                "extra_body",
                [&[0x12, 0x34], &[0x56, 0x78], &[0xff, 0x85, 0x12]],
                2,
            ),
            // (c) 0xFF 0x8F split across first.body / extra[0].body boundary
            ("boundary", [&[0x12, 0xff], &[0x8f, 0x34], &[0x56, 0x78]], 1),
        ];

        let options = crate::DecodeOptions::default();
        let limits = options.limits();
        for (label, [b0, b1, b2], expected_safe_prefix) in cases {
            let cs = build_3layer_codestream(b0, b1, b2);
            let layout = codestream::parse_layout(&cs, limits).unwrap();
            let size = &layout.info.image_size;
            let profile = &layout.info.profile;
            let parts = &layout.tile_parts;
            let metadata = crate::decode::execution::prepare_tile_decode_metadata(
                parts,
                size.components,
                None,
            )
            .unwrap();

            let mut plan = plan_private_legacy_tile(
                size,
                0,
                metadata.first,
                0,
                profile.part15_allows_multiple_ht_sets(),
                profile.part15_magnitude_bound(),
                profile.part15_requires_all_ht_blocks(),
                limits,
            )
            .expect("tile must plan");
            assert!(
                collect_private_legacy_packets(
                    parts,
                    &plan.grid,
                    &mut plan.precincts,
                    &mut plan.blocks,
                    None,
                    limits,
                ),
                "collect_private_legacy_packets must succeed for {label}"
            );
            assert_eq!(plan.blocks.len(), 1);
            assert_ne!(
                plan.blocks[0].safe_prefix_state,
                u8::MAX,
                "collapse_safe must be false for {label}"
            );
            assert_eq!(
                usize::from(plan.blocks[0].safe_prefix_state),
                expected_safe_prefix,
                "unexpected safe_prefix_state for {label}"
            );

            let fast = try_decode(
                size,
                0,
                parts,
                profile,
                None,
                &metadata,
                limits,
                Vec::new(),
                (0, 0, 0),
                0,
            )
            .expect("try_decode must stay on private legacy path");

            let baseline_plan = crate::decode::planning::plan_progression_tile_at_selected(
                size,
                0,
                metadata.first.coding_style,
                &metadata.first.component_coding_styles,
                &metadata.first.component_quantizations,
                &metadata.first.roi_shifts,
                0,
                profile.part15_allows_multiple_ht_sets(),
                profile.part15_magnitude_bound(),
                profile.part15_requires_all_ht_blocks(),
                true,
                limits,
            )
            .unwrap();
            let baseline = crate::decode::execution::decode_planned_tile_components(
                baseline_plan,
                parts,
                metadata.first,
                size,
                metadata.standard,
                None,
                limits,
                Vec::new(),
                0,
            )
            .unwrap();
            assert_eq!(
                fast.prepared, baseline.prepared,
                "bit-exact mismatch for {label}"
            );
        }
    }

    #[test]
    fn private_legacy_multilayer_ff80_matches_baseline_with_discard() {
        let build_2level_3layer_codestream = |reversible: bool| -> Vec<u8> {
            let mut bytes = Vec::new();
            bytes.extend_from_slice(&[0xff, 0x4f]); // SOC
            bytes.extend_from_slice(&[0xff, 0x51, 0x00, 0x29]); // SIZ: 32x32, 1 comp, 8-bit
            bytes.extend_from_slice(&0_u16.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&32_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&0_u32.to_be_bytes());
            bytes.extend_from_slice(&1_u16.to_be_bytes());
            bytes.extend_from_slice(&[0x07, 0x01, 0x01]);
            // COD: LRCP, 3 layers, no MCT, 2 decomp levels, 32x32 cb, style=0
            let transform = if reversible { 0x01_u8 } else { 0x00_u8 };
            bytes.extend_from_slice(&[
                0xff, 0x52, 0x00, 0x0c, 0x00, 0x00, 0x00, 0x03, 0x00, 0x02, 0x03, 0x03, 0x00,
                transform,
            ]);
            if reversible {
                bytes.extend_from_slice(&[
                    0xff, 0x5c, 0x00, 0x0a, 0x20, 0x40, 0x48, 0x48, 0x50, 0x48, 0x48, 0x50,
                ]);
            } else {
                bytes.extend_from_slice(&[
                    0xff, 0x5c, 0x00, 0x11, 0x22, 0x40, 0x00, 0x48, 0x00, 0x48, 0x00, 0x50, 0x00,
                    0x48, 0x00, 0x48, 0x00, 0x50, 0x00,
                ]);
            }
            // LRCP: 3 layers x 3 resolutions = 9 packets.
            // Layer 0: res 0 LL2 has 0xFF 0x80 in first.body; res 1 HL2 ends with 0xFF; res 2 empty.
            // Layer 1: res 0 LL2 adds 2 bytes; res 1 HL2 starts with 0x8A (boundary 0xFF 0x8A); res 2 empty.
            // Layer 2: res 0 LL2 adds 2 bytes; res 1 HL2 adds 2 bytes; res 2 empty.
            let tile_data = [
                // Layer 0: res 0, res 1, res 2
                0xe3_u8, 0xff, 0x80, 0x2a, 0xe2, 0x00, 0x11, 0xff, 0x00,
                // Layer 1: res 0, res 1, res 2
                0xc4, 0x55, 0x33, 0xc4, 0x00, 0x8a, 0x42, 0x00,
                // Layer 2: res 0, res 1, res 2
                0xc4, 0x77, 0x88, 0xc4, 0x00, 0x12, 0x34, 0x00,
            ];
            let psot = (12 + 2 + tile_data.len()) as u32;
            bytes.extend_from_slice(&[0xff, 0x90, 0x00, 0x0a, 0x00, 0x00]);
            bytes.extend_from_slice(&psot.to_be_bytes());
            bytes.extend_from_slice(&[0x00, 0x01, 0xff, 0x93]);
            bytes.extend_from_slice(&tile_data);
            bytes.extend_from_slice(&[0xff, 0xd9]);
            bytes
        };

        let options = crate::DecodeOptions::default();
        let limits = options.limits();
        for reversible in [true, false] {
            let cs = build_2level_3layer_codestream(reversible);
            let layout = codestream::parse_layout(&cs, limits).unwrap();
            let size = &layout.info.image_size;
            let profile = &layout.info.profile;
            let parts = &layout.tile_parts;
            for discard in [None, Some(0_u8), Some(1_u8), Some(2_u8)] {
                let metadata = crate::decode::execution::prepare_tile_decode_metadata(
                    parts,
                    size.components,
                    discard,
                )
                .unwrap();
                let fast = try_decode(
                    size,
                    0,
                    parts,
                    profile,
                    discard,
                    &metadata,
                    limits,
                    Vec::new(),
                    (0, 0, 0),
                    0,
                )
                .expect(
                    "try_decode must rescue multi-layer 0xFF 0x80..=0x8F across discard levels",
                );

                let baseline_plan = crate::decode::planning::plan_progression_tile_at_selected(
                    size,
                    0,
                    metadata.first.coding_style,
                    &metadata.first.component_coding_styles,
                    &metadata.first.component_quantizations,
                    &metadata.first.roi_shifts,
                    discard.unwrap_or(0),
                    profile.part15_allows_multiple_ht_sets(),
                    profile.part15_magnitude_bound(),
                    profile.part15_requires_all_ht_blocks(),
                    true,
                    limits,
                )
                .unwrap();
                let max_res = discard.map(|_| metadata.resolution_counts.as_slice());
                let baseline = crate::decode::execution::decode_planned_tile_components(
                    baseline_plan,
                    parts,
                    metadata.first,
                    size,
                    metadata.standard,
                    max_res,
                    limits,
                    Vec::new(),
                    0,
                )
                .unwrap();
                assert_eq!(fast.prepared, baseline.prepared);
            }
        }
    }
}
