use super::private_legacy::{decode_private_legacy_block_compact, gather_private_legacy_body};
use super::reconstruction::fused::{compact_words_magnitude, compact_words_negative};
use super::{
    PlannedTileComponent, PreparedTileComponent, ProgressionCodeBlockPlacement, ResourceLimits,
    SubbandGeometry, TilePartPayload, WaveletTransform, codestream,
};
use crate::codestream::DecompositionDirection;
use crate::packet::{PrivateLegacyBlock, PrivateLegacyPrecinct};
#[cfg(verus_keep_ghost)]
use crate::packet::{
    private_legacy_blocks_fields_ok, private_legacy_blocks_valid, private_legacy_blocks_view,
    private_legacy_precincts_layout_ok, private_legacy_precincts_logical,
    private_legacy_slot_decoders,
};
use crate::tier1::{
    FastLegacyDirectStatus, FastLegacyScratch, HtCompactScratch, Tier1BlockCoding,
    decode_compact_ht_cleanup_scratch, decode_fast_ht_cleanup_to_i32_plane,
    try_decode_fast_legacy_discard, try_decode_fast_legacy_to_i32_plane,
};
use crate::transform::{
    FastDwtScratch, MAX_5_3_1D_INPUT, MAX_9_7_1D_INPUT, inverse_level_in_place_i32,
    quantization_step_q16, quantize_bounded_magnitude,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
struct MallatBand {
    x: u32,
    y: u32,
    width: u32,
    height: u32,
    prec_x: u32,
    prec_y: u32,
    prec_w: u32,
    prec_h: u32,
    cur_x: u32,
    cur_y: u32,
    row_h: u32,
    nonzero: bool,
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn mallat_rects_disjoint(a: MallatBand, b: MallatBand) -> bool {
    a.width == 0 || a.height == 0 || b.width == 0 || b.height == 0
        || a.x as nat + a.width as nat <= b.x as nat
        || b.x as nat + b.width as nat <= a.x as nat
        || a.y as nat + a.height as nat <= b.y as nat
        || b.y as nat + b.height as nat <= a.y as nat
}

spec fn mallat_cursor_fresh(b: MallatBand) -> bool {
    b.prec_x == 0 && b.prec_y == 0 && b.prec_w == 0 && b.prec_h == 0
        && b.cur_x == 0 && b.cur_y == 0 && b.row_h == 0
}

spec fn mallat_cursor_valid(b: MallatBand) -> bool {
    if b.width == 0 || b.height == 0 {
        mallat_cursor_fresh(b)
    } else {
        b.prec_x <= b.width
            && b.prec_y <= b.height
            && (b.prec_x == 0 ==> b.prec_h == 0)
            && (b.prec_x > 0 ==> b.prec_h > 0 && b.prec_y as nat + b.prec_h as nat <= b.height as nat)
            && b.prec_x <= b.cur_x && b.cur_x <= b.width
            && b.prec_y <= b.cur_y && b.cur_y <= b.height
            && (b.cur_y == b.prec_y ==> b.prec_w == 0)
            && (b.cur_y > b.prec_y ==>
                b.prec_w > 0
                    && b.prec_x as nat + b.prec_w as nat <= b.width as nat
                    && b.cur_x as nat <= b.prec_x as nat + b.prec_w as nat)
            && (b.cur_x == b.prec_x ==> b.row_h == 0)
            && (b.cur_x > b.prec_x ==>
                b.row_h > 0
                    && b.cur_y as nat + b.row_h as nat <= b.height as nat
                    && (b.prec_x > 0 ==> b.cur_y as nat + b.row_h as nat <= b.prec_y as nat + b.prec_h as nat))
    }
}

spec fn mallat_cell_visited(b: MallatBand, r: int, c: int) -> bool {
    r < b.prec_y as int
        || (r < b.prec_y as int + b.prec_h as int && c < b.prec_x as int)
        || (r < b.cur_y as int && b.prec_x as int <= c && c < b.prec_x as int + b.prec_w as int)
        || (r < b.cur_y as int + b.row_h as int && b.prec_x as int <= c && c < b.cur_x as int)
}

spec fn mallat_band_complete(b: MallatBand) -> bool {
    b.width == 0 || b.height == 0
        || (b.cur_x == b.width
            && (b.cur_y == b.prec_y || b.prec_x as nat + b.prec_w as nat == b.width as nat)
            && (b.prec_x == 0 || b.cur_y as nat + b.row_h as nat == b.prec_y as nat + b.prec_h as nat)
            && b.cur_y as nat + b.row_h as nat == b.height as nat)
}

spec fn mallat_visited(b: MallatBand) -> Seq<bool> {
    Seq::new((b.width as nat) * (b.height as nat), |idx: int| {
        let r = idx / (b.width as int);
        let c = idx % (b.width as int);
        mallat_cell_visited(b, r, c)
    })
}

spec fn mallat_working_band(
    plane: Seq<i32>,
    stride: nat,
    b: MallatBand,
    fraction: u8,
) -> crate::specs::Part1WorkingSubbandModel {
    (
        b.width,
        b.height,
        fraction,
        crate::specs::fast_dwt_region(plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat),
        mallat_visited(b),
    )
}

spec fn mallat_working_bands(
    plane: Seq<i32>,
    stride: nat,
    bands: Seq<MallatBand>,
    fraction: u8,
) -> Seq<crate::specs::Part1WorkingSubbandModel> {
    Seq::new(bands.len(), |i: int| mallat_working_band(plane, stride, bands[i], fraction))
}

spec fn mallat_unvisited_zero(plane: Seq<i32>, stride: nat, b: MallatBand) -> bool {
    forall|r: int, c: int|
        0 <= r < b.height && 0 <= c < b.width && !mallat_cell_visited(b, r, c) ==>
            #[trigger] plane[(b.y as int + r) * (stride as int) + (b.x as int + c)] == 0i32
}

spec fn mallat_layout_valid(
    bands: Seq<MallatBand>,
    subbands: Seq<SubbandGeometry>,
    style: codestream::CodingStyle,
    output_resolution: u8,
    plan_w: u32,
    plan_h: u32,
) -> bool {
    let selected = 1 + 3 * (output_resolution as nat);
    plan_w > 0 && plan_h > 0
        && output_resolution < 255
        && bands.len() == selected
        && selected <= subbands.len()
        && bands[0].x == 0 && bands[0].y == 0
        && bands[0].width == subbands[0].width && bands[0].height == subbands[0].height
        && (forall|i: int| 0 <= i < selected ==> {
            let b = #[trigger] bands[i];
            b.width == subbands[i].width
                && b.height == subbands[i].height
                && b.x as nat + b.width as nat <= plan_w as nat
                && b.y as nat + b.height as nat <= plan_h as nat
        })
        && (forall|i: int, j: int| 0 <= i < j < selected ==> mallat_rects_disjoint(bands[i], bands[j]))
        && (forall|res: int| #![trigger subbands[1 + 3 * (res - 1)]] 1 <= res <= output_resolution as int ==> {
            let d = 1 + 3 * (res - 1);
            let hl = subbands[d];
            let lh = subbands[d + 1];
            let hh = subbands[d + 2];
            let lw = if res == 1 { subbands[0].width } else { subbands[d - 3].resolution_width };
            let lh_prev = if res == 1 { subbands[0].height } else { subbands[d - 3].resolution_height };
            let out_w = hl.resolution_width;
            let out_h = hl.resolution_height;
            crate::specs::part1_direction_for_resolution(
                codestream::decomposition_selector_view(style).0,
                codestream::decomposition_selector_view(style).1,
                res as u8,
            ) == Ok::<DecompositionDirection, crate::DecodeError>(DecompositionDirection::TwoDimensional)
                && out_w > 0 && out_h > 0
                && out_w <= plan_w && out_h <= plan_h
                && lw == crate::specs::part1_low_count(out_w, hl.low_pass_first_x)
                && lh_prev == crate::specs::part1_low_count(out_h, hl.low_pass_first_y)
                && hl.width == out_w - lw && hl.height == lh_prev
                && lh.width == lw && lh.height == out_h - lh_prev
                && hh.width == out_w - lw && hh.height == out_h - lh_prev
                && bands[d].x == lw && bands[d].y == 0
                && bands[d + 1].x == 0 && bands[d + 1].y == lh_prev
                && bands[d + 2].x == lw && bands[d + 2].y == lh_prev
                && (forall|k: int| d + 3 <= k < selected ==>
                    bands[k].x >= out_w || bands[k].y >= out_h)
        })
        && (if output_resolution == 0 {
            subbands[0].width == plan_w && subbands[0].height == plan_h
        } else {
            let last_d = 1 + 3 * (output_resolution as int - 1);
            subbands[last_d].resolution_width == plan_w && subbands[last_d].resolution_height == plan_h
        })
}

#[verifier::spinoff_prover]
proof fn mallat_disjoint_preserve_other(
    before: Seq<i32>,
    after: Seq<i32>,
    stride: nat,
    a: MallatBand,
    b: MallatBand,
    plan_w: nat,
    plan_h: nat,
)
    requires
        stride == plan_w,
        before.len() == after.len(),
        before.len() == plan_w * plan_h,
        a.x as nat + a.width as nat <= plan_w && a.y as nat + a.height as nat <= plan_h,
        b.x as nat + b.width as nat <= plan_w && b.y as nat + b.height as nat <= plan_h,
        mallat_rects_disjoint(a, b),
        forall|r: int, c: int|
            0 <= r < plan_h && 0 <= c < plan_w
                && !(a.y as int <= r && r < a.y as int + a.height as int && a.x as int <= c && c < a.x as int + a.width as int) ==>
                #[trigger] after[r * (stride as int) + c] == before[r * (stride as int) + c],
    ensures
        crate::specs::fast_dwt_region(after, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat)
            == crate::specs::fast_dwt_region(before, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat),
        mallat_unvisited_zero(before, stride, b) ==> mallat_unvisited_zero(after, stride, b),
        crate::specs::fast_dwt_region_zero(before, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat)
            ==> crate::specs::fast_dwt_region_zero(after, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat),
{
    assert(crate::specs::fast_dwt_region(after, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat)
        =~= crate::specs::fast_dwt_region(before, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat)) by {
        assert forall|idx: int| 0 <= idx < (b.width as int) * (b.height as int) implies
            crate::specs::fast_dwt_region(after, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat)[idx]
                == crate::specs::fast_dwt_region(before, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat)[idx] by {
            assert(b.width > 0 && b.height > 0) by(nonlinear_arith) requires 0 <= idx < (b.width as int) * (b.height as int);
            crate::specs::rowwise_coordinates(idx, b.width as int, b.height as int);
        }
    }
}

#[verifier::spinoff_prover]
proof fn mallat_zero_band_facts(
    plane: Seq<i32>,
    plan_w: nat,
    plan_h: nat,
    b: MallatBand,
    frac: u8,
)
    requires
        plan_w > 0 && plan_h > 0,
        plane =~= Seq::new(plan_w * plan_h, |_k: int| 0i32),
        b.x as nat + b.width as nat <= plan_w,
        b.y as nat + b.height as nat <= plan_h,
        mallat_cursor_fresh(b),
    ensures
        mallat_working_band(plane, plan_w, b, frac).3
            =~= Seq::new((b.width as nat) * (b.height as nat), |_i: int| 0i64),
        mallat_working_band(plane, plan_w, b, frac).4
            =~= Seq::new((b.width as nat) * (b.height as nat), |_i: int| false),
        mallat_unvisited_zero(plane, plan_w, b),
        crate::specs::fast_dwt_region_zero(plane, plan_w, b.x as nat, b.y as nat, b.width as nat, b.height as nat),
{
    assert forall|r: int, c: int| 0 <= r < b.height && 0 <= c < b.width implies
        #[trigger] plane[(b.y as int + r) * (plan_w as int) + (b.x as int + c)] == 0i32 by {
        assert(0 <= (b.y as int + r) * (plan_w as int) + (b.x as int + c) < (plan_w * plan_h) as int) by(nonlinear_arith)
            requires 0 <= r < b.height, 0 <= c < b.width,
                b.x as nat + b.width as nat <= plan_w, b.y as nat + b.height as nat <= plan_h;
    }
    assert forall|idx: int| 0 <= idx < (b.width as int) * (b.height as int) implies
        mallat_working_band(plane, plan_w, b, frac).3[idx] == 0i64
            && !mallat_working_band(plane, plan_w, b, frac).4[idx] by {
        assert(b.width > 0 && b.height > 0) by(nonlinear_arith)
            requires 0 <= idx < (b.width as int) * (b.height as int);
        crate::specs::rowwise_coordinates(idx, b.width as int, b.height as int);
    }
}

#[verifier::spinoff_prover]
proof fn mallat_layout_valid_cursor_update(
    before: Seq<MallatBand>,
    after: Seq<MallatBand>,
    subbands: Seq<SubbandGeometry>,
    style: codestream::CodingStyle,
    output_resolution: u8,
    plan_w: u32,
    plan_h: u32,
)
    requires
        mallat_layout_valid(before, subbands, style, output_resolution, plan_w, plan_h),
        after.len() == before.len(),
        forall|i: int| 0 <= i < before.len() ==> {
            let b0 = before[i];
            let b1 = #[trigger] after[i];
            b1.x == b0.x && b1.y == b0.y && b1.width == b0.width && b1.height == b0.height
        },
    ensures
        mallat_layout_valid(after, subbands, style, output_resolution, plan_w, plan_h),
{
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies mallat_rects_disjoint(after[i], after[j]) by {
        assert(mallat_rects_disjoint(before[i], before[j]));
    }
    assert forall|res: int| #![trigger subbands[1 + 3 * (res - 1)]] 1 <= res <= output_resolution as int implies {
        let d = 1 + 3 * (res - 1);
        let hl = subbands[d];
        let out_w = hl.resolution_width;
        let out_h = hl.resolution_height;
        after[d].x == (if res == 1 { subbands[0].width } else { subbands[d - 3].resolution_width })
            && after[d].y == 0
            && after[d + 1].x == 0
            && after[d + 1].y == (if res == 1 { subbands[0].height } else { subbands[d - 3].resolution_height })
            && after[d + 2].x == (if res == 1 { subbands[0].width } else { subbands[d - 3].resolution_width })
            && after[d + 2].y == (if res == 1 { subbands[0].height } else { subbands[d - 3].resolution_height })
            && (forall|k: int| d + 3 <= k < after.len() ==> after[k].x >= out_w || after[k].y >= out_h)
    } by {
        let d = 1 + 3 * (res - 1);
        let _ = subbands[d];
        assert forall|k: int| d + 3 <= k < after.len() implies after[k].x >= subbands[d].resolution_width || after[k].y >= subbands[d].resolution_height by {
            assert(after[k].x == before[k].x && after[k].y == before[k].y);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn mallat_dwt_frame_rest_proof(
    before_plane: Seq<i32>,
    after_plane: Seq<i32>,
    stride: nat,
    bands: Seq<MallatBand>,
    placed_wb: Seq<crate::specs::Part1WorkingSubbandModel>,
    subbands: Seq<SubbandGeometry>,
    coding_style: codestream::CodingStyle,
    output_resolution: u8,
    plan_w: u32,
    plan_h: u32,
    res: u8,
    out_w: u32,
    out_h: u32,
)
    requires
        1 <= res <= output_resolution,
        stride == plan_w as nat,
        before_plane.len() == stride * (plan_h as nat),
        after_plane.len() == before_plane.len(),
        bands.len() == 1 + 3 * (output_resolution as nat),
        placed_wb.len() == bands.len(),
        mallat_layout_valid(bands, subbands, coding_style, output_resolution, plan_w, plan_h),
        out_w == subbands[1 + 3 * ((res - 1) as int)].resolution_width,
        out_h == subbands[1 + 3 * ((res - 1) as int)].resolution_height,
        forall|k: int| 1 + 3 * ((res - 1) as int) <= k < bands.len() ==> {
            let b = #[trigger] bands[k];
            crate::specs::fast_dwt_region(before_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat) == placed_wb[k].3
                && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(before_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat))
        },
        forall|r: int, c: int|
            0 <= r && 0 <= c < stride && (r * (stride as int) + c) < before_plane.len()
                && (r >= out_h || c >= out_w) ==>
                #[trigger] after_plane[r * (stride as int) + c] == before_plane[r * (stride as int) + c],
    ensures
        forall|k: int| 1 + 3 * (res as int) <= k < bands.len() ==> {
            let b = #[trigger] bands[k];
            crate::specs::fast_dwt_region(after_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat) == placed_wb[k].3
                && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(after_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat))
        },
{
    let d = 1 + 3 * ((res - 1) as int);
    assert forall|k: int| d + 3 <= k < bands.len() implies {
        let b = #[trigger] bands[k];
        crate::specs::fast_dwt_region(after_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat) == placed_wb[k].3
            && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(after_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat))
    } by {
        let b = bands[k];
        assert((b.y as nat + b.height as nat) * stride <= before_plane.len()) by(nonlinear_arith)
            requires b.y as nat + b.height as nat <= plan_h as nat, before_plane.len() == stride * (plan_h as nat);
        crate::specs::fast_dwt_region_frame_outside(
            before_plane, after_plane, stride, out_w as nat, out_h as nat,
            b.x as nat, b.y as nat, b.width as nat, b.height as nat,
        );
    }
}

#[verifier::spinoff_prover]
proof fn mallat_dwt_fold_step_core(
    placed_wb: Seq<crate::specs::Part1WorkingSubbandModel>,
    subbands: Seq<SubbandGeometry>,
    coding_style: codestream::CodingStyle,
    reversible: bool,
    max_decoded_bytes: u64,
    res: u8,
    d: int,
    cur_w: u32,
    cur_h: u32,
    out_w: u32,
    out_h: u32,
    ll_samples: Seq<i64>,
    hl_samples: Seq<i64>,
    lh_samples: Seq<i64>,
    hh_samples: Seq<i64>,
    out_samples: Seq<i64>,
)
    requires
        1 <= res < 255,
        d == 1 + 3 * ((res - 1) as int),
        d + 2 < placed_wb.len(),
        d < subbands.len(),
        out_w > 0 && out_h > 0 && cur_w <= out_w && cur_h <= out_h,
        out_w == subbands[d].resolution_width && out_h == subbands[d].resolution_height,
        crate::specs::part1_direction_for_resolution(
            crate::codestream::decomposition_selector_view(coding_style).0,
            crate::codestream::decomposition_selector_view(coding_style).1,
            res,
        ) == Ok::<codestream::DecompositionDirection, crate::DecodeError>(
            codestream::DecompositionDirection::TwoDimensional,
        ),
        placed_wb[d].0 == (out_w - cur_w) as u32 && placed_wb[d].1 == cur_h
            && placed_wb[d].2 == crate::specs::part1_prepare_fraction(reversible)
            && placed_wb[d].3 == hl_samples,
        placed_wb[d + 1].0 == cur_w && placed_wb[d + 1].1 == (out_h - cur_h) as u32
            && placed_wb[d + 1].2 == crate::specs::part1_prepare_fraction(reversible)
            && placed_wb[d + 1].3 == lh_samples,
        placed_wb[d + 2].0 == (out_w - cur_w) as u32 && placed_wb[d + 2].1 == (out_h - cur_h) as u32
            && placed_wb[d + 2].2 == crate::specs::part1_prepare_fraction(reversible)
            && placed_wb[d + 2].3 == hh_samples,
        crate::specs::part2_prepare_fold(
            (placed_wb[0].0, placed_wb[0].1, placed_wb[0].3, 1usize),
            placed_wb,
            subbands,
            super::prepare_style_view(coding_style),
            reversible,
            None,
            max_decoded_bytes,
            (res - 1) as nat,
        ) == Ok::<crate::specs::Part1PrepareFold, crate::DecodeError>((
            cur_w,
            cur_h,
            ll_samples,
            d as usize,
        )),
        crate::specs::part1_inverse_level(
            (
                (cur_w, cur_h, ll_samples),
                ((out_w - cur_w) as u32, cur_h, hl_samples),
                (cur_w, (out_h - cur_h) as u32, lh_samples),
                ((out_w - cur_w) as u32, (out_h - cur_h) as u32, hh_samples),
                out_w,
                out_h,
                subbands[d].low_pass_first_x,
                subbands[d].low_pass_first_y,
            ),
            !reversible,
            max_decoded_bytes,
        ) == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
            (out_w, out_h, crate::specs::part1_prepare_fraction(reversible), out_samples)
        ),
    ensures
        crate::specs::part2_prepare_fold(
            (placed_wb[0].0, placed_wb[0].1, placed_wb[0].3, 1usize),
            placed_wb,
            subbands,
            super::prepare_style_view(coding_style),
            reversible,
            None,
            max_decoded_bytes,
            res as nat,
        ) == Ok::<crate::specs::Part1PrepareFold, crate::DecodeError>((
            out_w,
            out_h,
            out_samples,
            (1 + 3 * res) as usize,
        )),
{
    hide(crate::specs::part1_inverse_level);
    super::prepare_style_view_known(coding_style);
    crate::proofs::production_impl::production_prepare_kernel_fold_step(
        (placed_wb[0].0, placed_wb[0].1, placed_wb[0].3, 1usize),
        placed_wb,
        subbands,
        super::prepare_style_view(coding_style),
        reversible,
        None,
        max_decoded_bytes,
        (res - 1) as nat,
    );
    reveal(crate::specs::part2_prepare_resolution);
    reveal(crate::specs::part2_kernel_inverse_level);
    let hl_b = crate::specs::part1_prepare_band(placed_wb[d]);
    let lh_b = crate::specs::part1_prepare_band(placed_wb[d + 1]);
    let hh_b = crate::specs::part1_prepare_band(placed_wb[d + 2]);
    assert(hl_b == ((out_w - cur_w) as u32, cur_h, hl_samples));
    assert(lh_b == (cur_w, (out_h - cur_h) as u32, lh_samples));
    assert(hh_b == ((out_w - cur_w) as u32, (out_h - cur_h) as u32, hh_samples));
}

#[verifier::spinoff_prover]
proof fn mallat_dwt_step_proof(
    before_plane: Seq<i32>,
    after_plane: Seq<i32>,
    stride: nat,
    bands: Seq<MallatBand>,
    placed_wb: Seq<crate::specs::Part1WorkingSubbandModel>,
    subbands: Seq<SubbandGeometry>,
    coding_style: codestream::CodingStyle,
    output_resolution: u8,
    plan_w: u32,
    plan_h: u32,
    reversible: bool,
    max_decoded_bytes: u64,
    res: u8,
    cur_w: u32,
    cur_h: u32,
    out_w: u32,
    out_h: u32,
    ll_nz: bool,
)
    requires
        1 <= res <= output_resolution,
        stride == plan_w as nat,
        before_plane.len() == stride * (plan_h as nat),
        after_plane.len() == before_plane.len(),
        bands.len() == 1 + 3 * (output_resolution as nat),
        placed_wb.len() == bands.len(),
        mallat_layout_valid(bands, subbands, coding_style, output_resolution, plan_w, plan_h),
        crate::specs::part1_direction_for_resolution(
            crate::codestream::decomposition_selector_view(coding_style).0,
            crate::codestream::decomposition_selector_view(coding_style).1,
            res,
        ) == Ok::<codestream::DecompositionDirection, crate::DecodeError>(
            codestream::DecompositionDirection::TwoDimensional,
        ),
        ({
            let d = 1 + 3 * ((res - 1) as int);
            let hl = subbands[d];
            out_w == hl.resolution_width && out_h == hl.resolution_height
                && cur_w == (if res == 1 { subbands[0].width } else { subbands[d - 3].resolution_width })
                && cur_h == (if res == 1 { subbands[0].height } else { subbands[d - 3].resolution_height })
        }),
        forall|k: int| 1 + 3 * ((res - 1) as int) <= k < bands.len() ==> {
            let b = #[trigger] bands[k];
            crate::specs::fast_dwt_region(before_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat) == placed_wb[k].3
                && placed_wb[k].0 == b.width && placed_wb[k].1 == b.height
                && placed_wb[k].2 == crate::specs::part1_prepare_fraction(reversible)
                && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(before_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat))
        },
        crate::specs::part2_prepare_fold(
            (placed_wb[0].0, placed_wb[0].1, placed_wb[0].3, 1usize),
            placed_wb,
            subbands,
            super::prepare_style_view(coding_style),
            reversible,
            None,
            max_decoded_bytes,
            (res - 1) as nat,
        ) == Ok::<crate::specs::Part1PrepareFold, crate::DecodeError>((
            cur_w,
            cur_h,
            crate::specs::fast_dwt_region(before_plane, stride, 0, 0, cur_w as nat, cur_h as nat),
            (1 + 3 * (res - 1)) as usize,
        )),
        forall|r: int, c: int|
            0 <= r && 0 <= c < stride && (r * (stride as int) + c) < before_plane.len()
                && (r >= out_h || c >= out_w) ==>
                #[trigger] after_plane[r * (stride as int) + c] == before_plane[r * (stride as int) + c],
        ({
            let d = 1 + 3 * ((res - 1) as int);
            let hl = subbands[d];
            let ll_band = (cur_w, cur_h, crate::specs::fast_dwt_region(before_plane, stride, 0, 0, cur_w as nat, cur_h as nat));
            let hl_band = ((out_w - cur_w) as u32, cur_h, crate::specs::fast_dwt_region(before_plane, stride, cur_w as nat, 0, (out_w - cur_w) as nat, cur_h as nat));
            let lh_band = (cur_w, (out_h - cur_h) as u32, crate::specs::fast_dwt_region(before_plane, stride, 0, cur_h as nat, cur_w as nat, (out_h - cur_h) as nat));
            let hh_band = ((out_w - cur_w) as u32, (out_h - cur_h) as u32, crate::specs::fast_dwt_region(before_plane, stride, cur_w as nat, cur_h as nat, (out_w - cur_w) as nat, (out_h - cur_h) as nat));
            let lv = (ll_band, hl_band, lh_band, hh_band, out_w, out_h, hl.low_pass_first_x, hl.low_pass_first_y);
            crate::specs::part1_inverse_level(lv, !reversible, max_decoded_bytes)
                == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
                    (out_w, out_h, if reversible { 0u8 } else { 16u8 },
                     crate::specs::fast_dwt_region(after_plane, stride, 0, 0, out_w as nat, out_h as nat))
                )
        }),
        (!ll_nz && !bands[1 + 3 * ((res - 1) as int)].nonzero
            && !bands[2 + 3 * ((res - 1) as int)].nonzero
            && !bands[3 + 3 * ((res - 1) as int)].nonzero) ==>
            crate::specs::fast_dwt_region_zero(after_plane, stride, 0, 0, out_w as nat, out_h as nat),
    ensures
        forall|k: int| 1 + 3 * (res as int) <= k < bands.len() ==> {
            let b = #[trigger] bands[k];
            crate::specs::fast_dwt_region(after_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat) == placed_wb[k].3
                && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(after_plane, stride, b.x as nat, b.y as nat, b.width as nat, b.height as nat))
        },
        crate::specs::part2_prepare_fold(
            (placed_wb[0].0, placed_wb[0].1, placed_wb[0].3, 1usize),
            placed_wb,
            subbands,
            super::prepare_style_view(coding_style),
            reversible,
            None,
            max_decoded_bytes,
            res as nat,
        ) == Ok::<crate::specs::Part1PrepareFold, crate::DecodeError>((
            out_w,
            out_h,
            crate::specs::fast_dwt_region(after_plane, stride, 0, 0, out_w as nat, out_h as nat),
            (1 + 3 * res) as usize,
        )),
{
    let d = 1 + 3 * ((res - 1) as int);
    let _ = subbands[d];
    let _ = bands[d];
    let _ = bands[d + 1];
    let _ = bands[d + 2];
    mallat_dwt_frame_rest_proof(
        before_plane, after_plane, stride, bands, placed_wb, subbands,
        coding_style, output_resolution, plan_w, plan_h, res, out_w, out_h,
    );
    let ll_samples = crate::specs::fast_dwt_region(before_plane, stride, 0, 0, cur_w as nat, cur_h as nat);
    let hl_samples = crate::specs::fast_dwt_region(before_plane, stride, cur_w as nat, 0, (out_w - cur_w) as nat, cur_h as nat);
    let lh_samples = crate::specs::fast_dwt_region(before_plane, stride, 0, cur_h as nat, cur_w as nat, (out_h - cur_h) as nat);
    let hh_samples = crate::specs::fast_dwt_region(before_plane, stride, cur_w as nat, cur_h as nat, (out_w - cur_w) as nat, (out_h - cur_h) as nat);
    let out_samples = crate::specs::fast_dwt_region(after_plane, stride, 0, 0, out_w as nat, out_h as nat);
    mallat_dwt_fold_step_core(
        placed_wb, subbands, coding_style, reversible, max_decoded_bytes,
        res, d, cur_w, cur_h, out_w, out_h,
        ll_samples, hl_samples, lh_samples, hh_samples, out_samples,
    );
}

} // verus!

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == crate::specs::part1_low_count(length, low_first),
))]
fn mallat_low_count(length: u32, low_first: bool) -> u32 {
    if low_first {
        length / 2 + length % 2
    } else {
        length / 2
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(30), verus_spec(result =>
    requires
        selected_subbands <= plan.subbands.len(),
    ensures
        match result {
            None => true,
            Some((bands, init_bytes)) => {
                let frac = crate::specs::part1_prepare_fraction(reversible);
                let plane_area = (plan.width as nat) * (plan.height as nat);
                plan.width > 0 && plan.height > 0
                    && bands.len() == selected_subbands
                    && selected_subbands == 1 + 3 * (plan.output_resolution as nat)
                    && plane_area <= usize::MAX
                    && crate::specs::part1_quantization_budget(plane_area, crate::limits::resource_decoded_bytes_limit(limits)) == Ok(())
                    && mallat_layout_valid(bands@, plan.subbands@, coding_style, plan.output_resolution, plan.width, plan.height)
                    && (forall|i: int| 0 <= i < bands.len() ==> {
                        let b = #[trigger] bands@[i];
                        mallat_cursor_fresh(b) && !b.nonzero && mallat_cursor_valid(b)
                    })
                    && crate::specs::part1_prepare_init_prefix(
                        plan.subbands@,
                        frac,
                        crate::limits::resource_decoded_bytes_limit(limits),
                        selected_subbands as nat,
                    ) == Ok::<crate::specs::Part1PrepareWorking, crate::DecodeError>((
                        mallat_working_bands(Seq::new(plane_area, |_k: int| 0i32), plan.width as nat, bands@, frac),
                        init_bytes,
                    ))
            }
        },
))]
fn build_mallat_layout(
    plan: &PlannedTileComponent,
    coding_style: codestream::CodingStyle,
    selected_subbands: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] reversible: bool,
    limits: &ResourceLimits,
) -> Option<(Vec<MallatBand>, u64)> {
    if plan.width == 0 || plan.height == 0 || plan.output_resolution == 255 {
        return None;
    }
    let expected_selected = 1_usize + 3_usize * usize::from(plan.output_resolution);
    if selected_subbands != expected_selected || selected_subbands > plan.subbands.len() {
        return None;
    }
    let pw = usize::try_from(plan.width).ok()?;
    let ph = usize::try_from(plan.height).ok()?;
    let plane_area = pw.checked_mul(ph)?;
    let plane_bytes = (plane_area as u64).checked_mul(8)?;
    if plane_bytes > limits.maximum_decoded_bytes() {
        return None;
    }

    let mut bands = crate::allocation::empty_with_capacity::<MallatBand>(selected_subbands).ok()?;
    let mut init_bytes = 0_u64;

    // Check LL (subband 0)
    let sb0 = plan.subbands[0];
    let sb0_w = usize::try_from(sb0.width).ok()?;
    let sb0_h = usize::try_from(sb0.height).ok()?;
    let sb0_len = sb0_w.checked_mul(sb0_h)?;
    let sb0_bytes = (sb0_len as u64).checked_mul(9)?;
    init_bytes = init_bytes.checked_add(sb0_bytes)?;
    if init_bytes > limits.maximum_decoded_bytes()
        || sb0.width > plan.width
        || sb0.height > plan.height
    {
        return None;
    }
    bands.push(MallatBand {
        x: 0,
        y: 0,
        width: sb0.width,
        height: sb0.height,
        prec_x: 0,
        prec_y: 0,
        prec_w: 0,
        prec_h: 0,
        cur_x: 0,
        cur_y: 0,
        row_h: 0,
        nonzero: false,
    });
    let mut cur_w = sb0.width;
    let mut cur_h = sb0.height;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(crate::specs::part1_prepare_init_prefix, 2);
        let frac = crate::specs::part1_prepare_fraction(reversible);
        let zplane = Seq::new(plane_area as nat, |_k: int| 0i32);
        mallat_zero_band_facts(zplane, plan.width as nat, plan.height as nat, bands@[0], frac);
        assert(mallat_working_bands(zplane, plan.width as nat, bands@, frac)
            =~= seq![mallat_working_band(zplane, plan.width as nat, bands@[0], frac)]);
    }

    let mut res = 1_u8;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= res && res <= plan.output_resolution + 1,
            plan.output_resolution < 255,
            selected_subbands == 1 + 3 * (plan.output_resolution as nat),
            selected_subbands <= plan.subbands.len(),
            plan.width > 0 && plan.height > 0,
            plane_area == (plan.width as nat) * (plan.height as nat),
            bands.len() == 1 + 3 * ((res - 1) as nat),
            cur_w == if res == 1 { plan.subbands@[0].width } else { plan.subbands@[1 + 3 * (res as int - 2)].resolution_width },
            cur_h == if res == 1 { plan.subbands@[0].height } else { plan.subbands@[1 + 3 * (res as int - 2)].resolution_height },
            cur_w <= plan.width && cur_h <= plan.height,
            init_bytes <= crate::limits::resource_decoded_bytes_limit(limits),
            bands@[0].x == 0 && bands@[0].y == 0
                && bands@[0].width == plan.subbands@[0].width && bands@[0].height == plan.subbands@[0].height,
            forall|i: int| 0 <= i < bands.len() ==> {
                let b = #[trigger] bands@[i];
                b.width == plan.subbands@[i].width
                    && b.height == plan.subbands@[i].height
                    && b.x as nat + b.width as nat <= cur_w as nat
                    && b.y as nat + b.height as nat <= cur_h as nat
                    && mallat_cursor_fresh(b) && !b.nonzero && mallat_cursor_valid(b)
            },
            forall|i: int, j: int| 0 <= i < j < bands.len() ==> mallat_rects_disjoint(bands@[i], bands@[j]),
            forall|r0: int| #![trigger plan.subbands@[1 + 3 * (r0 - 1)]] 1 <= r0 < res as int ==> {
                let d = 1 + 3 * (r0 - 1);
                let hl = plan.subbands@[d];
                let lh = plan.subbands@[d + 1];
                let hh = plan.subbands@[d + 2];
                let lw = if r0 == 1 { plan.subbands@[0].width } else { plan.subbands@[d - 3].resolution_width };
                let lh_prev = if r0 == 1 { plan.subbands@[0].height } else { plan.subbands@[d - 3].resolution_height };
                let out_w = hl.resolution_width;
                let out_h = hl.resolution_height;
                crate::specs::part1_direction_for_resolution(
                    codestream::decomposition_selector_view(coding_style).0,
                    codestream::decomposition_selector_view(coding_style).1,
                    r0 as u8,
                ) == Ok::<DecompositionDirection, crate::DecodeError>(DecompositionDirection::TwoDimensional)
                    && out_w > 0 && out_h > 0
                    && out_w <= plan.width && out_h <= plan.height
                    && lw == crate::specs::part1_low_count(out_w, hl.low_pass_first_x)
                    && lh_prev == crate::specs::part1_low_count(out_h, hl.low_pass_first_y)
                    && hl.width == out_w - lw && hl.height == lh_prev
                    && lh.width == lw && lh.height == out_h - lh_prev
                    && hh.width == out_w - lw && hh.height == out_h - lh_prev
                    && bands@[d].x == lw && bands@[d].y == 0
                    && bands@[d + 1].x == 0 && bands@[d + 1].y == lh_prev
                    && bands@[d + 2].x == lw && bands@[d + 2].y == lh_prev
                    && (forall|k: int| d + 3 <= k < bands.len() ==>
                        bands@[k].x >= out_w || bands@[k].y >= out_h)
            },
            crate::specs::part1_prepare_init_prefix(
                plan.subbands@,
                crate::specs::part1_prepare_fraction(reversible),
                crate::limits::resource_decoded_bytes_limit(limits),
                bands.len() as nat,
            ) == Ok::<crate::specs::Part1PrepareWorking, crate::DecodeError>((
                mallat_working_bands(Seq::new(plane_area as nat, |_k: int| 0i32), plan.width as nat, bands@, crate::specs::part1_prepare_fraction(reversible)),
                init_bytes,
            )),
        decreases plan.output_resolution + 1 - res,
    ))]
    while res <= plan.output_resolution {
        let Ok(dir) = coding_style.direction_for_resolution(res) else {
            return None;
        };
        if !matches!(dir, DecompositionDirection::TwoDimensional) {
            return None;
        }
        let d = 1_usize + 3_usize * usize::from(res - 1);
        let hl = plan.subbands[d];
        let lh = plan.subbands[d + 1];
        let hh = plan.subbands[d + 2];
        let out_w = hl.resolution_width;
        let out_h = hl.resolution_height;
        if out_w == 0
            || out_h == 0
            || out_w > plan.width
            || out_h > plan.height
            || cur_w != mallat_low_count(out_w, hl.low_pass_first_x)
            || cur_h != mallat_low_count(out_h, hl.low_pass_first_y)
            || hl.width != out_w - cur_w
            || hl.height != cur_h
            || lh.width != cur_w
            || lh.height != out_h - cur_h
            || hh.width != out_w - cur_w
            || hh.height != out_h - cur_h
        {
            return None;
        }
        let hl_len = usize::try_from(hl.width)
            .ok()?
            .checked_mul(usize::try_from(hl.height).ok()?)?;
        let lh_len = usize::try_from(lh.width)
            .ok()?
            .checked_mul(usize::try_from(lh.height).ok()?)?;
        let hh_len = usize::try_from(hh.width)
            .ok()?
            .checked_mul(usize::try_from(hh.height).ok()?)?;
        let b1 = init_bytes.checked_add((hl_len as u64).checked_mul(9)?)?;
        if b1 > limits.maximum_decoded_bytes() {
            return None;
        }
        let b2 = b1.checked_add((lh_len as u64).checked_mul(9)?)?;
        if b2 > limits.maximum_decoded_bytes() {
            return None;
        }
        let b3 = b2.checked_add((hh_len as u64).checked_mul(9)?)?;
        if b3 > limits.maximum_decoded_bytes() {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_bands = bands@;
            let ghost prev_bytes = init_bytes;
        }
        let b_hl = MallatBand {
            x: cur_w,
            y: 0,
            width: hl.width,
            height: hl.height,
            prec_x: 0,
            prec_y: 0,
            prec_w: 0,
            prec_h: 0,
            cur_x: 0,
            cur_y: 0,
            row_h: 0,
            nonzero: false,
        };
        let b_lh = MallatBand {
            x: 0,
            y: cur_h,
            width: lh.width,
            height: lh.height,
            prec_x: 0,
            prec_y: 0,
            prec_w: 0,
            prec_h: 0,
            cur_x: 0,
            cur_y: 0,
            row_h: 0,
            nonzero: false,
        };
        let b_hh = MallatBand {
            x: cur_w,
            y: cur_h,
            width: hh.width,
            height: hh.height,
            prec_x: 0,
            prec_y: 0,
            prec_w: 0,
            prec_h: 0,
            cur_x: 0,
            cur_y: 0,
            row_h: 0,
            nonzero: false,
        };
        bands.push(b_hl);
        bands.push(b_lh);
        bands.push(b_hh);
        init_bytes = b3;
        cur_w = out_w;
        cur_h = out_h;
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::part1_prepare_init_prefix, 4);
            let frac = crate::specs::part1_prepare_fraction(reversible);
            let zplane = Seq::new(plane_area as nat, |_k: int| 0i32);
            let wb_prev = mallat_working_bands(zplane, plan.width as nat, prev_bands, frac);
            let wb_hl = mallat_working_band(zplane, plan.width as nat, b_hl, frac);
            let wb_lh = mallat_working_band(zplane, plan.width as nat, b_lh, frac);
            let wb_hh = mallat_working_band(zplane, plan.width as nat, b_hh, frac);
            mallat_zero_band_facts(zplane, plan.width as nat, plan.height as nat, b_hl, frac);
            mallat_zero_band_facts(zplane, plan.width as nat, plan.height as nat, b_lh, frac);
            mallat_zero_band_facts(zplane, plan.width as nat, plan.height as nat, b_hh, frac);
            assert(mallat_working_bands(zplane, plan.width as nat, bands@, frac)
                =~= wb_prev.push(wb_hl).push(wb_lh).push(wb_hh));
            assert(crate::specs::part1_prepare_init_prefix(
                plan.subbands@, frac, crate::limits::resource_decoded_bytes_limit(limits), (prev_bands.len() + 1) as nat,
            ) == Ok::<crate::specs::Part1PrepareWorking, crate::DecodeError>((wb_prev.push(wb_hl), b1)));
            assert(crate::specs::part1_prepare_init_prefix(
                plan.subbands@, frac, crate::limits::resource_decoded_bytes_limit(limits), (prev_bands.len() + 2) as nat,
            ) == Ok::<crate::specs::Part1PrepareWorking, crate::DecodeError>((wb_prev.push(wb_hl).push(wb_lh), b2)));
            assert(crate::specs::part1_prepare_init_prefix(
                plan.subbands@, frac, crate::limits::resource_decoded_bytes_limit(limits), (prev_bands.len() + 3) as nat,
            ) == Ok::<crate::specs::Part1PrepareWorking, crate::DecodeError>((wb_prev.push(wb_hl).push(wb_lh).push(wb_hh), b3)));
            let _ = prev_bytes;
        }
        res += 1;
    }

    if cur_w != plan.width || cur_h != plan.height {
        return None;
    }
    Some((bands, init_bytes))
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        mallat_cursor_valid(*old(band)),
    ensures
        !result ==> *final(band) == *old(band),
        result ==> ({
            let b0 = *old(band);
            let b1 = *final(band);
            w > 0 && h > 0
                && x as nat + w as nat <= b0.width as nat
                && y as nat + h as nat <= b0.height as nat
                && b1.x == b0.x && b1.y == b0.y && b1.width == b0.width && b1.height == b0.height
                && b1.nonzero == b0.nonzero
                && mallat_cursor_valid(b1)
                && (forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==>
                    !#[trigger] mallat_cell_visited(b0, y as int + r, x as int + c))
                && (forall|r: int, c: int| 0 <= r < b0.height && 0 <= c < b0.width ==> {
                    let inside = y as int <= r && r < y as int + h as int && x as int <= c && c < x as int + w as int;
                    #[trigger] mallat_cell_visited(b1, r, c) == (inside || mallat_cell_visited(b0, r, c))
                })
        }),
))]
#[inline]
fn advance_mallat_cursor(band: &mut MallatBand, x: u32, y: u32, w: u32, h: u32) -> bool {
    if w == 0 || h == 0 {
        return false;
    }
    let Some(x_end) = x.checked_add(w) else {
        return false;
    };
    let Some(y_end) = y.checked_add(h) else {
        return false;
    };
    if x_end > band.width || y_end > band.height {
        return false;
    }
    // Very first block in the band.
    if band.cur_x == band.prec_x
        && band.cur_y == band.prec_y
        && band.prec_x == 0
        && band.prec_y == 0
    {
        if x != 0 || y != 0 {
            return false;
        }
        band.cur_x = x_end;
        band.row_h = h;
        return true;
    }
    if band.cur_x <= band.prec_x {
        return false;
    }
    // Case A: continue current code-block row inside current precinct.
    if x == band.cur_x && y == band.cur_y && h == band.row_h {
        if band.cur_y > band.prec_y && x_end > band.prec_x + band.prec_w {
            return false;
        }
        band.cur_x = x_end;
        return true;
    }
    let row_end = band.cur_y + band.row_h;
    // Case D: previous precinct row filled full width 0..band.width; start next precinct row at x=0.
    if x == 0
        && y == row_end
        && band.cur_x == band.width
        && (band.cur_y == band.prec_y || band.prec_x + band.prec_w == band.width)
        && (band.prec_x == 0 || row_end == band.prec_y + band.prec_h)
    {
        band.prec_y = y;
        band.prec_h = 0;
        band.prec_x = 0;
        band.prec_w = 0;
        band.cur_x = x_end;
        band.cur_y = y;
        band.row_h = h;
        return true;
    }
    // Case B: wrap to next code-block row inside current precinct.
    if x == band.prec_x && y == row_end {
        let new_prec_w = if band.cur_y == band.prec_y {
            band.cur_x - band.prec_x
        } else {
            if band.cur_x != band.prec_x + band.prec_w {
                return false;
            }
            band.prec_w
        };
        if x_end > band.prec_x + new_prec_w {
            return false;
        }
        if band.prec_x > 0 && y_end > band.prec_y + band.prec_h {
            return false;
        }
        band.prec_w = new_prec_w;
        band.cur_y = y;
        band.cur_x = x_end;
        band.row_h = h;
        return true;
    }
    // Case C: current multi-row precinct finished; start next precinct to the right in same precinct row.
    if band.cur_y > band.prec_y
        && band.cur_x == band.prec_x + band.prec_w
        && x == band.cur_x
        && y == band.prec_y
    {
        let block_prec_h = row_end - band.prec_y;
        let new_prec_h = if band.prec_x == 0 {
            block_prec_h
        } else {
            if block_prec_h != band.prec_h {
                return false;
            }
            band.prec_h
        };
        if h > new_prec_h {
            return false;
        }
        band.prec_x = x;
        band.prec_h = new_prec_h;
        band.prec_w = 0;
        band.cur_x = x_end;
        band.cur_y = y;
        band.row_h = h;
        return true;
    }
    false
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride == plan_w,
        plan_w > 0 && plan_h > 0,
        old(plane).len() == (plan_w as nat) * (plan_h as nat),
        old(band).x as nat + old(band).width as nat <= plan_w as nat,
        old(band).y as nat + old(band).height as nat <= plan_h as nat,
        mallat_cursor_valid(*old(band)),
        mallat_unvisited_zero(old(plane)@, stride as nat, *old(band)),
        !old(band).nonzero ==> crate::specs::fast_dwt_region_zero(
            old(plane)@, stride as nat, old(band).x as nat, old(band).y as nat, old(band).width as nat, old(band).height as nat,
        ),
        (width as nat) * (height as nat) == words.len(),
        (width as nat) * (height as nat) <= 4096,
    ensures
        final(plane).len() == old(plane).len(),
        result ==> ({
            let frac = crate::specs::part1_prepare_fraction(reversible);
            let b0 = *old(band);
            let b1 = *final(band);
            b1.x == b0.x && b1.y == b0.y && b1.width == b0.width && b1.height == b0.height
                && mallat_cursor_valid(b1)
                && mallat_unvisited_zero(final(plane)@, stride as nat, b1)
                && (!b1.nonzero ==> crate::specs::fast_dwt_region_zero(
                    final(plane)@, stride as nat, b1.x as nat, b1.y as nat, b1.width as nat, b1.height as nat,
                ))
                && (forall|r: int, c: int|
                    0 <= r < plan_h && 0 <= c < plan_w
                        && !(b0.y as int <= r && r < b0.y as int + b0.height as int && b0.x as int <= c && c < b0.x as int + b0.width as int) ==>
                        #[trigger] final(plane)@[r * (stride as int) + c] == old(plane)@[r * (stride as int) + c])
                && (Ok::<(), crate::DecodeError>(()), mallat_working_band(final(plane)@, stride as nat, b1, frac))
                    == crate::specs::part2_fused_band_value(
                        mallat_working_band(old(plane)@, stride as nat, b0, frac),
                        crate::specs::private_legacy_compact_plane(width, height, words@),
                        geometry,
                        x,
                        y,
                        reversible,
                        crate::limits::resource_decoded_bytes_limit(limits),
                    )
        }),
))]
fn place_compact_words_to_mallat_i32(
    width: u16,
    height: u16,
    words: &[u64],
    plane: &mut [i32],
    stride: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plan_w: u32,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plan_h: u32,
    band: &mut MallatBand,
    geometry: SubbandGeometry,
    x: u32,
    y: u32,
    reversible: bool,
    limits: &ResourceLimits,
) -> bool {
    let w_u32 = u32::from(width);
    let h_u32 = u32::from(height);
    let w = usize::from(width);
    let h = usize::from(height);
    let count = w * h;
    let budget_ok = match (count as u64).checked_mul(8) {
        Some(bytes) => bytes <= limits.maximum_decoded_bytes(),
        None => false,
    };
    if count == 0
        || band.width != geometry.width
        || band.height != geometry.height
        || geometry.dynamic_range == 0
        || geometry.dynamic_range > 38
        || geometry.quantization_step.exponent > 31
        || geometry.quantization_step.mantissa > 2047
        || !budget_ok
    {
        return false;
    }
    let step = if reversible {
        1_i64
    } else {
        let Ok(value) = quantization_step_q16(geometry.quantization_step, geometry.dynamic_range)
        else {
            return false;
        };
        value
    };
    #[cfg(verus_keep_ghost)]
    proof! { crate::specs::part2_fused_step_nonnegative(geometry, reversible); }
    let mut next_band = *band;
    if !advance_mallat_cursor(&mut next_band, x, y, w_u32, h_u32) {
        return false;
    }
    let limit_max = if reversible || step == 0 {
        i64::MAX as u64
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(i64::MAX / step >= 1) by(nonlinear_arith)
                requires 1 <= step <= i64::MAX;
        }
        ((i64::MAX / step) as u64 - 1) / 2
    };
    let max_in: i64 = if reversible {
        i64::from(MAX_5_3_1D_INPUT)
    } else {
        i64::from(MAX_9_7_1D_INPUT)
    };
    // Preflight compact words for narrow magnitude and i32 DWT bound before mutating plane.
    let mut pi = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pi <= count,
            count == w * h && count == words.len(),
            step == crate::specs::part2_fused_step(geometry, reversible).get_Ok_0() && step >= 0,
            limit_max == crate::specs::part2_fused_maximum(step, reversible),
            max_in == if reversible { MAX_5_3_1D_INPUT as i64 } else { MAX_9_7_1D_INPUT as i64 },
            forall|k: int| 0 <= k < pi ==> {
                let c_spec = crate::specs::compact_coefficient(#[trigger] words@[k]);
                let mv = crate::specs::part2_narrow_magnitude(c_spec);
                mv.is_some()
                    && crate::specs::part1_maxshift_restore(mv.get_Some_0(), geometry.roi_shift) <= limit_max
                    && -max_in <= crate::specs::part2_fused_sample(c_spec, geometry.roi_shift, step, reversible) <= max_in
            },
        decreases count - pi,
    ))]
    while pi < count {
        let word = words[pi];
        let value = compact_words_magnitude(word);
        let negative = compact_words_negative(word);
        let magnitude = crate::refinement::maxshift_restore(value, geometry.roi_shift);
        if magnitude > limit_max {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { crate::specs::part2_fused_limit_bounds(magnitude, step, reversible); }
        let sample = quantize_bounded_magnitude(magnitude, negative, step, reversible);
        if sample < -max_in || sample > max_in {
            return false;
        }
        pi += 1;
    }

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost frac = crate::specs::part1_prepare_fraction(reversible);
        let ghost orig_band = mallat_working_band(plane@, stride as nat, *band, frac);
        let ghost raw_plane = crate::specs::private_legacy_compact_plane(width, height, words@);
        let ghost values = crate::specs::part2_fused_values(raw_plane, geometry.roi_shift, step, reversible);
        let ghost orig_plane = plane@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(w > 0 && h > 0
            && (band.width as nat) * (band.height as nat) <= (plan_w as nat) * (plan_h as nat)
            && (h as int) * (w as int) == (w as int) * (h as int)) by(nonlinear_arith)
            requires count > 0, count == w * h,
                band.width <= plan_w, band.height <= plan_h;
        assert(crate::specs::part2_fused_shape(orig_band, raw_plane, geometry, x, y, reversible, crate::limits::resource_decoded_bytes_limit(limits)));
        assert forall|r: int, c: int| 0 <= r < h && 0 <= c < w implies
            #[trigger] crate::specs::part2_fused_cell_valid(orig_band, raw_plane, x, y, geometry.roi_shift, step, reversible, r, c) by {
            assert(r * (w as int) + c < count as int) by(nonlinear_arith) requires 0 <= r < h, 0 <= c < w, count == w * h;
            assert(raw_plane.coefficients[r * (w as int) + c] == crate::specs::compact_coefficient(words@[r * (w as int) + c]));
            let idx_b = (y as int + r) * (band.width as int) + (x as int + c);
            assert(0 <= idx_b < (band.width as int) * (band.height as int)) by(nonlinear_arith)
                requires idx_b == (y as int + r) * (band.width as int) + (x as int + c),
                    0 <= r < h, 0 <= c < w,
                    x as int + w as int <= band.width as int,
                    y as int + h as int <= band.height as int;
            crate::specs::rowwise_index(y as int + r, x as int + c, band.width as int);
            assert(idx_b / (band.width as int) == y as int + r && idx_b % (band.width as int) == x as int + c);
            assert(!mallat_cell_visited(*band, y as int + r, x as int + c));
            assert(!orig_band.4[idx_b]);
        }
        assert(crate::specs::part2_fused_eligible(orig_band, raw_plane, geometry, x, y, reversible, crate::limits::resource_decoded_bytes_limit(limits)));
        crate::specs::part2_fused_band_equivalent(orig_band, raw_plane, geometry, x, y, reversible, crate::limits::resource_decoded_bytes_limit(limits));
        crate::specs::fast_dwt_fused_rows_closed_form(orig_band, values, w_u32, x, y, h as nat);
    }

    let bx = band.x as usize;
    let by = band.y as usize;
    let px = x as usize;
    let py = y as usize;
    let mut nz = next_band.nonzero;
    let mut row = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            row <= h,
            w == width as usize && h == height as usize && count == w * h && count == words.len(),
            stride == plan_w as usize && bx == band.x as usize && by == band.y as usize && px == x as usize && py == y as usize,
            bx + px + w <= stride && by + py + h <= plan_h as usize,
            plane.len() == orig_plane.len() && plane.len() == (plan_w as nat) * (plan_h as nat),
            raw_plane == crate::specs::private_legacy_compact_plane(width, height, words@),
            values == crate::specs::part2_fused_values(raw_plane, geometry.roi_shift, step, reversible),
            step == crate::specs::part2_fused_step(geometry, reversible).get_Ok_0() && step >= 0,
            limit_max == crate::specs::part2_fused_maximum(step, reversible),
            max_in == if reversible { MAX_5_3_1D_INPUT as i64 } else { MAX_9_7_1D_INPUT as i64 },
            !nz ==> (!band.nonzero
                && crate::specs::fast_dwt_region_zero(orig_plane, stride as nat, band.x as nat, band.y as nat, band.width as nat, band.height as nat)),
            forall|k: int| 0 <= k < count ==> {
                let c_spec = crate::specs::compact_coefficient(#[trigger] words@[k]);
                let mv = crate::specs::part2_narrow_magnitude(c_spec);
                mv.is_some()
                    && crate::specs::part1_maxshift_restore(mv.get_Some_0(), geometry.roi_shift) <= limit_max
                    && -max_in <= values[k] <= max_in
            },
            forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                0 <= pr < plan_h && 0 <= pc < plan_w ==> {
                let in_written = (by + py) as int <= pr && pr < (by + py + row) as int
                    && (bx + px) as int <= pc && pc < (bx + px + w) as int;
                plane@[pr * (stride as int) + pc] == if in_written {
                    values[(pr - (by + py) as int) * (w as int) + (pc - (bx + px) as int)] as i32
                } else {
                    orig_plane[pr * (stride as int) + pc]
                }
            },
            !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                (by + py) as int <= pr && pr < (by + py + row) as int
                    && (bx + px) as int <= pc && pc < (bx + px + w) as int ==>
                    plane@[pr * (stride as int) + pc] == 0i32,
        decreases h - row,
    ))]
    while row < h {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((plan_h as nat) * (stride as nat) == plane.len() && (plan_h as nat) * (stride as nat) <= usize::MAX) by(nonlinear_arith)
                requires stride == plan_w as usize, plane.len() == (plan_w as nat) * (plan_h as nat);
            assert((row + 1) * w == row * w + w && (row + 1) * w <= count
                && by + py <= plan_h as usize
                && bx + px <= stride
                && (by + py + row) <= plan_h as usize
                && (by + py + row) * stride <= (plan_h as nat) * (stride as nat)
                && (by + py + row) * stride <= usize::MAX
                && (by + py + row) * stride + (bx + px) <= (by + py + row) * stride + (bx + px) + w
                && (by + py + row) * stride + (bx + px) + w <= (by + py + row + 1) * stride
                && (by + py + row + 1) * stride <= (plan_h as nat) * (stride as nat)
                && (by + py + row) * stride + (bx + px) <= usize::MAX) by(nonlinear_arith)
                requires row < h, count == w * h, bx + px + w <= stride, by + py + h <= plan_h as usize,
                    (plan_h as nat) * (stride as nat) <= usize::MAX;
        }
        let row_y = by + py + row;
        let col_x = bx + px;
        let dst_start = row_y * stride + col_x;
        let src_row = &words[row * w..(row + 1) * w];
        let mut col = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                col <= w,
                row < h && w == width as usize && h == height as usize && count == w * h && count == words.len(),
                stride == plan_w as usize && bx == band.x as usize && by == band.y as usize && px == x as usize && py == y as usize,
                bx + px + w <= stride && by + py + h <= plan_h as usize,
                (row + 1) * w == row * w + w && (row + 1) * w <= count,
                row_y == by + py + row && col_x == bx + px,
                dst_start == row_y * stride + col_x,
                dst_start + w <= plane.len() && plane.len() == orig_plane.len(),
                src_row.len() == w,
                src_row@ == words@.subrange((row * w) as int, ((row + 1) * w) as int),
                step == crate::specs::part2_fused_step(geometry, reversible).get_Ok_0() && step >= 0,
                limit_max == crate::specs::part2_fused_maximum(step, reversible),
                max_in == if reversible { MAX_5_3_1D_INPUT as i64 } else { MAX_9_7_1D_INPUT as i64 },
                raw_plane == crate::specs::private_legacy_compact_plane(width, height, words@),
                values == crate::specs::part2_fused_values(raw_plane, geometry.roi_shift, step, reversible),
                !nz ==> (!band.nonzero
                    && crate::specs::fast_dwt_region_zero(orig_plane, stride as nat, band.x as nat, band.y as nat, band.width as nat, band.height as nat)),
                forall|k: int| 0 <= k < count ==> {
                    let c_spec = crate::specs::compact_coefficient(#[trigger] words@[k]);
                    let mv = crate::specs::part2_narrow_magnitude(c_spec);
                    mv.is_some()
                        && crate::specs::part1_maxshift_restore(mv.get_Some_0(), geometry.roi_shift) <= limit_max
                        && -max_in <= values[k] <= max_in
                },
                forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    0 <= pr < plan_h && 0 <= pc < plan_w ==> {
                    let in_written = ((by + py) as int <= pr && pr < (by + py + row) as int
                        && (bx + px) as int <= pc && pc < (bx + px + w) as int)
                        || (pr == (by + py + row) as int && (bx + px) as int <= pc && pc < (bx + px + col) as int);
                    plane@[pr * (stride as int) + pc] == if in_written {
                        values[(pr - (by + py) as int) * (w as int) + (pc - (bx + px) as int)] as i32
                    } else {
                        orig_plane[pr * (stride as int) + pc]
                    }
                },
                !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    (((by + py) as int <= pr && pr < (by + py + row) as int
                        && (bx + px) as int <= pc && pc < (bx + px + w) as int)
                        || (pr == (by + py + row) as int && (bx + px) as int <= pc && pc < (bx + px + col) as int)) ==>
                        plane@[pr * (stride as int) + pc] == 0i32,
            decreases w - col,
        ))]
        while col < w {
            let word = src_row[col];
            let value = compact_words_magnitude(word);
            let negative = compact_words_negative(word);
            let magnitude = crate::refinement::maxshift_restore(value, geometry.roi_shift);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(word == src_row@[col as int]);
                let k_idx = (row * w) as int + col as int;
                assert(words@[k_idx] == word);
                crate::specs::part2_fused_limit_bounds(magnitude, step, reversible);
                assert forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    0 <= pr < plan_h && 0 <= pc < plan_w
                    && !(pr == (by + py + row) as int && pc == (bx + px + col) as int) implies
                    pr * (stride as int) + pc != dst_start as int + col as int by {
                    crate::specs::rowwise_index(pr, pc, stride as int);
                    crate::specs::rowwise_index((by + py + row) as int, (bx + px + col) as int, stride as int);
                }
            }
            let sample_i64 = quantize_bounded_magnitude(magnitude, negative, step, reversible);
            let sample = sample_i64 as i32;
            #[cfg(verus_keep_ghost)]
            proof! {
                let k_idx = (row * w) as int + col as int;
                assert(0 <= k_idx < count as int);
                let _ = words@[k_idx];
                let c_spec = crate::specs::compact_coefficient(word);
                assert(raw_plane.coefficients[k_idx] == c_spec);
                assert(values[k_idx] == crate::specs::part2_fused_sample(c_spec, geometry.roi_shift, step, reversible));
                assert((if negative { -(magnitude as int) } else { magnitude as int })
                    == (if c_spec.significant && c_spec.negative { -(magnitude as int) } else { magnitude as int }));
                assert(sample_i64 == values[k_idx]);
                assert(sample == (values[k_idx] as i32));
                assert(dst_start as int + col as int == ((by + py + row) as int) * (stride as int) + (bx + px + col) as int);
                assert((((by + py + row) as int) - (by + py) as int) * (w as int) + (((bx + px + col) as int) - (bx + px) as int) == k_idx);
            }
            plane[dst_start + col] = sample;
            if sample != 0 {
                nz = true;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let pr0 = (by + py + row) as int;
                let pc0 = (bx + px + col) as int;
                assert(plane@[pr0 * (stride as int) + pc0] == sample);
                if !nz {
                    assert(sample == 0i32);
                }
            }
            col += 1;
        }
        row += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost band_after_adv = next_band;
    }
    next_band.nonzero = nz;
    *band = next_band;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(mallat_cursor_valid(*band));
        assert forall|r: int, c: int|
            mallat_cell_visited(*band, r, c) == mallat_cell_visited(band_after_adv, r, c) by {}
        let after_wb = mallat_working_band(plane@, stride as nat, *band, frac);
        let expected_wb = crate::specs::part2_fused_rows(orig_band, values, w_u32, x, y, h as nat);
        assert(after_wb.3 =~= expected_wb.3) by {
            assert forall|idx: int| 0 <= idx < (band.width as int) * (band.height as int) implies
                after_wb.3[idx] == expected_wb.3[idx] by {
                crate::specs::rowwise_coordinates(idx, band.width as int, band.height as int);
                let r = idx / (band.width as int);
                let c = idx % (band.width as int);
                assert(r * (band.width as int) + c == idx);
                let _ = expected_wb.3[r * (band.width as int) + c];
                let _ = plane@[(band.y as int + r) * (stride as int) + (band.x as int + c)];
                if y as int <= r && r < y as int + h as int && x as int <= c && c < x as int + w as int {
                    let k = (r - y as int) * (w as int) + (c - x as int);
                    assert(0 <= k < count as int) by(nonlinear_arith)
                        requires k == (r - y as int) * (w as int) + (c - x as int),
                            0 <= r - (y as int), r - (y as int) < h,
                            0 <= c - (x as int), c - (x as int) < w,
                            count == w * h;
                    let _ = words@[k];
                }
            }
        }
        assert(after_wb.4 =~= expected_wb.4) by {
            assert forall|idx: int| 0 <= idx < (band.width as int) * (band.height as int) implies
                after_wb.4[idx] == expected_wb.4[idx] by {
                crate::specs::rowwise_coordinates(idx, band.width as int, band.height as int);
                let r = idx / (band.width as int);
                let c = idx % (band.width as int);
                assert(r * (band.width as int) + c == idx);
                let _ = expected_wb.3[r * (band.width as int) + c];
                let _ = mallat_cell_visited(band_after_adv, r, c);
            }
        }
        assert(after_wb == expected_wb);
        assert forall|r: int, c: int|
            0 <= r < band.height && 0 <= c < band.width && !mallat_cell_visited(*band, r, c) implies
            #[trigger] plane@[(band.y as int + r) * (stride as int) + (band.x as int + c)] == 0i32 by {
            let _ = plane@[(band.y as int + r) * (stride as int) + (band.x as int + c)];
            let _ = mallat_cell_visited(band_after_adv, r, c);
            assert(mallat_cell_visited(*band, r, c) == ((y as int <= r && r < y as int + h as int && x as int <= c && c < x as int + w as int) || mallat_cell_visited(*old(band), r, c)));
        }
        if !band.nonzero {
            assert forall|r: int, c: int| 0 <= r < band.height && 0 <= c < band.width implies
                #[trigger] plane@[(band.y as int + r) * (stride as int) + (band.x as int + c)] == 0i32 by {
                let _ = plane@[(band.y as int + r) * (stride as int) + (band.x as int + c)];
            }
        }
        assert forall|r: int, c: int|
            0 <= r < plan_h && 0 <= c < plan_w
                && !(band.y as int <= r && r < band.y as int + band.height as int && band.x as int <= c && c < band.x as int + band.width as int) implies
            #[trigger] plane@[r * (stride as int) + c] == orig_plane[r * (stride as int) + c] by {
            let _ = plane@[r * (stride as int) + c];
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride == plan_w,
        plan_w > 0 && plan_h > 0,
        plane.len() == (plan_w as nat) * (plan_h as nat),
        old(band).x as nat + old(band).width as nat <= plan_w as nat,
        old(band).y as nat + old(band).height as nat <= plan_h as nat,
        mallat_cursor_valid(*old(band)),
        mallat_unvisited_zero(plane@, stride as nat, *old(band)),
        !old(band).nonzero ==> crate::specs::fast_dwt_region_zero(
            plane@, stride as nat, old(band).x as nat, old(band).y as nat, old(band).width as nat, old(band).height as nat,
        ),
        (width as nat) * (height as nat) <= 4096,
    ensures
        result ==> ({
            let frac = crate::specs::part1_prepare_fraction(reversible);
            let b0 = *old(band);
            let b1 = *final(band);
            b1.x == b0.x && b1.y == b0.y && b1.width == b0.width && b1.height == b0.height
                && b1.nonzero == b0.nonzero
                && mallat_cursor_valid(b1)
                && mallat_unvisited_zero(plane@, stride as nat, b1)
                && (Ok::<(), crate::DecodeError>(()), mallat_working_band(plane@, stride as nat, b1, frac))
                    == crate::specs::part2_fused_band_value(
                        mallat_working_band(plane@, stride as nat, b0, frac),
                        crate::specs::private_legacy_empty_plane(width, height),
                        geometry,
                        x,
                        y,
                        reversible,
                        crate::limits::resource_decoded_bytes_limit(limits),
                    )
        }),
))]
#[inline]
fn skip_empty_block_mallat(
    width: u16,
    height: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plane: &[i32],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] stride: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plan_w: u32,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plan_h: u32,
    band: &mut MallatBand,
    geometry: SubbandGeometry,
    x: u32,
    y: u32,
    reversible: bool,
    limits: &ResourceLimits,
) -> bool {
    let w_u32 = u32::from(width);
    let h_u32 = u32::from(height);
    let count = usize::from(width) * usize::from(height);
    let budget_ok = match (count as u64).checked_mul(8) {
        Some(bytes) => bytes <= limits.maximum_decoded_bytes(),
        None => false,
    };
    if count == 0
        || band.width != geometry.width
        || band.height != geometry.height
        || geometry.dynamic_range == 0
        || geometry.dynamic_range > 38
        || geometry.quantization_step.exponent > 31
        || geometry.quantization_step.mantissa > 2047
        || !budget_ok
    {
        return false;
    }
    let step = if reversible {
        1_i64
    } else {
        let Ok(value) = quantization_step_q16(geometry.quantization_step, geometry.dynamic_range)
        else {
            return false;
        };
        value
    };
    let _ = step;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b0 = *band;
    }
    if !advance_mallat_cursor(band, x, y, w_u32, h_u32) {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::part2_fused_step_nonnegative(geometry, reversible);
        let frac = crate::specs::part1_prepare_fraction(reversible);
        let orig_band = mallat_working_band(plane@, stride as nat, b0, frac);
        let raw_plane = crate::specs::private_legacy_empty_plane(width, height);
        assert(crate::specs::tier1_empty_coefficient().limbs.len() == 6) by(compute);
        assert(crate::specs::part2_narrow_magnitude(crate::specs::tier1_empty_coefficient()) == Some(0u64)) by(compute);
        let roi_shift = geometry.roi_shift;
        assert(roi_shift < 64u8 ==> (1u64 << roi_shift) > 0u64) by(bit_vector);
        assert(crate::specs::part1_maxshift_restore(0u64, geometry.roi_shift) == 0u64);
        assert(!crate::specs::tier1_empty_coefficient().significant);
        assert(width > 0 && height > 0
            && (b0.width as nat) * (b0.height as nat) <= (plan_w as nat) * (plan_h as nat)
            && (height as int) * (width as int) == (width as int) * (height as int)) by(nonlinear_arith)
            requires count > 0, count == (width as int) * (height as int),
                b0.width <= plan_w, b0.height <= plan_h;
        assert(crate::specs::part2_fused_shape(orig_band, raw_plane, geometry, x, y, reversible, crate::limits::resource_decoded_bytes_limit(limits)));
        assert forall|r: int, c: int| 0 <= r < height && 0 <= c < width implies
            #[trigger] crate::specs::part2_fused_cell_valid(orig_band, raw_plane, x, y, geometry.roi_shift, step, reversible, r, c) by {
            assert(r * (width as int) + c < count as int) by(nonlinear_arith) requires 0 <= r < height, 0 <= c < width, count == (width as int) * (height as int);
            assert(raw_plane.coefficients[r * (width as int) + c] == crate::specs::tier1_empty_coefficient());
            let idx_b = (y as int + r) * (b0.width as int) + (x as int + c);
            assert(0 <= idx_b < (b0.width as int) * (b0.height as int)) by(nonlinear_arith)
                requires idx_b == (y as int + r) * (b0.width as int) + (x as int + c),
                    0 <= r < height, 0 <= c < width,
                    x as int + width as int <= b0.width as int,
                    y as int + height as int <= b0.height as int;
            crate::specs::rowwise_index(y as int + r, x as int + c, b0.width as int);
            assert(idx_b / (b0.width as int) == y as int + r && idx_b % (b0.width as int) == x as int + c);
            assert(!mallat_cell_visited(b0, y as int + r, x as int + c));
            assert(!orig_band.4[idx_b]);
        }
        assert(crate::specs::part2_fused_eligible(orig_band, raw_plane, geometry, x, y, reversible, crate::limits::resource_decoded_bytes_limit(limits)));
        crate::specs::part2_fused_band_equivalent(orig_band, raw_plane, geometry, x, y, reversible, crate::limits::resource_decoded_bytes_limit(limits));
        let values = crate::specs::part2_fused_values(raw_plane, geometry.roi_shift, step, reversible);
        crate::specs::fast_dwt_fused_rows_closed_form(orig_band, values, w_u32, x, y, height as nat);
        crate::specs::part2_fused_limit_bounds(0, step, reversible);
        assert(crate::specs::part2_fused_sample(crate::specs::tier1_empty_coefficient(), geometry.roi_shift, step, reversible) == 0i64);
        let after_wb = mallat_working_band(plane@, stride as nat, *band, frac);
        let expected_wb = crate::specs::part2_fused_rows(orig_band, values, w_u32, x, y, height as nat);
        assert(after_wb.3 =~= expected_wb.3) by {
            assert forall|idx: int| 0 <= idx < (b0.width as int) * (b0.height as int) implies
                after_wb.3[idx] == expected_wb.3[idx] by {
                crate::specs::rowwise_coordinates(idx, b0.width as int, b0.height as int);
                let r = idx / (b0.width as int);
                let c = idx % (b0.width as int);
                assert(r * (b0.width as int) + c == idx);
                let _ = expected_wb.3[r * (b0.width as int) + c];
                if y as int <= r && r < y as int + height as int && x as int <= c && c < x as int + width as int {
                    let r0 = r - y as int;
                    let c0 = c - x as int;
                    assert(!mallat_cell_visited(b0, y as int + r0, x as int + c0));
                    assert(0 <= r0 * (width as int) + c0 < count as int) by(nonlinear_arith)
                        requires 0 <= r0 < height, 0 <= c0 < width, count == (width as int) * (height as int);
                    assert(raw_plane.coefficients[r0 * (width as int) + c0] == crate::specs::tier1_empty_coefficient());
                    assert(values[r0 * (width as int) + c0] == 0i64);
                    assert(0 <= (b0.y as int + r) * (stride as int) + (b0.x as int + c) < plane.len()) by(nonlinear_arith)
                        requires 0 <= r < b0.height, 0 <= c < b0.width,
                            b0.x as nat + b0.width as nat <= plan_w as nat,
                            b0.y as nat + b0.height as nat <= plan_h as nat,
                            stride == plan_w, plane.len() == (plan_w as nat) * (plan_h as nat);
                    assert(plane@[(b0.y as int + r) * (stride as int) + (b0.x as int + c)] == 0i32);
                }
            }
        }
        assert(after_wb.4 =~= expected_wb.4) by {
            assert forall|idx: int| 0 <= idx < (b0.width as int) * (b0.height as int) implies
                after_wb.4[idx] == expected_wb.4[idx] by {
                crate::specs::rowwise_coordinates(idx, b0.width as int, b0.height as int);
                let r = idx / (b0.width as int);
                let c = idx % (b0.width as int);
                assert(r * (b0.width as int) + c == idx);
                let _ = expected_wb.3[r * (b0.width as int) + c];
            }
        }
        assert(after_wb == expected_wb);
    }
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(80), verus_spec(result =>
    requires
        stride == plan.width as usize,
        old(plane).len() == stride * (plan.height as usize),
        bands.len() == 1 + 3 * (plan.output_resolution as nat),
        mallat_layout_valid(bands@, plan.subbands@, coding_style, plan.output_resolution, plan.width, plan.height),
        crate::specs::part1_quantization_budget(old(plane).len() as nat, crate::limits::resource_decoded_bytes_limit(limits)) == Ok(()),
        forall|k: int| 0 <= k < bands.len() ==> {
            let b = #[trigger] bands@[k];
            !b.nonzero ==> crate::specs::fast_dwt_region_zero(
                old(plane)@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat,
            )
        },
    ensures
        final(plane).len() == old(plane).len(),
        result ==> ({
            let frac = crate::specs::part1_prepare_fraction(reversible);
            let placed_wb = mallat_working_bands(old(plane)@, stride as nat, bands@, frac);
            crate::specs::part2_prepare_fold(
                (placed_wb[0].0, placed_wb[0].1, placed_wb[0].3, 1usize),
                placed_wb,
                plan.subbands@,
                super::prepare_style_view(coding_style),
                reversible,
                None,
                crate::limits::resource_decoded_bytes_limit(limits),
                plan.output_resolution as nat,
            ) == Ok::<crate::specs::Part1PrepareFold, crate::DecodeError>((
                plan.width,
                plan.height,
                crate::specs::fast_dwt_region(final(plane)@, stride as nat, 0, 0, plan.width as nat, plan.height as nat),
                bands.len(),
            ))
        }),
))]
fn run_mallat_dwt_levels(
    plane: &mut [i32],
    stride: usize,
    bands: &[MallatBand],
    plan: &PlannedTileComponent,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    coding_style: codestream::CodingStyle,
    reversible: bool,
    limits: &ResourceLimits,
    dwt_scratch: &mut FastDwtScratch,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost frac = crate::specs::part1_prepare_fraction(reversible);
        let ghost placed_wb = mallat_working_bands(plane@, stride as nat, bands@, frac);
        let ghost area = plane.len();
    }
    let mut cur_w = bands[0].width;
    let mut cur_h = bands[0].height;
    let mut ll_nz = bands[0].nonzero;
    let mut res = 1_u8;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(crate::specs::part2_prepare_fold, 1);
        assert(placed_wb[0].3 == crate::specs::fast_dwt_region(plane@, stride as nat, 0, 0, cur_w as nat, cur_h as nat));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= res && res <= plan.output_resolution + 1,
            stride == plan.width as usize && area == stride * (plan.height as usize),
            plane.len() == area && old(plane).len() == area,
            bands.len() == 1 + 3 * (plan.output_resolution as nat),
            frac == crate::specs::part1_prepare_fraction(reversible),
            placed_wb == mallat_working_bands(old(plane)@, stride as nat, bands@, frac),
            mallat_layout_valid(bands@, plan.subbands@, coding_style, plan.output_resolution, plan.width, plan.height),
            crate::specs::part1_quantization_budget(area as nat, crate::limits::resource_decoded_bytes_limit(limits)) == Ok(()),
            cur_w == if res == 1 { plan.subbands@[0].width } else { plan.subbands@[1 + 3 * (res as int - 2)].resolution_width },
            cur_h == if res == 1 { plan.subbands@[0].height } else { plan.subbands@[1 + 3 * (res as int - 2)].resolution_height },
            cur_w <= plan.width && cur_h <= plan.height,
            !ll_nz ==> crate::specs::fast_dwt_region_zero(plane@, stride as nat, 0, 0, cur_w as nat, cur_h as nat),
            forall|k: int| 1 + 3 * ((res - 1) as int) <= k < bands.len() ==> {
                let b = #[trigger] bands@[k];
                crate::specs::fast_dwt_region(plane@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat) == placed_wb[k].3
                    && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(plane@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat))
            },
            crate::specs::part2_prepare_fold(
                (placed_wb[0].0, placed_wb[0].1, placed_wb[0].3, 1usize),
                placed_wb,
                plan.subbands@,
                super::prepare_style_view(coding_style),
                reversible,
                None,
                crate::limits::resource_decoded_bytes_limit(limits),
                (res - 1) as nat,
            ) == Ok::<crate::specs::Part1PrepareFold, crate::DecodeError>((
                cur_w,
                cur_h,
                crate::specs::fast_dwt_region(plane@, stride as nat, 0, 0, cur_w as nat, cur_h as nat),
                (1 + 3 * (res - 1)) as usize,
            )),
        decreases plan.output_resolution + 1 - res,
    ))]
    while res <= plan.output_resolution {
        let dir = match coding_style.direction_for_resolution(res) {
            Ok(dir) => dir,
            Err(_) => return false,
        };
        if !matches!(dir, codestream::DecompositionDirection::TwoDimensional) {
            return false;
        }
        let d = 1_usize + 3_usize * usize::from(res - 1);
        let hl = plan.subbands[d];
        let out_w = hl.resolution_width;
        let out_h = hl.resolution_height;
        let hl_nz = bands[d].nonzero;
        let lh_nz = bands[d + 1].nonzero;
        let hh_nz = bands[d + 2].nonzero;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before_plane = plane@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let _ = plan.subbands@[d as int];
            assert(bands@[d as int].x == cur_w && bands@[d as int].y == 0
                && bands@[d as int + 1].x == 0 && bands@[d as int + 1].y == cur_h
                && bands@[d as int + 2].x == cur_w && bands@[d as int + 2].y == cur_h);
            assert((out_w as nat) * (out_h as nat) <= (plan.width as nat) * (plan.height as nat)
                && ((out_w as nat) * (out_h as nat)) * 8 <= (area as nat) * 8
                && (out_h as nat) * (stride as nat) <= area as nat) by(nonlinear_arith)
                requires out_w <= plan.width, out_h <= plan.height, stride == plan.width as usize, area == stride * (plan.height as usize);
            assert(crate::specs::part1_quantization_budget((out_w as nat) * (out_h as nat), crate::limits::resource_decoded_bytes_limit(limits)) == Ok(()));
        }
        if !inverse_level_in_place_i32(
            plane,
            stride,
            cur_w as usize,
            cur_h as usize,
            out_w as usize,
            out_h as usize,
            hl.low_pass_first_x,
            hl.low_pass_first_y,
            reversible,
            ll_nz,
            hl_nz,
            lh_nz,
            hh_nz,
            limits.maximum_decoded_bytes(),
            dwt_scratch,
        ) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            mallat_dwt_step_proof(
                before_plane, plane@, stride as nat, bands@, placed_wb, plan.subbands@,
                coding_style, plan.output_resolution, plan.width, plan.height,
                reversible, crate::limits::resource_decoded_bytes_limit(limits),
                res, cur_w, cur_h, out_w, out_h, ll_nz,
            );
        }
        ll_nz = ll_nz || hl_nz || lh_nz || hh_nz;
        cur_w = out_w;
        cur_h = out_h;
        res += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::spinoff_prover]
proof fn mallat_fused_band_to_prepare_placement(
    before_wb: Seq<crate::specs::Part1WorkingSubbandModel>,
    after_wb: Seq<crate::specs::Part1WorkingSubbandModel>,
    init_bytes: u64,
    subbands: Seq<SubbandGeometry>,
    planes: Seq<Seq<crate::specs::Tier1RawPlane>>,
    placement: ProgressionCodeBlockPlacement,
    logical_plane: crate::specs::Tier1RawPlane,
    reversible: bool,
    max_bytes: u64,
)
    requires
        placement.subband_index < before_wb.len(),
        before_wb.len() <= subbands.len(),
        placement.precinct_index < planes.len(),
        placement.decoder_index < planes[placement.precinct_index as int].len(),
        planes[placement.precinct_index as int][placement.decoder_index as int] == logical_plane,
        after_wb == before_wb.update(placement.subband_index as int, after_wb[placement.subband_index as int]),
        (Ok::<(), crate::DecodeError>(()), after_wb[placement.subband_index as int])
            == crate::specs::part2_fused_band_value(
                before_wb[placement.subband_index as int],
                logical_plane,
                subbands[placement.subband_index as int],
                placement.x,
                placement.y,
                reversible,
                max_bytes,
            ),
    ensures
        crate::specs::part1_prepare_placement(
            (before_wb, init_bytes),
            subbands,
            planes,
            placement,
            reversible,
            max_bytes,
        ) == (Ok::<(), crate::DecodeError>(()), (after_wb, init_bytes)),
{
    reveal(crate::specs::part1_prepare_placement);
    reveal(crate::specs::part1_prepare_place_plane);
    let sb_i = placement.subband_index as int;
    let b0 = before_wb[sb_i];
    let p0 = ProgressionCodeBlockPlacement {
        precinct_index: 0,
        decoder_index: 0,
        subband_index: 0,
        x: placement.x,
        y: placement.y,
    };
    let r0 = crate::specs::part1_prepare_place_plane((seq![b0], 0u64), subbands[sb_i], p0, logical_plane, reversible, max_bytes);
    assert(seq![b0][0] == b0);
    assert(r0.0 == Ok::<(), crate::DecodeError>(()) && r0.1.0[0] == after_wb[sb_i]);
    let r1 = crate::specs::part1_prepare_place_plane((before_wb, init_bytes), subbands[sb_i], placement, logical_plane, reversible, max_bytes);
    assert(r1.0 == Ok::<(), crate::DecodeError>(()));
    assert(r1.1.0 =~= after_wb);
}
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::spinoff_prover]
proof fn mallat_direct_placed_proof(
    orig_plane: Seq<i32>,
    after_plane: Seq<i32>,
    stride: nat,
    plan_w: u32,
    plan_h: u32,
    b0: MallatBand,
    band_after_adv: MallatBand,
    b1: MallatBand,
    raw_plane: crate::specs::Tier1RawPlane,
    geometry: SubbandGeometry,
    w: usize,
    h: usize,
    x: u32,
    y: u32,
    step: i64,
    reversible: bool,
    max_bytes: u64,
)
    requires
        stride == plan_w as nat,
        plan_w > 0 && plan_h > 0,
        orig_plane.len() == stride * (plan_h as nat),
        orig_plane.len() <= usize::MAX,
        after_plane.len() == orig_plane.len(),
        w > 0 && h > 0 && w * h <= 4096,
        (w * h) * 8 <= max_bytes,
        b0.width == geometry.width && b0.height == geometry.height,
        b0.x as nat + b0.width as nat <= plan_w as nat,
        b0.y as nat + b0.height as nat <= plan_h as nat,
        1 <= geometry.dynamic_range <= 38,
        geometry.quantization_step.exponent <= 31 && geometry.quantization_step.mantissa <= 2047,
        geometry.roi_shift == 0u8,
        crate::specs::part2_fused_step(geometry, reversible) == Ok::<i64, crate::DecodeError>(step),
        step >= 0i64,
        x as nat + w as nat <= b0.width as nat && y as nat + h as nat <= b0.height as nat,
        mallat_cursor_valid(b0),
        mallat_unvisited_zero(orig_plane, stride, b0),
        !b0.nonzero ==> crate::specs::fast_dwt_region_zero(
            orig_plane, stride, b0.x as nat, b0.y as nat, b0.width as nat, b0.height as nat,
        ),
        band_after_adv.x == b0.x && band_after_adv.y == b0.y
            && band_after_adv.width == b0.width && band_after_adv.height == b0.height
            && band_after_adv.nonzero == b0.nonzero
            && mallat_cursor_valid(band_after_adv),
        b1 == (MallatBand { nonzero: b1.nonzero, ..band_after_adv }),
        forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==>
            !#[trigger] mallat_cell_visited(b0, y as int + r, x as int + c),
        forall|r: int, c: int| 0 <= r < b0.height && 0 <= c < b0.width ==> {
            let inside = y as int <= r && r < y as int + h as int && x as int <= c && c < x as int + w as int;
            #[trigger] mallat_cell_visited(band_after_adv, r, c) == (inside || mallat_cell_visited(b0, r, c))
        },
        raw_plane.width == w as u16 && raw_plane.height == h as u16 && raw_plane.coefficients.len() == w * h,
        forall|k: int| 0 <= k < (w * h) as int ==> {
            let c_spec = #[trigger] raw_plane.coefficients[k];
            let mv = crate::specs::part2_narrow_magnitude(c_spec);
            let values = crate::specs::part2_fused_values(raw_plane, 0u8, step, reversible);
            let max_in: i64 = if reversible {
                134_217_728i64
            } else {
                67_108_864i64
            };
            c_spec.limbs.len() == 6
                && mv.is_some()
                && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                    <= crate::specs::part2_fused_maximum(step, reversible)
                && -max_in <= values[k] && values[k] <= max_in
        },
        forall|pr: int, pc: int| #![trigger after_plane[pr * (stride as int) + pc]]
            0 <= pr < plan_h && 0 <= pc < stride ==> {
                let dst_x = (b0.x as int) + (x as int);
                let dst_y = (b0.y as int) + (y as int);
                let values = crate::specs::part2_fused_values(raw_plane, 0u8, step, reversible);
                let in_block = dst_y <= pr && pr < dst_y + (h as int)
                    && dst_x <= pc && pc < dst_x + (w as int);
                after_plane[pr * (stride as int) + pc] == if in_block {
                    values[(pr - dst_y) * (w as int) + (pc - dst_x)] as i32
                } else {
                    orig_plane[pr * (stride as int) + pc]
                }
            },
        !b1.nonzero ==> (!b0.nonzero
            && forall|pr: int, pc: int| #![trigger after_plane[pr * (stride as int) + pc]]
                (b0.y as int + y as int) <= pr && pr < (b0.y as int + y as int + h as int)
                    && (b0.x as int + x as int) <= pc && pc < (b0.x as int + x as int + w as int) ==>
                    after_plane[pr * (stride as int) + pc] == 0i32),
    ensures
        ({
            let frac = crate::specs::part1_prepare_fraction(reversible);
            mallat_cursor_valid(b1)
                && mallat_unvisited_zero(after_plane, stride, b1)
                && (!b1.nonzero ==> crate::specs::fast_dwt_region_zero(
                    after_plane, stride, b1.x as nat, b1.y as nat, b1.width as nat, b1.height as nat,
                ))
                && (forall|r: int, c: int|
                    0 <= r < plan_h && 0 <= c < plan_w
                        && !(b0.y as int <= r && r < b0.y as int + b0.height as int && b0.x as int <= c && c < b0.x as int + b0.width as int) ==>
                        #[trigger] after_plane[r * (stride as int) + c] == orig_plane[r * (stride as int) + c])
                && (Ok::<(), crate::DecodeError>(()), mallat_working_band(after_plane, stride, b1, frac))
                    == crate::specs::part2_fused_band_value(
                        mallat_working_band(orig_plane, stride, b0, frac),
                        raw_plane,
                        geometry,
                        x,
                        y,
                        reversible,
                        max_bytes,
                    )
        }),
{
    let frac = crate::specs::part1_prepare_fraction(reversible);
    let orig_band = mallat_working_band(orig_plane, stride, b0, frac);
    let values = crate::specs::part2_fused_values(raw_plane, 0u8, step, reversible);
    let count = w * h;
    assert(count > 0 && w > 0 && h > 0 && w <= 4096 && h <= 4096
        && (b0.width as nat) * (b0.height as nat) <= (plan_w as nat) * (plan_h as nat)
        && (b0.width as nat) * (b0.height as nat) <= usize::MAX
        && (h as int) * (w as int) == (w as int) * (h as int)) by (nonlinear_arith)
        requires w > 0, h > 0, w * h <= 4096, count == w * h,
            b0.width <= plan_w, b0.height <= plan_h,
            (plan_w as nat) * (plan_h as nat) == orig_plane.len(),
            orig_plane.len() <= usize::MAX;
    assert(raw_plane.width as int == w as int && raw_plane.height as int == h as int);
    assert(crate::specs::part2_fused_shape(orig_band, raw_plane, geometry, x, y, reversible, max_bytes));
    assert forall|r: int, c: int| 0 <= r < h && 0 <= c < w implies
        #[trigger] crate::specs::part2_fused_cell_valid(orig_band, raw_plane, x, y, 0u8, step, reversible, r, c) by {
        assert(r * (w as int) + c < count as int) by (nonlinear_arith)
            requires 0 <= r < h, 0 <= c < w, count == w * h;
        let _ = raw_plane.coefficients[r * (w as int) + c];
        let idx_b = (y as int + r) * (b0.width as int) + (x as int + c);
        assert(0 <= idx_b < (b0.width as int) * (b0.height as int)) by (nonlinear_arith)
            requires idx_b == (y as int + r) * (b0.width as int) + (x as int + c),
                0 <= r < h, 0 <= c < w,
                x as int + w as int <= b0.width as int,
                y as int + h as int <= b0.height as int;
        crate::specs::rowwise_index(y as int + r, x as int + c, b0.width as int);
        assert(idx_b / (b0.width as int) == y as int + r && idx_b % (b0.width as int) == x as int + c);
        assert(!mallat_cell_visited(b0, y as int + r, x as int + c));
        assert(!orig_band.4[idx_b]);
    }
    assert(crate::specs::part2_fused_eligible(orig_band, raw_plane, geometry, x, y, reversible, max_bytes));
    crate::specs::part2_fused_band_equivalent(orig_band, raw_plane, geometry, x, y, reversible, max_bytes);
    crate::specs::fast_dwt_fused_rows_closed_form(orig_band, values, w as u32, x, y, h as nat);
    assert(mallat_cursor_valid(b1));
    assert forall|r: int, c: int|
        mallat_cell_visited(b1, r, c) == mallat_cell_visited(band_after_adv, r, c) by {}
    let after_wb = mallat_working_band(after_plane, stride, b1, frac);
    let expected_wb = crate::specs::part2_fused_rows(orig_band, values, w as u32, x, y, h as nat);
    assert(after_wb.3 =~= expected_wb.3) by {
        assert forall|idx: int| 0 <= idx < (b1.width as int) * (b1.height as int) implies
            after_wb.3[idx] == expected_wb.3[idx] by {
            crate::specs::rowwise_coordinates(idx, b1.width as int, b1.height as int);
            let r = idx / (b1.width as int);
            let c = idx % (b1.width as int);
            assert(r * (b1.width as int) + c == idx);
            let _ = expected_wb.3[r * (b1.width as int) + c];
            let _ = after_plane[(b1.y as int + r) * (stride as int) + (b1.x as int + c)];
            if y as int <= r && r < y as int + h as int && x as int <= c && c < x as int + w as int {
                let k = (r - y as int) * (w as int) + (c - x as int);
                assert(0 <= k < count as int) by (nonlinear_arith)
                    requires k == (r - y as int) * (w as int) + (c - x as int),
                        0 <= r - (y as int), r - (y as int) < h,
                        0 <= c - (x as int), c - (x as int) < w,
                        count == w * h;
                let _ = raw_plane.coefficients[k];
            }
        }
    }
    assert(after_wb.4 =~= expected_wb.4) by {
        assert forall|idx: int| 0 <= idx < (b1.width as int) * (b1.height as int) implies
            after_wb.4[idx] == expected_wb.4[idx] by {
            crate::specs::rowwise_coordinates(idx, b1.width as int, b1.height as int);
            let r = idx / (b1.width as int);
            let c = idx % (b1.width as int);
            assert(r * (b1.width as int) + c == idx);
            let _ = expected_wb.3[r * (b1.width as int) + c];
            let _ = mallat_cell_visited(band_after_adv, r, c);
        }
    }
    assert(after_wb == expected_wb);
    assert forall|r: int, c: int|
        0 <= r < b1.height && 0 <= c < b1.width && !mallat_cell_visited(b1, r, c) implies
        #[trigger] after_plane[(b1.y as int + r) * (stride as int) + (b1.x as int + c)] == 0i32 by {
        let _ = after_plane[(b1.y as int + r) * (stride as int) + (b1.x as int + c)];
        let _ = mallat_cell_visited(band_after_adv, r, c);
        assert(mallat_cell_visited(b1, r, c) == ((y as int <= r && r < y as int + h as int && x as int <= c && c < x as int + w as int) || mallat_cell_visited(b0, r, c)));
    }
    if !b1.nonzero {
        assert forall|r: int, c: int| 0 <= r < b1.height && 0 <= c < b1.width implies
            #[trigger] after_plane[(b1.y as int + r) * (stride as int) + (b1.x as int + c)] == 0i32 by {
            let _ = after_plane[(b1.y as int + r) * (stride as int) + (b1.x as int + c)];
        }
    }
    assert forall|r: int, c: int|
        0 <= r < plan_h && 0 <= c < plan_w
            && !(b0.y as int <= r && r < b0.y as int + b0.height as int && b0.x as int <= c && c < b0.x as int + b0.width as int) implies
        #[trigger] after_plane[r * (stride as int) + c] == orig_plane[r * (stride as int) + c] by {
        let _ = after_plane[r * (stride as int) + c];
    }
}
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(status =>
    requires
        stride == plan_w as usize,
        plan_w > 0 && plan_h > 0,
        old(plane).len() == stride * (plan_h as usize),
        old(band).x as nat + old(band).width as nat <= plan_w as nat,
        old(band).y as nat + old(band).height as nat <= plan_h as nat,
        mallat_cursor_valid(*old(band)),
        mallat_unvisited_zero(old(plane)@, stride as nat, *old(band)),
        !old(band).nonzero ==> crate::specs::fast_dwt_region_zero(
            old(plane)@, stride as nat, old(band).x as nat, old(band).y as nat, old(band).width as nat, old(band).height as nat,
        ),
        width > 0 && height > 0,
        (width as nat) * (height as nat) <= 4096,
        effective_bitplanes > 0 && effective_bitplanes <= 31,
        passes > 0 && passes <= 3 * (effective_bitplanes as nat) - 2,
        !style.selective_arithmetic_coding_bypass,
        !style.reset_contexts,
        !style.terminate_all_passes,
        !style.segmentation_symbols,
        !style.predictable_termination,
        !style.force_high_throughput,
        matches!(style.block_coding, Tier1BlockCoding::Legacy),
    ensures
        final(plane).len() == old(plane).len(),
        matches!(status, FastLegacyDirectStatus::Declined) ==> (
            final(plane)@ == old(plane)@ && *final(band) == *old(band)
        ),
        matches!(status, FastLegacyDirectStatus::Placed) ==> ({
            let frac = crate::specs::part1_prepare_fraction(reversible);
            let b0 = *old(band);
            let b1 = *final(band);
            let initial_state = crate::specs::Tier1DecoderState {
                plane: crate::specs::private_legacy_empty_plane(width, height),
                private_plan: false,
                orientation,
                style,
                maximum_passes: (3 * (effective_bitplanes as nat) - 2) as u32,
                next_pass: 0,
                bitplane: (effective_bitplanes - 1) as u16,
                zero_bitplanes: Some(zero_bitplanes),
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
                allow_multiple_ht_sets,
                ht_magnitude_bound,
            };
            let seg = crate::specs::part1_legacy_segment(
                initial_state,
                body@,
                passes,
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            );
            seg.0.is_ok()
                && b1.x == b0.x && b1.y == b0.y && b1.width == b0.width && b1.height == b0.height
                && mallat_cursor_valid(b1)
                && mallat_unvisited_zero(final(plane)@, stride as nat, b1)
                && (!b1.nonzero ==> crate::specs::fast_dwt_region_zero(
                    final(plane)@, stride as nat, b1.x as nat, b1.y as nat, b1.width as nat, b1.height as nat,
                ))
                && (forall|r: int, c: int|
                    0 <= r < plan_h && 0 <= c < plan_w
                        && !(b0.y as int <= r && r < b0.y as int + b0.height as int && b0.x as int <= c && c < b0.x as int + b0.width as int) ==>
                        #[trigger] final(plane)@[r * (stride as int) + c] == old(plane)@[r * (stride as int) + c])
                && (Ok::<(), crate::DecodeError>(()), mallat_working_band(final(plane)@, stride as nat, b1, frac))
                    == crate::specs::part2_fused_band_value(
                        mallat_working_band(old(plane)@, stride as nat, b0, frac),
                        seg.1.plane,
                        geometry,
                        x,
                        y,
                        reversible,
                        crate::limits::resource_decoded_bytes_limit(limits),
                    )
        }),
))]
fn decode_fast_legacy_to_mallat_i32(
    width: u16,
    height: u16,
    effective_bitplanes: u16,
    zero_bitplanes: u16,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    orientation: crate::tier1::SubbandOrientation,
    style: crate::tier1::Tier1CodingStyle,
    body: &[u8],
    passes: u32,
    geometry: SubbandGeometry,
    x: u32,
    y: u32,
    reversible: bool,
    plane: &mut [i32],
    stride: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plan_w: u32,
    plan_h: u32,
    band: &mut MallatBand,
    fast_scratch: &mut FastLegacyScratch,
    limits: &ResourceLimits,
) -> FastLegacyDirectStatus {
    if geometry.roi_shift != 0 {
        return FastLegacyDirectStatus::Declined;
    }
    let w_u32 = u32::from(width);
    let h_u32 = u32::from(height);
    let w = usize::from(width);
    let h = usize::from(height);
    let count = w * h;
    let budget_ok = match (count as u64).checked_mul(8) {
        Some(bytes) => bytes <= limits.maximum_decoded_bytes(),
        None => false,
    };
    if count == 0
        || band.width != geometry.width
        || band.height != geometry.height
        || geometry.dynamic_range == 0
        || geometry.dynamic_range > 38
        || geometry.quantization_step.exponent > 31
        || geometry.quantization_step.mantissa > 2047
        || !budget_ok
    {
        return FastLegacyDirectStatus::Overflow;
    }
    let step = if reversible {
        1_i64
    } else {
        let Ok(value) = quantization_step_q16(geometry.quantization_step, geometry.dynamic_range)
        else {
            return FastLegacyDirectStatus::Overflow;
        };
        if value == 0 {
            return FastLegacyDirectStatus::Declined;
        }
        value
    };
    #[cfg(verus_keep_ghost)]
    proof! { crate::specs::part2_fused_step_nonnegative(geometry, reversible); }
    let mut next_band = *band;
    if !advance_mallat_cursor(&mut next_band, x, y, w_u32, h_u32) {
        return FastLegacyDirectStatus::Overflow;
    }
    let dst_x = (band.x as usize) + (x as usize);
    let dst_y = (band.y as usize) + (y as usize);
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    let plane_len = plane.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost frac = crate::specs::part1_prepare_fraction(reversible);
        let ghost orig_band = mallat_working_band(plane@, stride as nat, *band, frac);
        let ghost orig_plane = plane@;
        let ghost band_after_adv = next_band;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|r: int, c: int| 0 <= r < h && 0 <= c < w implies
            #[trigger] plane@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32 by {
            assert(!mallat_cell_visited(*band, y as int + r, x as int + c));
            let _ = plane@[(band.y as int + (y as int + r)) * (stride as int) + (band.x as int + (x as int + c))];
        }
    }
    let mut nz = next_band.nonzero;
    let status = try_decode_fast_legacy_to_i32_plane(
        width,
        height,
        effective_bitplanes,
        zero_bitplanes,
        allow_multiple_ht_sets,
        ht_magnitude_bound,
        orientation,
        style,
        body,
        passes,
        fast_scratch,
        plane,
        stride,
        dst_x,
        dst_y,
        plan_h as usize,
        step,
        reversible,
        &mut nz,
        limits,
    );
    match status {
        FastLegacyDirectStatus::Placed => {}
        FastLegacyDirectStatus::Declined => return FastLegacyDirectStatus::Declined,
        FastLegacyDirectStatus::Overflow => return FastLegacyDirectStatus::Overflow,
    }
    next_band.nonzero = nz;
    *band = next_band;
    #[cfg(verus_keep_ghost)]
    proof! {
        let initial_state = crate::specs::Tier1DecoderState {
            plane: crate::specs::private_legacy_empty_plane(width, height),
            private_plan: false,
            orientation,
            style,
            maximum_passes: (3 * (effective_bitplanes as nat) - 2) as u32,
            next_pass: 0,
            bitplane: (effective_bitplanes - 1) as u16,
            zero_bitplanes: Some(zero_bitplanes),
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
            allow_multiple_ht_sets,
            ht_magnitude_bound,
        };
        let seg = crate::specs::part1_legacy_segment(
            initial_state,
            body@,
            passes,
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        );
        mallat_direct_placed_proof(
            orig_plane,
            plane@,
            stride as nat,
            plan_w,
            plan_h,
            *old(band),
            band_after_adv,
            *band,
            seg.1.plane,
            geometry,
            w,
            h,
            x,
            y,
            step,
            reversible,
            crate::limits::resource_decoded_bytes_limit(limits),
        );
    }
    FastLegacyDirectStatus::Placed
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(60), verus_spec(result =>
    requires
        stride == plan_w as usize,
        plan_w > 0 && plan_h > 0,
        old(plane).len() == stride * (plan_h as usize),
        block_idx < blocks.len(),
        private_legacy_blocks_fields_ok(blocks@),
        private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
        blocks@[block_idx as int].first.is_some(),
        blocks@[block_idx as int].style.block_coding is HighThroughput,
        geometry.roi_shift == 0,
        old(band).x as nat + old(band).width as nat <= plan_w as nat,
        old(band).y as nat + old(band).height as nat <= plan_h as nat,
        mallat_cursor_valid(*old(band)),
        mallat_unvisited_zero(old(plane)@, stride as nat, *old(band)),
        !old(band).nonzero ==> crate::specs::fast_dwt_region_zero(
            old(plane)@, stride as nat, old(band).x as nat, old(band).y as nat, old(band).width as nat, old(band).height as nat,
        ),
    ensures
        final(plane).len() == old(plane).len(),
        result ==> ({
            let frac = crate::specs::part1_prepare_fraction(reversible);
            let b0 = *old(band);
            let b1 = *final(band);
            let b_view = private_legacy_blocks_view(blocks@);
            let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
            let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
            let input_limit = crate::limits::resource_input_byte_limit(limits);
            let work_limit = crate::limits::resource_work_limit(limits);
            let logical_plane = crate::specs::private_legacy_block_logical(
                b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
            ).plane;
            crate::specs::private_legacy_block_segment_ok(b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit)
                && b1.x == b0.x && b1.y == b0.y && b1.width == b0.width && b1.height == b0.height
                && mallat_cursor_valid(b1)
                && mallat_unvisited_zero(final(plane)@, stride as nat, b1)
                && (!b1.nonzero ==> crate::specs::fast_dwt_region_zero(
                    final(plane)@, stride as nat, b1.x as nat, b1.y as nat, b1.width as nat, b1.height as nat,
                ))
                && (forall|r: int, c: int|
                    0 <= r < plan_h && 0 <= c < plan_w
                        && !(b0.y as int <= r && r < b0.y as int + b0.height as int && b0.x as int <= c && c < b0.x as int + b0.width as int) ==>
                        #[trigger] final(plane)@[r * (stride as int) + c] == old(plane)@[r * (stride as int) + c])
                && (Ok::<(), crate::DecodeError>(()), mallat_working_band(final(plane)@, stride as nat, b1, frac))
                    == crate::specs::part2_fused_band_value(
                        mallat_working_band(old(plane)@, stride as nat, b0, frac),
                        logical_plane,
                        geometry,
                        x,
                        y,
                        reversible,
                        crate::limits::resource_decoded_bytes_limit(limits),
                    )
        }),
))]
fn decode_and_place_ht_direct_mallat(
    blocks: &[PrivateLegacyBlock<'_>],
    block_idx: usize,
    geometry: SubbandGeometry,
    x: u32,
    y: u32,
    reversible: bool,
    plane: &mut [i32],
    stride: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plan_w: u32,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plan_h: u32,
    band: &mut MallatBand,
    limits: &ResourceLimits,
) -> bool {
    let block = &blocks[block_idx];
    let Some(first_contrib) = block.first else {
        return false;
    };
    let w_u32 = u32::from(block.width);
    let h_u32 = u32::from(block.height);
    let w = usize::from(block.width);
    let h = usize::from(block.height);
    let count = w * h;
    let budget_ok = match (count as u64).checked_mul(8) {
        Some(bytes) => bytes <= limits.maximum_decoded_bytes(),
        None => false,
    };
    if count == 0
        || band.width != geometry.width
        || band.height != geometry.height
        || geometry.dynamic_range == 0
        || geometry.dynamic_range > 38
        || geometry.quantization_step.exponent > 31
        || geometry.quantization_step.mantissa > 2047
        || !budget_ok
    {
        return false;
    }
    let step = if reversible {
        1_i64
    } else {
        let Ok(value) = quantization_step_q16(geometry.quantization_step, geometry.dynamic_range)
        else {
            return false;
        };
        value
    };
    #[cfg(verus_keep_ghost)]
    proof! { crate::specs::part2_fused_step_nonnegative(geometry, reversible); }
    let mut next_band = *band;
    if !advance_mallat_cursor(&mut next_band, x, y, w_u32, h_u32) {
        return false;
    }
    let dst_x = (band.x as usize) + (x as usize);
    let dst_y = (band.y as usize) + (y as usize);
    let mut nz = next_band.nonzero;

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost orig_plane = plane@;
        let ghost frac = crate::specs::part1_prepare_fraction(reversible);
        let ghost orig_band = mallat_working_band(plane@, stride as nat, *band, frac);
        let ghost band_after_adv = next_band;
        let ghost b_view = private_legacy_blocks_view(blocks@);
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(
            dst_x + (block.width as nat) <= stride
                && (dst_y + (block.height as nat)) * stride <= plane.len()
        ) by (nonlinear_arith)
            requires
                dst_x == (band.x as nat) + (x as nat),
                dst_y == (band.y as nat) + (y as nat),
                x as nat + block.width as nat <= band.width as nat,
                y as nat + block.height as nat <= band.height as nat,
                band.x as nat + band.width as nat <= plan_w as nat,
                band.y as nat + band.height as nat <= plan_h as nat,
                stride == plan_w as usize,
                plane.len() == stride * (plan_h as usize);
        assert forall|r: int, c: int| 0 <= r < block.height && 0 <= c < block.width implies
            #[trigger] plane@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32 by {
            assert(!mallat_cell_visited(*band, y as int + r, x as int + c));
            assert(0 <= y as int + r < band.height && 0 <= x as int + c < band.width);
            assert(dst_y as int + r == band.y as int + (y as int + r));
            assert(dst_x as int + c == band.x as int + (x as int + c));
            let _ = plane@[(band.y as int + (y as int + r)) * (stride as int) + (band.x as int + (x as int + c))];
        }
    }

    if !decode_fast_ht_cleanup_to_i32_plane(
        block.width,
        block.height,
        block.significant_bitplanes,
        first_contrib.zero_bitplanes,
        block.ht_magnitude_bound,
        first_contrib.body,
        plane,
        stride,
        dst_x,
        dst_y,
        step,
        reversible,
        &mut nz,
        limits,
    ) {
        return false;
    }

    next_band.nonzero = nz;
    *band = next_band;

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
        let b0 = *old(band);
        let raw_plane = crate::specs::private_legacy_block_logical(
            b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
        ).plane;
        let values = crate::specs::part2_fused_values(raw_plane, geometry.roi_shift, step, reversible);
        assert(w > 0 && h > 0
            && (b0.width as nat) * (b0.height as nat) <= (plan_w as nat) * (plan_h as nat)
            && (h as int) * (w as int) == (w as int) * (h as int)) by (nonlinear_arith)
            requires count > 0, count == w * h,
                b0.width <= plan_w, b0.height <= plan_h;
        assert(crate::specs::part2_fused_shape(orig_band, raw_plane, geometry, x, y, reversible, crate::limits::resource_decoded_bytes_limit(limits)));
        assert forall|r: int, c: int| 0 <= r < h && 0 <= c < w implies
            #[trigger] crate::specs::part2_fused_cell_valid(orig_band, raw_plane, x, y, geometry.roi_shift, step, reversible, r, c) by {
            let _ = plane@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)];
            let coeff = raw_plane.coefficients[r * (w as int) + c];
            let mv = crate::specs::part2_narrow_magnitude(coeff);
            assert(mv.is_some());
            let m = mv.get_Some_0();
            assert((1u64 << 0u8) == 1u64 && (m >> 0u8) == m) by (bit_vector);
            assert(crate::specs::part1_maxshift_restore(m, 0u8) == m);
            let idx_b = (y as int + r) * (b0.width as int) + (x as int + c);
            assert(0 <= idx_b < (b0.width as int) * (b0.height as int)) by (nonlinear_arith)
                requires idx_b == (y as int + r) * (b0.width as int) + (x as int + c),
                    0 <= r < h, 0 <= c < w,
                    x as int + w as int <= b0.width as int,
                    y as int + h as int <= b0.height as int;
            crate::specs::rowwise_index(y as int + r, x as int + c, b0.width as int);
            assert(!mallat_cell_visited(b0, y as int + r, x as int + c));
            assert(!orig_band.4[idx_b]);
        }
        assert(crate::specs::part2_fused_eligible(orig_band, raw_plane, geometry, x, y, reversible, crate::limits::resource_decoded_bytes_limit(limits)));
        crate::specs::part2_fused_band_equivalent(orig_band, raw_plane, geometry, x, y, reversible, crate::limits::resource_decoded_bytes_limit(limits));
        crate::specs::fast_dwt_fused_rows_closed_form(orig_band, values, w_u32, x, y, h as nat);

        assert(mallat_cursor_valid(*band));
        assert forall|r: int, c: int|
            mallat_cell_visited(*band, r, c) == mallat_cell_visited(band_after_adv, r, c) by {}

        let after_wb = mallat_working_band(plane@, stride as nat, *band, frac);
        let expected_wb = crate::specs::part2_fused_rows(orig_band, values, w_u32, x, y, h as nat);
        assert(after_wb.3 =~= expected_wb.3) by {
            assert forall|idx: int| 0 <= idx < (band.width as int) * (band.height as int) implies
                after_wb.3[idx] == expected_wb.3[idx] by {
                crate::specs::rowwise_coordinates(idx, band.width as int, band.height as int);
                let r = idx / (band.width as int);
                let c = idx % (band.width as int);
                assert(r * (band.width as int) + c == idx);
                let _ = expected_wb.3[r * (band.width as int) + c];
                let pr = band.y as int + r;
                let pc = band.x as int + c;
                assert(0 <= pr < plan_h && 0 <= pc < plan_w);
                assert(pr * (stride as int) + pc < plane.len()) by (nonlinear_arith)
                    requires 0 <= pr < plan_h, 0 <= pc < plan_w, stride == plan_w as usize, plane.len() == stride * (plan_h as usize);
                if y as int <= r && r < y as int + h as int && x as int <= c && c < x as int + w as int {
                    let r0 = r - y as int;
                    let c0 = c - x as int;
                    assert(dst_y as int + r0 == pr && dst_x as int + c0 == pc);
                    assert(0 <= r0 * (w as int) + c0 < count as int) by (nonlinear_arith)
                        requires 0 <= r0 < h, 0 <= c0 < w, count == w * h;
                    let _ = plane@[(dst_y as int + r0) * (stride as int) + (dst_x as int + c0)];
                } else {
                    let _ = plane@[pr * (stride as int) + pc];
                }
            }
        }
        assert(after_wb.4 =~= expected_wb.4) by {
            assert forall|idx: int| 0 <= idx < (band.width as int) * (band.height as int) implies
                after_wb.4[idx] == expected_wb.4[idx] by {
                crate::specs::rowwise_coordinates(idx, band.width as int, band.height as int);
                let r = idx / (band.width as int);
                let c = idx % (band.width as int);
                assert(r * (band.width as int) + c == idx);
                let _ = expected_wb.3[r * (band.width as int) + c];
                let _ = mallat_cell_visited(band_after_adv, r, c);
            }
        }
        assert(after_wb == expected_wb);
        assert forall|r: int, c: int|
            0 <= r < band.height && 0 <= c < band.width && !mallat_cell_visited(*band, r, c) implies
            #[trigger] plane@[(band.y as int + r) * (stride as int) + (band.x as int + c)] == 0i32 by {
            let pr = band.y as int + r;
            let pc = band.x as int + c;
            assert(pr * (stride as int) + pc < plane.len()) by (nonlinear_arith)
                requires 0 <= pr < plan_h, 0 <= pc < plan_w, stride == plan_w as usize, plane.len() == stride * (plan_h as usize);
            let _ = mallat_cell_visited(band_after_adv, r, c);
            assert(mallat_cell_visited(*band, r, c) == ((y as int <= r && r < y as int + h as int && x as int <= c && c < x as int + w as int) || mallat_cell_visited(*old(band), r, c)));
            let _ = plane@[pr * (stride as int) + pc];
        }
        if !band.nonzero {
            assert forall|r: int, c: int| 0 <= r < band.height && 0 <= c < band.width implies
                #[trigger] plane@[(band.y as int + r) * (stride as int) + (band.x as int + c)] == 0i32 by {
                let pr = band.y as int + r;
                let pc = band.x as int + c;
                assert(pr * (stride as int) + pc < plane.len()) by (nonlinear_arith)
                    requires 0 <= pr < plan_h, 0 <= pc < plan_w, stride == plan_w as usize, plane.len() == stride * (plan_h as usize);
                if y as int <= r && r < y as int + h as int && x as int <= c && c < x as int + w as int {
                    let r0 = r - y as int;
                    let c0 = c - x as int;
                    assert(dst_y as int + r0 == pr && dst_x as int + c0 == pc);
                    let _ = plane@[(dst_y as int + r0) * (stride as int) + (dst_x as int + c0)];
                } else {
                    let _ = plane@[pr * (stride as int) + pc];
                }
            }
        }
        assert forall|r: int, c: int|
            0 <= r < plan_h && 0 <= c < plan_w
                && !(band.y as int <= r && r < band.y as int + band.height as int && band.x as int <= c && c < band.x as int + band.width as int) implies
            #[trigger] plane@[r * (stride as int) + c] == orig_plane[r * (stride as int) + c] by {
            assert(r * (stride as int) + c < plane.len()) by (nonlinear_arith)
                requires 0 <= r < plan_h, 0 <= c < plan_w, stride == plan_w as usize, plane.len() == stride * (plan_h as usize);
            let _ = plane@[r * (stride as int) + c];
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride == plan_w as usize,
        plan_w > 0 && plan_h > 0,
        old(plane).len() == stride * (plan_h as usize),
        block_idx < blocks.len(),
        private_legacy_blocks_fields_ok(blocks@),
        private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
        old(band).x as nat + old(band).width as nat <= plan_w as nat,
        old(band).y as nat + old(band).height as nat <= plan_h as nat,
        mallat_cursor_valid(*old(band)),
        mallat_unvisited_zero(old(plane)@, stride as nat, *old(band)),
        !old(band).nonzero ==> crate::specs::fast_dwt_region_zero(
            old(plane)@, stride as nat, old(band).x as nat, old(band).y as nat, old(band).width as nat, old(band).height as nat,
        ),
    ensures
        final(plane).len() == old(plane).len(),
        result.0 ==> ({
            let frac = crate::specs::part1_prepare_fraction(reversible);
            let b0 = *old(band);
            let b1 = *final(band);
            let b_view = private_legacy_blocks_view(blocks@);
            let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
            let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
            let input_limit = crate::limits::resource_input_byte_limit(limits);
            let work_limit = crate::limits::resource_work_limit(limits);
            let logical_plane = crate::specs::private_legacy_block_logical(
                b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
            ).plane;
            crate::specs::private_legacy_block_segment_ok(b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit)
                && b1.x == b0.x && b1.y == b0.y && b1.width == b0.width && b1.height == b0.height
                && mallat_cursor_valid(b1)
                && mallat_unvisited_zero(final(plane)@, stride as nat, b1)
                && (!b1.nonzero ==> crate::specs::fast_dwt_region_zero(
                    final(plane)@, stride as nat, b1.x as nat, b1.y as nat, b1.width as nat, b1.height as nat,
                ))
                && (forall|r: int, c: int|
                    0 <= r < plan_h && 0 <= c < plan_w
                        && !(b0.y as int <= r && r < b0.y as int + b0.height as int && b0.x as int <= c && c < b0.x as int + b0.width as int) ==>
                        #[trigger] final(plane)@[r * (stride as int) + c] == old(plane)@[r * (stride as int) + c])
                && (Ok::<(), crate::DecodeError>(()), mallat_working_band(final(plane)@, stride as nat, b1, frac))
                    == crate::specs::part2_fused_band_value(
                        mallat_working_band(old(plane)@, stride as nat, b0, frac),
                        logical_plane,
                        geometry,
                        x,
                        y,
                        reversible,
                        crate::limits::resource_decoded_bytes_limit(limits),
                    )
        }),
))]
fn decode_and_place_band_mallat(
    blocks: &[PrivateLegacyBlock<'_>],
    block_idx: usize,
    geometry: SubbandGeometry,
    x: u32,
    y: u32,
    reversible: bool,
    plane: &mut [i32],
    stride: usize,
    plan_w: u32,
    plan_h: u32,
    band: &mut MallatBand,
    mut scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    ht_scratch: &mut HtCompactScratch,
    fast_scratch: &mut FastLegacyScratch,
    limits: &ResourceLimits,
) -> (bool, Vec<u64>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b_view = private_legacy_blocks_view(blocks@);
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
    }
    let block = &blocks[block_idx];
    match block.first {
        None => {
            if !skip_empty_block_mallat(
                block.width,
                block.height,
                plane,
                stride,
                plan_w,
                plan_h,
                band,
                geometry,
                x,
                y,
                reversible,
                limits,
            ) {
                return (false, scratch);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(b_view[block_idx as int].contributions.len() == 0);
                assert(crate::specs::private_legacy_block_segment_ok(
                    b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
                ));
                assert(crate::specs::tier1_empty_plane(block.width, block.height).get_Ok_0().coefficients
                    =~= crate::specs::private_legacy_empty_plane(block.width, block.height).coefficients);
                assert(crate::specs::private_legacy_block_logical(
                    b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
                ).plane == crate::specs::private_legacy_empty_plane(block.width, block.height));
            }
        }
        Some(first_contrib) => {
            let count = usize::from(block.width) * usize::from(block.height);
            if matches!(block.style.block_coding, Tier1BlockCoding::HighThroughput) {
                if geometry.roi_shift == 0 && block.width <= 64 {
                    if !decode_and_place_ht_direct_mallat(
                        blocks, block_idx, geometry, x, y, reversible, plane, stride, plan_w,
                        plan_h, band, limits,
                    ) {
                        return (false, scratch);
                    }
                } else {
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
                    if !place_compact_words_to_mallat_i32(
                        block.width,
                        block.height,
                        &ht_words[..count],
                        plane,
                        stride,
                        plan_w,
                        plan_h,
                        band,
                        geometry,
                        x,
                        y,
                        reversible,
                        limits,
                    ) {
                        return (false, scratch);
                    }
                }
            } else {
                let eff_bp = block.significant_bitplanes - first_contrib.zero_bitplanes;
                let samples = u64::from(block.width) * u64::from(block.height);
                let direct_eligible = if block.extra.is_empty() {
                    true
                } else if block.safe_prefix_state == u8::MAX
                    && limits.maximum_work_units() <= u64::MAX / 2
                {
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
                let mut placed_direct = false;
                if direct_eligible {
                    let body: &[u8] = if block.extra.is_empty() {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
                            let cs = b_view[block_idx as int].contributions;
                            assert(cs.drop_last() =~= Seq::<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>::empty());
                            assert(crate::specs::private_legacy_concat_body(cs) =~= first_contrib.body@);
                        }
                        first_contrib.body
                    } else {
                        if !gather_private_legacy_body(block, concat_buf) {
                            return (false, scratch);
                        }
                        concat_buf.as_slice()
                    };
                    let direct = decode_fast_legacy_to_mallat_i32(
                        block.width,
                        block.height,
                        eff_bp,
                        first_contrib.zero_bitplanes,
                        block.allow_multiple_ht_sets,
                        block.ht_magnitude_bound,
                        block.orientation,
                        block.style,
                        body,
                        block.total_passes,
                        geometry,
                        x,
                        y,
                        reversible,
                        plane,
                        stride,
                        plan_w,
                        plan_h,
                        band,
                        fast_scratch,
                        limits,
                    );
                    match direct {
                        FastLegacyDirectStatus::Placed => {
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                let b = b_view[block_idx as int];
                                let cs = b.contributions;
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
                            placed_direct = true;
                        }
                        FastLegacyDirectStatus::Overflow => {
                            return (false, scratch);
                        }
                        FastLegacyDirectStatus::Declined => {}
                    }
                }
                if !placed_direct {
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
                    if !place_compact_words_to_mallat_i32(
                        block.width,
                        block.height,
                        &scratch[..count],
                        plane,
                        stride,
                        plan_w,
                        plan_h,
                        band,
                        geometry,
                        x,
                        y,
                        reversible,
                        limits,
                    ) {
                        return (false, scratch);
                    }
                }
            }
        }
    }
    (true, scratch)
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride == plan.width as usize,
        old(plane).len() == stride * (plan.height as usize),
        placement.subband_index < old(bands).len(),
        old(bands).len() <= plan.subbands.len(),
        placement.precinct_index < precincts.len(),
        placement.decoder_index < precincts@[placement.precinct_index as int].block_count,
        precincts@[placement.precinct_index as int].block_base + placement.decoder_index < blocks.len(),
        private_legacy_blocks_fields_ok(blocks@),
        private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
        private_legacy_precincts_layout_ok(precincts@, blocks.len() as nat),
        mallat_layout_valid(old(bands)@, plan.subbands@, coding_style, plan.output_resolution, plan.width, plan.height),
        forall|i: int| 0 <= i < old(bands).len() ==> {
            let b = #[trigger] old(bands)@[i];
            mallat_cursor_valid(b)
                && mallat_unvisited_zero(old(plane)@, stride as nat, b)
                && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(
                    old(plane)@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat,
                ))
        },
    ensures
        final(plane).len() == old(plane).len(),
        final(bands).len() == old(bands).len(),
        result.0 ==> ({
            let frac = crate::specs::part1_prepare_fraction(reversible);
            let b_view = private_legacy_blocks_view(blocks@);
            let block_idx = precincts@[placement.precinct_index as int].block_base + placement.decoder_index;
            let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
            let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
            let input_limit = crate::limits::resource_input_byte_limit(limits);
            let work_limit = crate::limits::resource_work_limit(limits);
            let planes = crate::specs::part2_precinct_decoder_planes(
                private_legacy_precincts_logical(precincts@, b_view, limits),
            );
            crate::specs::private_legacy_block_segment_ok(b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit)
                && mallat_layout_valid(final(bands)@, plan.subbands@, coding_style, plan.output_resolution, plan.width, plan.height)
                && (forall|i: int| 0 <= i < final(bands).len() ==> {
                    let b = #[trigger] final(bands)@[i];
                    mallat_cursor_valid(b)
                        && mallat_unvisited_zero(final(plane)@, stride as nat, b)
                        && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(
                            final(plane)@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat,
                        ))
                })
                && crate::specs::part1_prepare_placement(
                    (mallat_working_bands(old(plane)@, stride as nat, old(bands)@, frac), init_bytes),
                    plan.subbands@,
                    planes,
                    placement,
                    reversible,
                    crate::limits::resource_decoded_bytes_limit(limits),
                ) == (Ok::<(), crate::DecodeError>(()), (mallat_working_bands(final(plane)@, stride as nat, final(bands)@, frac), init_bytes))
        }),
))]
fn place_selected_block_mallat(
    placement: ProgressionCodeBlockPlacement,
    plan: &PlannedTileComponent,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    coding_style: codestream::CodingStyle,
    reversible: bool,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] init_bytes: u64,
    precincts: &[PrivateLegacyPrecinct],
    blocks: &[PrivateLegacyBlock<'_>],
    plane: &mut [i32],
    stride: usize,
    bands: &mut [MallatBand],
    scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    ht_scratch: &mut HtCompactScratch,
    fast_scratch: &mut FastLegacyScratch,
    limits: &ResourceLimits,
) -> (bool, Vec<u64>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost expected_fraction_bits = crate::specs::part1_prepare_fraction(reversible);
        let ghost b_view = private_legacy_blocks_view(blocks@);
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
        let ghost planes = crate::specs::part2_precinct_decoder_planes(
            private_legacy_precincts_logical(precincts@, b_view, limits),
        );
        let ghost before_plane = plane@;
        let ghost before_bands = bands@;
        let ghost before_wb = mallat_working_bands(plane@, stride as nat, bands@, expected_fraction_bits);
    }
    let prec = &precincts[placement.precinct_index];
    let block_idx = prec.block_base + placement.decoder_index;
    let geometry = plan.subbands[placement.subband_index];
    let mut band = bands[placement.subband_index];
    let (ok, scratch) = decode_and_place_band_mallat(
        blocks,
        block_idx,
        geometry,
        placement.x,
        placement.y,
        reversible,
        plane,
        stride,
        plan.width,
        plan.height,
        &mut band,
        scratch,
        concat_buf,
        ht_scratch,
        fast_scratch,
        limits,
    );
    if !ok {
        return (false, scratch);
    }
    bands[placement.subband_index] = band;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(private_legacy_slot_decoders);
        let sb_i = placement.subband_index as int;
        mallat_layout_valid_cursor_update(
            before_bands, bands@, plan.subbands@, coding_style, plan.output_resolution, plan.width, plan.height,
        );
        assert forall|j: int| 0 <= j < bands.len() && j != sb_i implies {
            let b = #[trigger] bands@[j];
            mallat_working_band(plane@, stride as nat, b, expected_fraction_bits) == before_wb[j]
                && mallat_cursor_valid(b)
                && mallat_unvisited_zero(plane@, stride as nat, b)
                && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(
                    plane@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat,
                ))
        } by {
            let _ = before_bands[j];
            if j < sb_i {
                assert(mallat_rects_disjoint(before_bands[j], before_bands[sb_i]));
            } else {
                assert(mallat_rects_disjoint(before_bands[sb_i], before_bands[j]));
            }
            mallat_disjoint_preserve_other(before_plane, plane@, stride as nat, before_bands[sb_i], before_bands[j], plan.width as nat, plan.height as nat);
        }
        assert forall|i: int| 0 <= i < bands.len() implies {
            let b = #[trigger] bands@[i];
            mallat_cursor_valid(b)
                && mallat_unvisited_zero(plane@, stride as nat, b)
                && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(
                    plane@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat,
                ))
        } by {
            if i == sb_i {
                assert(bands@[i] == band);
            }
        }
        let after_wb = mallat_working_bands(plane@, stride as nat, bands@, expected_fraction_bits);
        assert(after_wb =~= before_wb.update(sb_i, mallat_working_band(plane@, stride as nat, bands@[sb_i], expected_fraction_bits)));
        let logical_plane = crate::specs::private_legacy_block_logical(
            b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
        ).plane;
        assert(planes[placement.precinct_index as int][placement.decoder_index as int] == logical_plane);
        mallat_fused_band_to_prepare_placement(
            before_wb,
            after_wb,
            init_bytes,
            plan.subbands@,
            planes,
            placement,
            logical_plane,
            reversible,
            crate::limits::resource_decoded_bytes_limit(limits),
        );
    }
    (true, scratch)
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        block_idx < blocks.len(),
        private_legacy_blocks_fields_ok(blocks@),
        private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
    ensures
        result.0 ==> crate::specs::private_legacy_block_segment_ok(
            private_legacy_blocks_view(blocks@)[block_idx as int],
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        ),
))]
fn decode_discarded_block_mallat(
    blocks: &[PrivateLegacyBlock<'_>],
    block_idx: usize,
    mut scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    ht_scratch: &mut HtCompactScratch,
    fast_scratch: &mut FastLegacyScratch,
    limits: &ResourceLimits,
) -> (bool, Vec<u64>) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost b_view = private_legacy_blocks_view(blocks@);
        let ghost pass_limit = crate::limits::resource_code_block_pass_limit(limits);
        let ghost byte_limit = crate::limits::resource_code_block_byte_limit(limits);
        let ghost input_limit = crate::limits::resource_input_byte_limit(limits);
        let ghost work_limit = crate::limits::resource_work_limit(limits);
    }
    let block = &blocks[block_idx];
    if let Some(first_contrib) = block.first {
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
            let eff_bp = block.significant_bitplanes - first_contrib.zero_bitplanes;
            let samples = u64::from(block.width) * u64::from(block.height);
            let direct_eligible = if block.extra.is_empty() {
                true
            } else if block.safe_prefix_state == u8::MAX
                && limits.maximum_work_units() <= u64::MAX / 2
            {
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
            let mut discarded_direct = false;
            if direct_eligible {
                let body: &[u8] = if block.extra.is_empty() {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        reveal_with_fuel(crate::specs::private_legacy_concat_body, 2);
                        let cs = b_view[block_idx as int].contributions;
                        assert(cs.drop_last() =~= Seq::<(crate::specs::Part1CodeBlockContribution, Seq<u8>)>::empty());
                        assert(crate::specs::private_legacy_concat_body(cs) =~= first_contrib.body@);
                    }
                    first_contrib.body
                } else {
                    if !gather_private_legacy_body(block, concat_buf) {
                        return (false, scratch);
                    }
                    concat_buf.as_slice()
                };
                if try_decode_fast_legacy_discard(
                    block.width,
                    block.height,
                    eff_bp,
                    first_contrib.zero_bitplanes,
                    block.allow_multiple_ht_sets,
                    block.ht_magnitude_bound,
                    block.orientation,
                    block.style,
                    body,
                    block.total_passes,
                    fast_scratch,
                    limits,
                ) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let b = b_view[block_idx as int];
                        let cs = b.contributions;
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
                    }
                    discarded_direct = true;
                }
            }
            if !discarded_direct {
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
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(b_view[block_idx as int].contributions.len() == 0);
            assert(crate::specs::private_legacy_block_segment_ok(
                b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit,
            ));
        }
    }
    (true, scratch)
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride == plan.width as usize,
        old(plane).len() == stride * (plan.height as usize),
        old(bands).len() <= plan.subbands.len(),
        placement.precinct_index < precincts.len(),
        placement.decoder_index < precincts@[placement.precinct_index as int].block_count,
        precincts@[placement.precinct_index as int].block_base + placement.decoder_index < blocks.len(),
        private_legacy_blocks_fields_ok(blocks@),
        private_legacy_blocks_valid(private_legacy_blocks_view(blocks@), limits),
        private_legacy_precincts_layout_ok(precincts@, blocks.len() as nat),
        mallat_layout_valid(old(bands)@, plan.subbands@, coding_style, plan.output_resolution, plan.width, plan.height),
        forall|i: int| 0 <= i < old(bands).len() ==> {
            let b = #[trigger] old(bands)@[i];
            mallat_cursor_valid(b)
                && mallat_unvisited_zero(old(plane)@, stride as nat, b)
                && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(
                    old(plane)@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat,
                ))
        },
    ensures
        final(plane).len() == old(plane).len(),
        final(bands).len() == old(bands).len(),
        result.0 ==> ({
            let frac = crate::specs::part1_prepare_fraction(reversible);
            let b_view = private_legacy_blocks_view(blocks@);
            let block_idx = precincts@[placement.precinct_index as int].block_base + placement.decoder_index;
            let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
            let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
            let input_limit = crate::limits::resource_input_byte_limit(limits);
            let work_limit = crate::limits::resource_work_limit(limits);
            let planes = crate::specs::part2_precinct_decoder_planes(
                private_legacy_precincts_logical(precincts@, b_view, limits),
            );
            crate::specs::private_legacy_block_segment_ok(b_view[block_idx as int], pass_limit, byte_limit, input_limit, work_limit)
                && mallat_layout_valid(final(bands)@, plan.subbands@, coding_style, plan.output_resolution, plan.width, plan.height)
                && (forall|i: int| 0 <= i < final(bands).len() ==> {
                    let b = #[trigger] final(bands)@[i];
                    mallat_cursor_valid(b)
                        && mallat_unvisited_zero(final(plane)@, stride as nat, b)
                        && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(
                            final(plane)@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat,
                        ))
                })
                && crate::specs::part1_prepare_placement(
                    (mallat_working_bands(old(plane)@, stride as nat, old(bands)@, frac), init_bytes),
                    plan.subbands@,
                    planes,
                    placement,
                    reversible,
                    crate::limits::resource_decoded_bytes_limit(limits),
                ) == (Ok::<(), crate::DecodeError>(()), (mallat_working_bands(final(plane)@, stride as nat, final(bands)@, frac), init_bytes))
        }),
))]
fn place_one_private_legacy_block_mallat(
    placement: ProgressionCodeBlockPlacement,
    plan: &PlannedTileComponent,
    coding_style: codestream::CodingStyle,
    reversible: bool,
    init_bytes: u64,
    precincts: &[PrivateLegacyPrecinct],
    blocks: &[PrivateLegacyBlock<'_>],
    plane: &mut [i32],
    stride: usize,
    bands: &mut [MallatBand],
    scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    ht_scratch: &mut HtCompactScratch,
    fast_scratch: &mut FastLegacyScratch,
    limits: &ResourceLimits,
) -> (bool, Vec<u64>) {
    if placement.subband_index < bands.len() {
        place_selected_block_mallat(
            placement,
            plan,
            coding_style,
            reversible,
            init_bytes,
            precincts,
            blocks,
            plane,
            stride,
            bands,
            scratch,
            concat_buf,
            ht_scratch,
            fast_scratch,
            limits,
        )
    } else {
        let prec = &precincts[placement.precinct_index];
        let block_idx = prec.block_base + placement.decoder_index;
        let (ok, scratch) = decode_discarded_block_mallat(
            blocks,
            block_idx,
            scratch,
            concat_buf,
            ht_scratch,
            fast_scratch,
            limits,
        );
        if !ok {
            return (false, scratch);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(crate::specs::part1_prepare_placement);
        }
        (true, scratch)
    }
}

pub(super) struct MallatPlaneI32 {
    pub(super) component: u16,
    pub(super) x: u32,
    pub(super) y: u32,
    pub(super) width: u32,
    pub(super) height: u32,
    pub(super) fraction_bits: u8,
    pub(super) samples: Vec<i32>,
}

#[cfg(verus_keep_ghost)]
verus! {

pub(super) open spec fn mallat_plane_i32_view(
    p: MallatPlaneI32,
) -> crate::specs::Part1AssemblyTile {
    (
        p.component,
        p.x,
        p.y,
        p.width,
        p.height,
        p.fraction_bits,
        Seq::new(p.samples@.len(), |i: int| p.samples@[i] as i64),
    )
}

pub(super) open spec fn mallat_planes_i32_view(
    planes: Seq<MallatPlaneI32>,
) -> Seq<crate::specs::Part1AssemblyTile> {
    Seq::new(planes.len(), |i: int| mallat_plane_i32_view(planes[i]))
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result ==> final(buf)@ == Seq::new(area as nat, |_k: int| 0i32),
))]
fn prepare_zeroed_i32_plane(buf: &mut Vec<i32>, area: usize) -> bool {
    buf.clear();
    if area == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(buf@ =~= Seq::new(0nat, |_k: int| 0i32));
        }
        return true;
    }
    if crate::allocation::reserve_additional(buf, area).is_err() {
        return false;
    }
    buf.resize(area, 0_i32);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < area as int implies buf@[k] == 0i32 by {
            assert(vstd::pervasive::cloned::<i32>(0i32, buf@[k]));
        }
        assert(buf@ =~= Seq::new(area as nat, |_k: int| 0i32));
    }
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(40), verus_spec(result =>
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
            Some(plane_i32) => {
                let b_view = private_legacy_blocks_view(blocks@);
                let pass_limit = crate::limits::resource_code_block_pass_limit(limits);
                let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
                let input_limit = crate::limits::resource_input_byte_limit(limits);
                let work_limit = crate::limits::resource_work_limit(limits);
                plane_i32.component == plan.component
                    && plane_i32.x == plan.x
                    && plane_i32.y == plan.y
                    && plane_i32.width == plan.width
                    && plane_i32.height == plan.height
                    && (plane_i32.fraction_bits == 0u8 || plane_i32.fraction_bits == 16u8)
                    && plane_i32.samples.len() == (plane_i32.width as nat) * (plane_i32.height as nat)
                    && (forall|k: int| comp_block_start as int <= k && k < comp_block_start as int + plan.placements.len() as int ==>
                        crate::specs::private_legacy_block_segment_ok(b_view[k], pass_limit, byte_limit, input_limit, work_limit))
                    && Ok::<crate::specs::Part1AssemblyTile, crate::DecodeError>(mallat_plane_i32_view(plane_i32))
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
pub(super) fn reconstruct_private_legacy_component_mallat_i32_into(
    plan: &PlannedTileComponent,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] comp_block_start: usize,
    first: &TilePartPayload<'_>,
    precincts: &[PrivateLegacyPrecinct],
    blocks: &[PrivateLegacyBlock<'_>],
    mut plane: Vec<i32>,
    mut scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    ht_scratch: &mut HtCompactScratch,
    fast_scratch: &mut FastLegacyScratch,
    dwt_scratch: &mut FastDwtScratch,
    limits: &ResourceLimits,
) -> (Option<MallatPlaneI32>, Vec<u64>) {
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    if crate::deadline::checkpoint().is_err() {
        return (None, scratch);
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
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    let Some((mut bands, init_bytes)) =
        build_mallat_layout(plan, coding_style, selected_subbands, reversible, limits)
    else {
        return (None, scratch);
    };
    let stride = plan.width as usize;
    let area = stride * (plan.height as usize);
    if !prepare_zeroed_i32_plane(&mut plane, area) {
        return (None, scratch);
    }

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
        let ghost initial_working = (
            mallat_working_bands(plane@, stride as nat, bands@, expected_fraction_bits),
            init_bytes,
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part1_prepare_placements);
        assert forall|i: int| 0 <= i < bands.len() implies {
            let b = #[trigger] bands@[i];
            mallat_cursor_valid(b)
                && mallat_unvisited_zero(plane@, stride as nat, b)
                && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(
                    plane@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat,
                ))
        } by {
            mallat_zero_band_facts(plane@, plan.width as nat, plan.height as nat, bands@[i], expected_fraction_bits);
        }
    }

    // Phase 1: decode and place contributed blocks directly into the i32 Mallat pyramid.
    let mut p_idx = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p_idx <= plan.placements.len(),
            stride == plan.width as usize && area == stride * (plan.height as usize),
            plane.len() == area,
            bands.len() == selected_subbands,
            selected_subbands <= plan.subbands.len(),
            expected_fraction_bits == crate::specs::part1_prepare_fraction(reversible),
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
            mallat_layout_valid(bands@, plan.subbands@, coding_style, plan.output_resolution, plan.width, plan.height),
            forall|i: int| 0 <= i < bands.len() ==> {
                let b = #[trigger] bands@[i];
                mallat_cursor_valid(b)
                    && mallat_unvisited_zero(plane@, stride as nat, b)
                    && (!b.nonzero ==> crate::specs::fast_dwt_region_zero(
                        plane@, stride as nat, b.x as nat, b.y as nat, b.width as nat, b.height as nat,
                    ))
            },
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
            ) == (Ok::<(), crate::DecodeError>(()), (mallat_working_bands(plane@, stride as nat, bands@, expected_fraction_bits), init_bytes)),
        decreases plan.placements.len() - p_idx,
    ))]
    while p_idx < plan.placements.len() {
        let placement: ProgressionCodeBlockPlacement = plan.placements[p_idx];
        let (ok, next_scratch) = place_one_private_legacy_block_mallat(
            placement,
            plan,
            coding_style,
            reversible,
            init_bytes,
            precincts,
            blocks,
            &mut plane,
            stride,
            &mut bands,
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

    // Phase 2: O(selected_subbands) coverage verification via cursors.
    let mut bi = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bi <= bands.len(),
            forall|k: int| 0 <= k < bands.len() ==> mallat_cursor_valid(#[trigger] bands@[k]),
            forall|k: int| 0 <= k < bi ==> mallat_band_complete(#[trigger] bands@[k]),
        decreases bands.len() - bi,
    ))]
    while bi < bands.len() {
        let b = bands[bi];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(mallat_cursor_valid(bands@[bi as int]));
        }
        if b.width > 0
            && b.height > 0
            && (b.cur_x != b.width
                || (b.cur_y != b.prec_y && b.prec_x + b.prec_w != b.width)
                || (b.prec_x != 0 && b.cur_y + b.row_h != b.prec_y + b.prec_h)
                || b.cur_y + b.row_h != b.height)
        {
            return (None, scratch);
        }
        bi += 1;
    }

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost placed_wb = mallat_working_bands(plane@, stride as nat, bands@, expected_fraction_bits);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(crate::specs::part1_prepare_coverage(placed_wb) == Ok(())) by {
            assert forall|b: int, i: int| 0 <= b < placed_wb.len() && 0 <= i < placed_wb[b].4.len() implies
                placed_wb[b].4[i] by {
                let mb = bands@[b];
                assert(mb.width > 0 && mb.height > 0) by(nonlinear_arith)
                    requires 0 <= i < (mb.width as int) * (mb.height as int);
                crate::specs::rowwise_coordinates(i, mb.width as int, mb.height as int);
            }
        }
    }

    // Phase 3: in-place Mallat pyramid inverse DWT across resolutions 1..=output_resolution.
    if !run_mallat_dwt_levels(
        &mut plane,
        stride,
        &bands,
        plan,
        coding_style,
        reversible,
        limits,
        dwt_scratch,
    ) {
        return (None, scratch);
    }

    let plane_i32 = MallatPlaneI32 {
        component: plan.component,
        x: plan.x,
        y: plan.y,
        width: plan.width,
        height: plan.height,
        fraction_bits: expected_fraction_bits,
        samples: plane,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part2_prepare_component);
        assert(mallat_plane_i32_view(plane_i32).6
            =~= crate::specs::fast_dwt_region(plane_i32.samples@, stride as nat, 0, 0, plan.width as nat, plan.height as nat)) by {
            assert forall|idx: int| 0 <= idx < area as int implies
                mallat_plane_i32_view(plane_i32).6[idx]
                    == crate::specs::fast_dwt_region(plane_i32.samples@, stride as nat, 0, 0, plan.width as nat, plan.height as nat)[idx] by {
                crate::specs::rowwise_coordinates(idx, plan.width as int, plan.height as int);
                let r = idx / (plan.width as int);
                let c = idx % (plan.width as int);
                assert(r * (stride as int) + c == idx);
            }
        }
    }
    (Some(plane_i32), scratch)
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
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
pub(super) fn reconstruct_private_legacy_component_mallat(
    plan: &PlannedTileComponent,
    comp_block_start: usize,
    first: &TilePartPayload<'_>,
    precincts: &[PrivateLegacyPrecinct],
    blocks: &[PrivateLegacyBlock<'_>],
    scratch: Vec<u64>,
    concat_buf: &mut Vec<u8>,
    ht_scratch: &mut HtCompactScratch,
    fast_scratch: &mut FastLegacyScratch,
    dwt_scratch: &mut FastDwtScratch,
    limits: &ResourceLimits,
) -> (Option<PreparedTileComponent>, Vec<u64>) {
    let (plane_opt, scratch) = reconstruct_private_legacy_component_mallat_i32_into(
        plan,
        comp_block_start,
        first,
        precincts,
        blocks,
        Vec::new(),
        scratch,
        concat_buf,
        ht_scratch,
        fast_scratch,
        dwt_scratch,
        limits,
    );
    let Some(plane_i32) = plane_opt else {
        return (None, scratch);
    };
    let area = plane_i32.samples.len();
    let Ok(mut samples) = crate::allocation::empty_with_capacity::<i64>(area) else {
        return (None, scratch);
    };
    let mut si = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            si <= area,
            area == plane_i32.samples.len(),
            samples.len() == si,
            forall|k: int| 0 <= k < si ==> samples@[k] == plane_i32.samples@[k] as i64,
        decreases area - si,
    ))]
    while si < area {
        samples.push(i64::from(plane_i32.samples[si]));
        si += 1;
    }
    let prepared_comp = PreparedTileComponent {
        component: plane_i32.component,
        x: plane_i32.x,
        y: plane_i32.y,
        width: plane_i32.width,
        height: plane_i32.height,
        fraction_bits: plane_i32.fraction_bits,
        samples,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(super::prepared_component_view);
        assert(prepared_comp.samples@ =~= mallat_plane_i32_view(plane_i32).6);
    }
    (Some(prepared_comp), scratch)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    fn fresh_band(width: u32, height: u32) -> MallatBand {
        MallatBand {
            x: 0,
            y: 0,
            width,
            height,
            prec_x: 0,
            prec_y: 0,
            prec_w: 0,
            prec_h: 0,
            cur_x: 0,
            cur_y: 0,
            row_h: 0,
            nonzero: false,
        }
    }

    fn is_complete(b: MallatBand) -> bool {
        b.width == 0
            || b.height == 0
            || (b.cur_x == b.width
                && (b.cur_y == b.prec_y || b.prec_x + b.prec_w == b.width)
                && (b.prec_x == 0 || b.cur_y + b.row_h == b.prec_y + b.prec_h)
                && b.cur_y + b.row_h == b.height)
    }

    #[test]
    fn mallat_cursor_accepts_single_and_multi_precinct_tilings() {
        // 1. Multi-precinct grid with odd edge sizes: 200x180 band, 128x128 precincts, 64x64 blocks.
        let mut band = fresh_band(200, 180);
        let precincts = [
            // Precinct row 0 (y=0..128)
            (0_u32, 0_u32, 128_u32, 128_u32),
            (128, 0, 200, 128),
            // Precinct row 1 (y=128..180)
            (0, 128, 128, 180),
            (128, 128, 200, 180),
        ];
        for (px0, py0, px1, py1) in precincts {
            let mut y = py0;
            while y < py1 {
                let h = (py1 - y).min(64);
                let mut x = px0;
                while x < px1 {
                    let w = (px1 - x).min(64);
                    assert!(
                        advance_mallat_cursor(&mut band, x, y, w, h),
                        "failed at ({x}, {y}, {w}, {h})"
                    );
                    x += w;
                }
                y += h;
            }
        }
        assert!(is_complete(band));

        // 2. 1-block-wide multi-row precincts: 100x120 band, 64x120 precincts, 64x64 blocks.
        let mut narrow = fresh_band(100, 120);
        for (x, y, w, h) in [
            (0, 0, 64, 64),
            (0, 64, 64, 56),
            (64, 0, 36, 64),
            (64, 64, 36, 56),
        ] {
            assert!(advance_mallat_cursor(&mut narrow, x, y, w, h));
        }
        assert!(is_complete(narrow));

        // 3. Reject overlapping or skipped placement without mutating cursor.
        let mut bad = fresh_band(128, 128);
        assert!(advance_mallat_cursor(&mut bad, 0, 0, 64, 64));
        assert!(!advance_mallat_cursor(&mut bad, 0, 0, 64, 64));
        assert!(!advance_mallat_cursor(&mut bad, 64, 64, 64, 64));
        assert!(!is_complete(bad));
    }
}
