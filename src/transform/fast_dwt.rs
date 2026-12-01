#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) const MAX_5_3_1D_INPUT: i32 = 134_217_728;
pub(crate) const MAX_9_7_1D_INPUT: i32 = 67_108_864;
const STRIP_WIDTH: usize = 64;

const K_LOW: i64 = 80_621;
const K_HIGH: i64 = 53_274;
const LIFT_0: i64 = 29_066;
const LIFT_1: i64 = 57_862;
const LIFT_2: i64 = -3_472;
const LIFT_3: i64 = -103_949;

pub(crate) struct FastDwtScratch {
    l_buf: Vec<i32>,
    h_buf: Vec<i32>,
    strip_l: Vec<i32>,
    strip_h: Vec<i32>,
}

impl FastDwtScratch {
    pub(crate) fn new() -> Self {
        Self {
            l_buf: Vec::new(),
            h_buf: Vec::new(),
            strip_l: Vec::new(),
            strip_h: Vec::new(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result ==> final(buf).len() == len,
))]
fn ensure_i32_len(buf: &mut Vec<i32>, len: usize) -> bool {
    if buf.len() < len {
        let extra = len - buf.len();
        if crate::allocation::reserve_additional(buf, extra).is_err() {
            return false;
        }
        buf.resize(len, 0_i32);
    } else if buf.len() > len {
        buf.truncate(len);
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        src.len() == dst.len(),
        -134_217_728i32 <= bound && bound <= 134_217_728i32,
        bound >= 0,
    ensures
        final(dst).len() == old(dst).len(),
        result ==> (
            final(dst)@ == src@
                && (forall|i: int| 0 <= i < src.len() ==> -bound <= #[trigger] src@[i] <= bound)
        ),
))]
#[inline]
fn copy_checked_i32(src: &[i32], dst: &mut [i32], bound: i32) -> bool {
    let n = src.len();
    let neg_bound = -bound;
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == src.len(),
            dst.len() == n && old(dst).len() == n,
            neg_bound == -bound,
            forall|k: int| 0 <= k < i ==> dst@[k] == src@[k] && -bound <= #[trigger] src@[k] <= bound,
        decreases n - i,
    ))]
    while i < n {
        let v = src[i];
        if v < neg_bound || v > bound {
            return false;
        }
        dst[i] = v;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(dst@ =~= src@);
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        src.len() == dst.len(),
        factor == K_LOW || factor == K_HIGH,
    ensures
        final(dst).len() == old(dst).len(),
        result ==> (
            forall|i: int| 0 <= i < src.len() ==>
                -MAX_9_7_1D_INPUT <= #[trigger] src@[i] <= MAX_9_7_1D_INPUT
                    && final(dst)@[i] == (((((src@[i] as i64) * factor + 32768i64) as i64) >> 16i64) as i32)
        ),
))]
#[inline]
fn copy_scale_checked_9_7(src: &[i32], dst: &mut [i32], factor: i64) -> bool {
    let n = src.len();
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == src.len(),
            dst.len() == n && old(dst).len() == n,
            factor == K_LOW || factor == K_HIGH,
            forall|k: int| 0 <= k < i ==>
                -MAX_9_7_1D_INPUT <= #[trigger] src@[k] <= MAX_9_7_1D_INPUT
                    && dst@[k] == (((((src@[k] as i64) * factor + 32768i64) as i64) >> 16i64) as i32),
        decreases n - i,
    ))]
    while i < n {
        let v = src[i];
        #[allow(
            clippy::manual_range_contains,
            reason = "Direct comparisons keep Verus invariants simple."
        )]
        if v < -MAX_9_7_1D_INPUT || v > MAX_9_7_1D_INPUT {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let out_b = if factor == K_LOW { 83_000_000i64 } else { 55_000_000i64 };
            crate::specs::fast_dwt_q16_mul_bound(v as i64, factor, MAX_9_7_1D_INPUT as i64, out_b);
        }
        dst[i] = ((i64::from(v) * factor + 32_768) >> 16) as i32;
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        target.len() + src.len() >= 2,
        target.len() + src.len() <= usize::MAX,
        target.len() == if target_first {
            (target.len() + src.len()) / 2 + (target.len() + src.len()) % 2
        } else {
            (target.len() + src.len()) / 2
        },
        forall|i: int| 0 <= i < old(target).len() ==> -134_217_728i32 <= #[trigger] old(target)[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < src.len() ==> -134_217_728i32 <= #[trigger] src[i] <= 134_217_728i32,
    ensures
        final(target).len() == old(target).len(),
        forall|i: int| 0 <= i < final(target).len() ==> {
            let left = if target_first {
                if i == 0 { src[0] } else { src[i - 1] }
            } else {
                src[i]
            };
            let right = if target_first {
                if i < src.len() { src[i] } else { src[src.len() - 1] }
            } else {
                if i + 1 < src.len() { src[i + 1] } else { src[src.len() - 1] }
            };
            #[trigger] final(target)[i] == (old(target)[i] as int - ((((left as int) + (right as int) + 2) as i32) >> 2i32) as int) as i32
                && -210_000_000i32 <= final(target)[i] <= 210_000_000i32
        },
))]
#[inline]
fn lift_5_3_update_1d(target: &mut [i32], src: &[i32], target_first: bool) {
    let tn = target.len();
    let sn = src.len();
    if target_first {
        let s0 = src[0];
        #[cfg(verus_keep_ghost)]
        proof! {
            let sum = (s0 as int + s0 as int + 2) as i32;
            assert(-75_000_000i32 <= (sum >> 2i32) <= 75_000_000i32) by(bit_vector)
                requires -300_000_000i32 <= sum <= 300_000_000i32;
        }
        target[0] -= (s0 + s0 + 2) >> 2;
        let mid_end = if tn < sn { tn } else { sn };
        let mut i = 1_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i && i <= mid_end,
                mid_end == if tn < sn { tn } else { sn },
                tn == target.len() && tn == old(target).len() && sn == src.len(),
                tn == sn || tn == sn + 1,
                target_first,
                forall|k: int| 0 <= k < sn ==> -134_217_728i32 <= #[trigger] src[k] <= 134_217_728i32,
                forall|k: int| i <= k < tn ==> #[trigger] target@[k] == old(target)@[k] && -134_217_728i32 <= old(target)@[k] <= 134_217_728i32,
                forall|k: int| 0 <= k < i ==> {
                    let left = if k == 0 { src[0] } else { src[k - 1] };
                    let right = if k < sn { src[k] } else { src[sn - 1] };
                    #[trigger] target@[k] == (old(target)@[k] as int - ((((left as int) + (right as int) + 2) as i32) >> 2i32) as int) as i32
                        && -210_000_000i32 <= target@[k] <= 210_000_000i32
                },
            decreases mid_end - i,
        ))]
        while i < mid_end {
            let a = src[i - 1];
            let b = src[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[i as int] == old(target)@[i as int]);
                let sum = (a as int + b as int + 2) as i32;
                assert(-75_000_000i32 <= (sum >> 2i32) <= 75_000_000i32) by(bit_vector)
                    requires -300_000_000i32 <= sum <= 300_000_000i32;
            }
            target[i] -= (a + b + 2) >> 2;
            i += 1;
        }
        if tn > sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[(tn - 1) as int] == old(target)@[(tn - 1) as int]);
                let sum = (sl as int + sl as int + 2) as i32;
                assert(-75_000_000i32 <= (sum >> 2i32) <= 75_000_000i32) by(bit_vector)
                    requires -300_000_000i32 <= sum <= 300_000_000i32;
            }
            target[tn - 1] -= (sl + sl + 2) >> 2;
        }
    } else {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        let mut i = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= mid_end,
                mid_end == if tn < sn - 1 { tn as int } else { sn - 1 },
                tn == target.len() && tn == old(target).len() && sn == src.len(),
                tn == sn || tn + 1 == sn,
                !target_first,
                forall|k: int| 0 <= k < sn ==> -134_217_728i32 <= #[trigger] src[k] <= 134_217_728i32,
                forall|k: int| i <= k < tn ==> #[trigger] target@[k] == old(target)@[k] && -134_217_728i32 <= old(target)@[k] <= 134_217_728i32,
                forall|k: int| 0 <= k < i ==> {
                    let left = src[k];
                    let right = if k + 1 < sn { src[k + 1] } else { src[sn - 1] };
                    #[trigger] target@[k] == (old(target)@[k] as int - ((((left as int) + (right as int) + 2) as i32) >> 2i32) as int) as i32
                        && -210_000_000i32 <= target@[k] <= 210_000_000i32
                },
            decreases mid_end - i,
        ))]
        while i < mid_end {
            let a = src[i];
            let b = src[i + 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[i as int] == old(target)@[i as int]);
                let sum = (a as int + b as int + 2) as i32;
                assert(-75_000_000i32 <= (sum >> 2i32) <= 75_000_000i32) by(bit_vector)
                    requires -300_000_000i32 <= sum <= 300_000_000i32;
            }
            target[i] -= (a + b + 2) >> 2;
            i += 1;
        }
        if tn == sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[(tn - 1) as int] == old(target)@[(tn - 1) as int]);
                let sum = (sl as int + sl as int + 2) as i32;
                assert(-75_000_000i32 <= (sum >> 2i32) <= 75_000_000i32) by(bit_vector)
                    requires -300_000_000i32 <= sum <= 300_000_000i32;
            }
            target[tn - 1] -= (sl + sl + 2) >> 2;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        target.len() + src.len() >= 2,
        target.len() + src.len() <= usize::MAX,
        src.len() == if low_first {
            (target.len() + src.len()) / 2 + (target.len() + src.len()) % 2
        } else {
            (target.len() + src.len()) / 2
        },
        forall|i: int| 0 <= i < old(target).len() ==> -134_217_728i32 <= #[trigger] old(target)[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < src.len() ==> -210_000_000i32 <= #[trigger] src[i] <= 210_000_000i32,
    ensures
        final(target).len() == old(target).len(),
        forall|i: int| 0 <= i < final(target).len() ==> {
            let left = if low_first {
                src[i]
            } else {
                if i == 0 { src[0] } else { src[i - 1] }
            };
            let right = if low_first {
                if i + 1 < src.len() { src[i + 1] } else { src[src.len() - 1] }
            } else {
                if i < src.len() { src[i] } else { src[src.len() - 1] }
            };
            #[trigger] final(target)[i] == (old(target)[i] as int + ((((left as int) + (right as int)) as i32) >> 1i32) as int) as i32
                && -350_000_000i32 <= final(target)[i] <= 350_000_000i32
        },
))]
#[inline]
fn lift_5_3_predict_1d(target: &mut [i32], src: &[i32], low_first: bool) {
    let tn = target.len();
    let sn = src.len();
    if low_first {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        let mut i = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= mid_end,
                mid_end == if tn < sn - 1 { tn as int } else { sn - 1 },
                tn == target.len() && tn == old(target).len() && sn == src.len(),
                tn == sn || tn + 1 == sn,
                low_first,
                forall|k: int| 0 <= k < sn ==> -210_000_000i32 <= #[trigger] src[k] <= 210_000_000i32,
                forall|k: int| i <= k < tn ==> #[trigger] target@[k] == old(target)@[k] && -134_217_728i32 <= old(target)@[k] <= 134_217_728i32,
                forall|k: int| 0 <= k < i ==> {
                    let left = src[k];
                    let right = if k + 1 < sn { src[k + 1] } else { src[sn - 1] };
                    #[trigger] target@[k] == (old(target)@[k] as int + ((((left as int) + (right as int)) as i32) >> 1i32) as int) as i32
                        && -350_000_000i32 <= target@[k] <= 350_000_000i32
                },
            decreases mid_end - i,
        ))]
        while i < mid_end {
            let a = src[i];
            let b = src[i + 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[i as int] == old(target)@[i as int]);
                let sum = (a as int + b as int) as i32;
                assert(-210_000_000i32 <= (sum >> 1i32) <= 210_000_000i32) by(bit_vector)
                    requires -420_000_000i32 <= sum <= 420_000_000i32;
            }
            target[i] += (a + b) >> 1;
            i += 1;
        }
        if tn == sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[(tn - 1) as int] == old(target)@[(tn - 1) as int]);
                let sum = (sl as int + sl as int) as i32;
                assert(-210_000_000i32 <= (sum >> 1i32) <= 210_000_000i32) by(bit_vector)
                    requires -420_000_000i32 <= sum <= 420_000_000i32;
            }
            target[tn - 1] += (sl + sl) >> 1;
        }
    } else {
        let s0 = src[0];
        #[cfg(verus_keep_ghost)]
        proof! {
            let sum = (s0 as int + s0 as int) as i32;
            assert(-210_000_000i32 <= (sum >> 1i32) <= 210_000_000i32) by(bit_vector)
                requires -420_000_000i32 <= sum <= 420_000_000i32;
        }
        target[0] += (s0 + s0) >> 1;
        let mid_end = if tn < sn { tn } else { sn };
        let mut i = 1_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i && i <= mid_end,
                mid_end == if tn < sn { tn } else { sn },
                tn == target.len() && tn == old(target).len() && sn == src.len(),
                tn == sn || tn == sn + 1,
                !low_first,
                forall|k: int| 0 <= k < sn ==> -210_000_000i32 <= #[trigger] src[k] <= 210_000_000i32,
                forall|k: int| i <= k < tn ==> #[trigger] target@[k] == old(target)@[k] && -134_217_728i32 <= old(target)@[k] <= 134_217_728i32,
                forall|k: int| 0 <= k < i ==> {
                    let left = if k == 0 { src[0] } else { src[k - 1] };
                    let right = if k < sn { src[k] } else { src[sn - 1] };
                    #[trigger] target@[k] == (old(target)@[k] as int + ((((left as int) + (right as int)) as i32) >> 1i32) as int) as i32
                        && -350_000_000i32 <= target@[k] <= 350_000_000i32
                },
            decreases mid_end - i,
        ))]
        while i < mid_end {
            let a = src[i - 1];
            let b = src[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[i as int] == old(target)@[i as int]);
                let sum = (a as int + b as int) as i32;
                assert(-210_000_000i32 <= (sum >> 1i32) <= 210_000_000i32) by(bit_vector)
                    requires -420_000_000i32 <= sum <= 420_000_000i32;
            }
            target[i] += (a + b) >> 1;
            i += 1;
        }
        if tn > sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[(tn - 1) as int] == old(target)@[(tn - 1) as int]);
                let sum = (sl as int + sl as int) as i32;
                assert(-210_000_000i32 <= (sum >> 1i32) <= 210_000_000i32) by(bit_vector)
                    requires -420_000_000i32 <= sum <= 420_000_000i32;
            }
            target[tn - 1] += (sl + sl) >> 1;
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        target.len() + src.len() >= 2,
        target.len() + src.len() <= usize::MAX,
        target.len() == if target_first {
            (target.len() + src.len()) / 2 + (target.len() + src.len()) % 2
        } else {
            (target.len() + src.len()) / 2
        },
        0 <= target_bound <= 300_000_000i64,
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        target_bound + delta_bound <= 1_000_000_000i64,
        -110_000i64 <= factor <= 110_000i64,
        (2 * src_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|i: int| 0 <= i < old(target).len() ==> -target_bound <= #[trigger] old(target)[i] <= target_bound,
        forall|i: int| 0 <= i < src.len() ==> -src_bound <= #[trigger] src[i] <= src_bound,
    ensures
        final(target).len() == old(target).len(),
        forall|i: int| 0 <= i < final(target).len() ==>
            -(target_bound + delta_bound) <= #[trigger] final(target)[i] <= target_bound + delta_bound,
        forall|i: int| 0 <= i < final(target).len() ==> {
            let left = if target_first {
                if i == 0 { src[0] } else { src[i - 1] }
            } else {
                src[i]
            };
            let right = if target_first {
                if i < src.len() { src[i] } else { src[src.len() - 1] }
            } else {
                if i + 1 < src.len() { src[i + 1] } else { src[src.len() - 1] }
            };
            #[trigger] final(target)[i] == (old(target)[i] as int
                - (((((left as int + right as int) as i64 * factor + 32768i64) as i64) >> 16i64) as int)) as i32
        },
))]
#[inline]
fn lift_9_7_1d(
    target: &mut [i32],
    src: &[i32],
    target_first: bool,
    factor: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] target_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
) {
    let tn = target.len();
    let sn = src.len();
    if target_first {
        let s0 = src[0];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_q16_mul_bound((s0 as int + s0 as int) as i64, factor, (2 * src_bound) as i64, delta_bound);
        }
        target[0] -= ((i64::from(s0 + s0) * factor + 32_768) >> 16) as i32;
        let mid_end = if tn < sn { tn } else { sn };
        let mut i = 1_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i && i <= mid_end,
                mid_end == if tn < sn { tn } else { sn },
                tn == target.len() && tn == old(target).len() && sn == src.len(),
                tn == sn || tn == sn + 1,
                target_first,
                0 <= target_bound <= 300_000_000i64,
                0 <= src_bound <= 300_000_000i64,
                0 <= delta_bound <= 600_000_000i64,
                target_bound + delta_bound <= 1_000_000_000i64,
                -110_000i64 <= factor <= 110_000i64,
                (2 * src_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
                    <= (delta_bound as int) * 65536 + 65535,
                forall|k: int| 0 <= k < sn ==> -src_bound <= #[trigger] src[k] <= src_bound,
                forall|k: int| i <= k < tn ==> target@[k] == #[trigger] old(target)@[k] && -target_bound <= old(target)@[k] <= target_bound,
                forall|k: int| 0 <= k < i ==> {
                    let left = if k == 0 { src[0] } else { src[k - 1] };
                    let right = if k < sn { src[k] } else { src[sn - 1] };
                    #[trigger] target@[k] == (old(target)@[k] as int
                        - (((((left as int + right as int) as i64 * factor + 32768i64) as i64) >> 16i64) as int)) as i32
                        && -(target_bound + delta_bound) <= target@[k] <= target_bound + delta_bound
                },
            decreases mid_end - i,
        ))]
        while i < mid_end {
            let a = src[i - 1];
            let b = src[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[i as int] == old(target)@[i as int]);
                crate::specs::fast_dwt_q16_mul_bound((a as int + b as int) as i64, factor, (2 * src_bound) as i64, delta_bound);
            }
            target[i] -= ((i64::from(a + b) * factor + 32_768) >> 16) as i32;
            i += 1;
        }
        if tn > sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[(tn - 1) as int] == old(target)@[(tn - 1) as int]);
                crate::specs::fast_dwt_q16_mul_bound((sl as int + sl as int) as i64, factor, (2 * src_bound) as i64, delta_bound);
            }
            target[tn - 1] -= ((i64::from(sl + sl) * factor + 32_768) >> 16) as i32;
        }
    } else {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        let mut i = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= mid_end,
                mid_end == if tn < sn - 1 { tn as int } else { sn - 1 },
                tn == target.len() && tn == old(target).len() && sn == src.len(),
                tn == sn || tn + 1 == sn,
                !target_first,
                0 <= target_bound <= 300_000_000i64,
                0 <= src_bound <= 300_000_000i64,
                0 <= delta_bound <= 600_000_000i64,
                target_bound + delta_bound <= 1_000_000_000i64,
                -110_000i64 <= factor <= 110_000i64,
                (2 * src_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
                    <= (delta_bound as int) * 65536 + 65535,
                forall|k: int| 0 <= k < sn ==> -src_bound <= #[trigger] src[k] <= src_bound,
                forall|k: int| i <= k < tn ==> target@[k] == #[trigger] old(target)@[k] && -target_bound <= old(target)@[k] <= target_bound,
                forall|k: int| 0 <= k < i ==> {
                    let left = src[k];
                    let right = if k + 1 < sn { src[k + 1] } else { src[sn - 1] };
                    #[trigger] target@[k] == (old(target)@[k] as int
                        - (((((left as int + right as int) as i64 * factor + 32768i64) as i64) >> 16i64) as int)) as i32
                        && -(target_bound + delta_bound) <= target@[k] <= target_bound + delta_bound
                },
            decreases mid_end - i,
        ))]
        while i < mid_end {
            let a = src[i];
            let b = src[i + 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[i as int] == old(target)@[i as int]);
                crate::specs::fast_dwt_q16_mul_bound((a as int + b as int) as i64, factor, (2 * src_bound) as i64, delta_bound);
            }
            target[i] -= ((i64::from(a + b) * factor + 32_768) >> 16) as i32;
            i += 1;
        }
        if tn == sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[(tn - 1) as int] == old(target)@[(tn - 1) as int]);
                crate::specs::fast_dwt_q16_mul_bound((sl as int + sl as int) as i64, factor, (2 * src_bound) as i64, delta_bound);
            }
            target[tn - 1] -= ((i64::from(sl + sl) * factor + 32_768) >> 16) as i32;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        row_off + low.len() + high.len() <= old(plane).len(),
        low.len() == if low_first {
            ((low.len() + high.len()) / 2 + (low.len() + high.len()) % 2) as int
        } else {
            ((low.len() + high.len()) / 2) as int
        },
    ensures
        final(plane).len() == old(plane).len(),
        forall|k: int| 0 <= k < old(plane).len() && (k < row_off || k >= row_off + low.len() + high.len()) ==>
            #[trigger] final(plane)[k] == old(plane)[k],
        final(plane)@.subrange(row_off as int, (row_off + low.len() + high.len()) as int).map_values(|v: i32| v as i64)
            == crate::specs::fast_dwt_interleave_i32(low@, high@, low_first),
))]
#[inline]
fn interleave_at_i32(
    low: &[i32],
    high: &[i32],
    plane: &mut [i32],
    row_off: usize,
    low_first: bool,
) {
    let lw = low.len();
    let hw = high.len();
    let w = lw + hw;
    let pairs = if lw < hw { lw } else { hw };
    let mut i = 0_usize;
    if low_first {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= pairs,
                pairs == if lw < hw { lw } else { hw },
                lw == low.len() && hw == high.len() && w == lw + hw,
                row_off + w <= plane.len() && plane.len() == old(plane).len(),
                lw == w / 2 + w % 2,
                low_first,
                forall|k: int| 0 <= k < plane.len() && (k < row_off || k >= row_off + w) ==>
                    plane@[k] == #[trigger] old(plane)[k],
                forall|k: int| 0 <= k < 2 * i ==>
                    #[trigger] plane@[row_off as int + k] == if k % 2 == 0 { low@[k / 2] } else { high@[k / 2] },
            decreases pairs - i,
        ))]
        while i < pairs {
            plane[row_off + 2 * i] = low[i];
            plane[row_off + 2 * i + 1] = high[i];
            i += 1;
        }
        if lw > hw {
            plane[row_off + w - 1] = low[lw - 1];
        }
    } else {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= pairs,
                pairs == if lw < hw { lw } else { hw },
                lw == low.len() && hw == high.len() && w == lw + hw,
                row_off + w <= plane.len() && plane.len() == old(plane).len(),
                lw == w / 2,
                !low_first,
                forall|k: int| 0 <= k < plane.len() && (k < row_off || k >= row_off + w) ==>
                    plane@[k] == #[trigger] old(plane)[k],
                forall|k: int| 0 <= k < 2 * i ==>
                    #[trigger] plane@[row_off as int + k] == if k % 2 == 0 { high@[k / 2] } else { low@[k / 2] },
            decreases pairs - i,
        ))]
        while i < pairs {
            plane[row_off + 2 * i] = high[i];
            plane[row_off + 2 * i + 1] = low[i];
            i += 1;
        }
        if hw > lw {
            plane[row_off + w - 1] = high[hw - 1];
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let sub = plane@.subrange(row_off as int, (row_off + w) as int).map_values(|v: i32| v as i64);
        let exp = crate::specs::fast_dwt_interleave_i32(low@, high@, low_first);
        assert(sub =~= exp) by {
            assert forall|k: int| 0 <= k < w implies sub[k] == exp[k] by {
                let _ = plane@[row_off as int + k];
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn dwt_row_9_7_proof(
    l_orig: Seq<i32>,
    h_orig: Seq<i32>,
    l_sc: Seq<i32>,
    h_sc: Seq<i32>,
    l1: Seq<i32>,
    h1: Seq<i32>,
    l2: Seq<i32>,
    h2: Seq<i32>,
    low_first: bool,
)
    requires
        l_orig.len() + h_orig.len() >= 2 && l_orig.len() + h_orig.len() <= usize::MAX,
        l_orig.len() == if low_first { ((l_orig.len() + h_orig.len()) / 2 + (l_orig.len() + h_orig.len()) % 2) as int } else { ((l_orig.len() + h_orig.len()) / 2) as int },
        l_sc.len() == l_orig.len() && h_sc.len() == h_orig.len(),
        l1.len() == l_orig.len() && h1.len() == h_orig.len(),
        l2.len() == l_orig.len() && h2.len() == h_orig.len(),
        forall|i: int| 0 <= i < l_orig.len() ==> -MAX_9_7_1D_INPUT <= #[trigger] l_orig[i] <= MAX_9_7_1D_INPUT
            && l_sc[i] == (((((l_orig[i] as i64) * K_LOW + 32768i64) as i64) >> 16i64) as i32),
        forall|i: int| 0 <= i < h_orig.len() ==> -MAX_9_7_1D_INPUT <= #[trigger] h_orig[i] <= MAX_9_7_1D_INPUT
            && h_sc[i] == (((((h_orig[i] as i64) * K_HIGH + 32768i64) as i64) >> 16i64) as i32),
        forall|i: int| 0 <= i < l_sc.len() ==> -83_000_000i32 <= #[trigger] l_sc[i] <= 83_000_000i32,
        forall|i: int| 0 <= i < h_sc.len() ==> -55_000_000i32 <= #[trigger] h_sc[i] <= 55_000_000i32,
        forall|i: int| 0 <= i < l1.len() ==> -132_000_000i32 <= #[trigger] l1[i] <= 132_000_000i32,
        forall|i: int| 0 <= i < h1.len() ==> -289_000_000i32 <= #[trigger] h1[i] <= 289_000_000i32,
        forall|i: int| 0 <= i < l2.len() ==> -163_000_000i32 <= #[trigger] l2[i] <= 163_000_000i32,
        forall|i: int| 0 <= i < h2.len() ==> -807_000_000i32 <= #[trigger] h2[i] <= 807_000_000i32,
        forall|i: int| 0 <= i < l1.len() ==> {
            let nl = if low_first { if i == 0 { 0int } else { i - 1 } } else { i };
            let nr = if low_first { if i < h_sc.len() { i } else { h_sc.len() as int - 1 } } else { if i + 1 < h_sc.len() { i + 1 } else { h_sc.len() as int - 1 } };
            #[trigger] l1[i] == (l_sc[i] as int - (((((h_sc[nl] as int + h_sc[nr] as int) as i64 * LIFT_0 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|i: int| 0 <= i < h1.len() ==> {
            let nl = if !low_first { if i == 0 { 0int } else { i - 1 } } else { i };
            let nr = if !low_first { if i < l1.len() { i } else { l1.len() as int - 1 } } else { if i + 1 < l1.len() { i + 1 } else { l1.len() as int - 1 } };
            #[trigger] h1[i] == (h_sc[i] as int - (((((l1[nl] as int + l1[nr] as int) as i64 * LIFT_1 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|i: int| 0 <= i < l2.len() ==> {
            let nl = if low_first { if i == 0 { 0int } else { i - 1 } } else { i };
            let nr = if low_first { if i < h1.len() { i } else { h1.len() as int - 1 } } else { if i + 1 < h1.len() { i + 1 } else { h1.len() as int - 1 } };
            #[trigger] l2[i] == (l1[i] as int - (((((h1[nl] as int + h1[nr] as int) as i64 * LIFT_2 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|i: int| 0 <= i < h2.len() ==> {
            let nl = if !low_first { if i == 0 { 0int } else { i - 1 } } else { i };
            let nr = if !low_first { if i < l2.len() { i } else { l2.len() as int - 1 } } else { if i + 1 < l2.len() { i + 1 } else { l2.len() as int - 1 } };
            #[trigger] h2[i] == (h1[i] as int - (((((l2[nl] as int + l2[nr] as int) as i64 * LIFT_3 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
    ensures
        crate::specs::part1_inverse_nine_seven(
            l_orig.map_values(|v: i32| v as i64),
            h_orig.map_values(|v: i32| v as i64),
            low_first,
        ) == Ok::<Seq<i64>, crate::DecodeError>(crate::specs::fast_dwt_interleave_i32(l2, h2, low_first)),
{
    crate::specs::fast_dwt_interleave_matches(l_orig, h_orig, low_first);
    crate::specs::fast_dwt_9_7_scale_steps(l_orig, h_orig, l_sc, h_sc, low_first);
    reveal_with_fuel(crate::specs::part1_nine_seven_lifting_prefix, 5);
    crate::specs::fast_dwt_9_7_lift_step(l_sc, h_sc, l1, h_sc, low_first, true, LIFT_0, 83_000_000, 55_000_000, 49_000_000, 132_000_000);
    crate::specs::fast_dwt_9_7_lift_step(l1, h_sc, l1, h1, low_first, false, LIFT_1, 55_000_000, 132_000_000, 234_000_000, 289_000_000);
    crate::specs::fast_dwt_9_7_lift_step(l1, h1, l2, h1, low_first, true, LIFT_2, 132_000_000, 289_000_000, 31_000_000, 163_000_000);
    crate::specs::fast_dwt_9_7_lift_step(l2, h1, l2, h2, low_first, false, LIFT_3, 289_000_000, 163_000_000, 518_000_000, 807_000_000);
}
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(30), verus_spec(result =>
    requires
        row_off + lw + hw <= old(plane).len(),
        lw + hw >= 2,
        lw == if low_first { ((lw + hw) / 2 + (lw + hw) % 2) as int } else { ((lw + hw) / 2) as int },
        l_buf.len() == lw,
        h_buf.len() == hw,
    ensures
        final(plane).len() == old(plane).len(),
        final(l_buf).len() == old(l_buf).len(),
        final(h_buf).len() == old(h_buf).len(),
        forall|k: int| 0 <= k < old(plane).len() && (k < row_off || k >= row_off + lw + hw) ==>
            #[trigger] final(plane)[k] == old(plane)[k],
        result ==> crate::specs::part1_inverse_nine_seven(
            old(plane)@.subrange(row_off as int, (row_off + lw) as int).map_values(|v: i32| v as i64),
            old(plane)@.subrange((row_off + lw) as int, (row_off + lw + hw) as int).map_values(|v: i32| v as i64),
            low_first,
        ) == Ok::<Seq<i64>, crate::DecodeError>(
            final(plane)@.subrange(row_off as int, (row_off + lw + hw) as int).map_values(|v: i32| v as i64)
        ),
))]
#[inline]
fn dwt_row_9_7_i32(
    plane: &mut [i32],
    row_off: usize,
    lw: usize,
    hw: usize,
    low_first: bool,
    l_buf: &mut [i32],
    h_buf: &mut [i32],
) -> bool {
    let w = lw + hw;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost l_orig = plane@.subrange(row_off as int, (row_off + lw) as int);
        let ghost h_orig = plane@.subrange((row_off + lw) as int, (row_off + w) as int);
    }
    if !copy_scale_checked_9_7(&plane[row_off..row_off + lw], l_buf, K_LOW) {
        return false;
    }
    if !copy_scale_checked_9_7(&plane[row_off + lw..row_off + w], h_buf, K_HIGH) {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost l_sc = l_buf@;
        let ghost h_sc = h_buf@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < l_buf.len() implies -83_000_000i32 <= #[trigger] l_buf@[i] <= 83_000_000i32 by {
            let v = l_orig[i];
            crate::specs::fast_dwt_q16_mul_bound(v as i64, K_LOW, MAX_9_7_1D_INPUT as i64, 83_000_000i64);
        }
        assert forall|i: int| 0 <= i < h_buf.len() implies -55_000_000i32 <= #[trigger] h_buf@[i] <= 55_000_000i32 by {
            let v = h_orig[i];
            crate::specs::fast_dwt_q16_mul_bound(v as i64, K_HIGH, MAX_9_7_1D_INPUT as i64, 55_000_000i64);
        }
    }
    lift_9_7_1d(
        l_buf, h_buf, low_first, LIFT_0, 83_000_000, 55_000_000, 49_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost l1 = l_buf@; }
    lift_9_7_1d(
        h_buf,
        l_buf,
        !low_first,
        LIFT_1,
        55_000_000,
        132_000_000,
        234_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost h1 = h_buf@; }
    lift_9_7_1d(
        l_buf,
        h_buf,
        low_first,
        LIFT_2,
        132_000_000,
        289_000_000,
        31_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost l2 = l_buf@; }
    lift_9_7_1d(
        h_buf,
        l_buf,
        !low_first,
        LIFT_3,
        289_000_000,
        163_000_000,
        518_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost h2 = h_buf@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        dwt_row_9_7_proof(l_orig, h_orig, l_sc, h_sc, l1, h1, l2, h2, low_first);
    }
    interleave_at_i32(l_buf, h_buf, plane, row_off, low_first);
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        row_off + lw + hw <= old(plane).len(),
        lw + hw >= 2,
        lw == if low_first { ((lw + hw) / 2 + (lw + hw) % 2) as int } else { ((lw + hw) / 2) as int },
        l_buf.len() == lw,
        h_buf.len() == hw,
    ensures
        final(plane).len() == old(plane).len(),
        final(l_buf).len() == old(l_buf).len(),
        final(h_buf).len() == old(h_buf).len(),
        forall|k: int| 0 <= k < old(plane).len() && (k < row_off || k >= row_off + lw + hw) ==>
            #[trigger] final(plane)[k] == old(plane)[k],
        result ==> crate::specs::part1_inverse_five_three(
            old(plane)@.subrange(row_off as int, (row_off + lw) as int).map_values(|v: i32| v as i64),
            old(plane)@.subrange((row_off + lw) as int, (row_off + lw + hw) as int).map_values(|v: i32| v as i64),
            low_first,
        ) == Ok::<Seq<i64>, crate::DecodeError>(
            final(plane)@.subrange(row_off as int, (row_off + lw + hw) as int).map_values(|v: i32| v as i64)
        ),
))]
#[inline]
fn dwt_row_5_3_i32(
    plane: &mut [i32],
    row_off: usize,
    lw: usize,
    hw: usize,
    low_first: bool,
    l_buf: &mut [i32],
    h_buf: &mut [i32],
) -> bool {
    let w = lw + hw;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost l_orig = plane@.subrange(row_off as int, (row_off + lw) as int);
        let ghost h_orig = plane@.subrange((row_off + lw) as int, (row_off + w) as int);
    }
    if !copy_checked_i32(&plane[row_off..row_off + lw], l_buf, MAX_5_3_1D_INPUT) {
        return false;
    }
    if !copy_checked_i32(&plane[row_off + lw..row_off + w], h_buf, MAX_5_3_1D_INPUT) {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_dwt_interleave_matches(l_orig, h_orig, low_first);
    }
    lift_5_3_update_1d(l_buf, h_buf, low_first);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost l1 = l_buf@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_dwt_5_3_update_step(l_orig, h_orig, l1, low_first);
    }
    lift_5_3_predict_1d(h_buf, l_buf, low_first);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost h1 = h_buf@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_dwt_5_3_predict_step(l1, h_orig, h1, low_first);
    }
    interleave_at_i32(l_buf, h_buf, plane, row_off, low_first);
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        row_off + lw + hw <= old(plane).len(),
        lw + hw <= u32::MAX,
        lw == crate::specs::part1_low_count((lw + hw) as u32, low_first) as nat,
        l_buf.len() == lw,
        h_buf.len() == hw,
    ensures
        final(plane).len() == old(plane).len(),
        final(l_buf).len() == old(l_buf).len(),
        final(h_buf).len() == old(h_buf).len(),
        forall|k: int| 0 <= k < old(plane).len() && (k < row_off || k >= row_off + lw + hw) ==>
            #[trigger] final(plane)[k] == old(plane)[k],
        result ==> crate::specs::part1_inverse_sequence(
            old(plane)@.subrange(row_off as int, (row_off + lw) as int).map_values(|v: i32| v as i64),
            old(plane)@.subrange((row_off + lw) as int, (row_off + lw + hw) as int).map_values(|v: i32| v as i64),
            low_first,
            irreversible,
        ) == Ok::<Seq<i64>, crate::DecodeError>(
            final(plane)@.subrange(row_off as int, (row_off + lw + hw) as int).map_values(|v: i32| v as i64)
        ),
))]
fn dwt_row_i32(
    plane: &mut [i32],
    row_off: usize,
    lw: usize,
    hw: usize,
    low_first: bool,
    irreversible: bool,
    l_buf: &mut [i32],
    h_buf: &mut [i32],
) -> bool {
    let w = lw + hw;
    if w == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            let l0 = plane@.subrange(row_off as int, row_off as int).map_values(|v: i32| v as i64);
            let h0 = plane@.subrange(row_off as int, row_off as int).map_values(|v: i32| v as i64);
            assert(crate::specs::part1_interleaved(l0, h0, low_first).get_Ok_0() =~= Seq::<i64>::empty());
            assert(plane@.subrange(row_off as int, row_off as int).map_values(|v: i32| v as i64) =~= Seq::<i64>::empty());
        }
        return true;
    }
    if w == 1 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost orig = plane@;
        }
        if !low_first {
            let v = plane[row_off];
            plane[row_off] = v >> 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(((v >> 1i32) as i64) == ((v as i64) >> 1i64)) by(bit_vector);
                let l0 = orig.subrange(row_off as int, row_off as int).map_values(|x: i32| x as i64);
                let h0 = orig.subrange(row_off as int, (row_off + 1) as int).map_values(|x: i32| x as i64);
                let s0 = seq![v as i64];
                assert(crate::specs::part1_interleaved(l0, h0, false) == Ok::<Seq<i64>, crate::DecodeError>(s0)) by {
                    assert(crate::specs::part1_interleaved(l0, h0, false).get_Ok_0() =~= s0);
                }
                assert(s0.update(0, s0[0] >> 1i64) =~= seq![(v as i64) >> 1i64]);
                assert(plane@.subrange(row_off as int, (row_off + 1) as int).map_values(|x: i32| x as i64) =~= seq![(v as i64) >> 1i64]);
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let l0 = orig.subrange(row_off as int, (row_off + 1) as int).map_values(|x: i32| x as i64);
                let h0 = orig.subrange((row_off + 1) as int, (row_off + 1) as int).map_values(|x: i32| x as i64);
                let s0 = seq![orig[row_off as int] as i64];
                assert(crate::specs::part1_interleaved(l0, h0, true) == Ok::<Seq<i64>, crate::DecodeError>(s0)) by {
                    assert(crate::specs::part1_interleaved(l0, h0, true).get_Ok_0() =~= s0);
                }
                if !irreversible {
                    reveal_with_fuel(crate::specs::part1_lifting_prefix, 2);
                    assert(s0.update(0, s0[0]) =~= s0);
                    assert(crate::specs::part1_lifting_prefix(s0, true, 0, 0, 1)
                        == (Ok::<(), crate::DecodeError>(()), s0));
                    assert(crate::specs::part1_lifting_prefix(s0, false, 1, 0, 1)
                        == (Ok::<(), crate::DecodeError>(()), s0));
                }
                assert(plane@.subrange(row_off as int, (row_off + 1) as int).map_values(|x: i32| x as i64) =~= s0);
            }
        }
        return true;
    }
    if irreversible {
        dwt_row_9_7_i32(plane, row_off, lw, hw, low_first, l_buf, h_buf)
    } else {
        dwt_row_5_3_i32(plane, row_off, lw, hw, low_first, l_buf, h_buf)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn strip_col(strip: Seq<i32>, rows: nat, sw: nat, c: int) -> Seq<i32> {
        Seq::new(rows, |r: int| strip[r * (sw as int) + c])
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        sw > 0,
        target.len() == tn * sw,
        src.len() == sn * sw,
        tn + sn >= 2 && tn + sn <= usize::MAX,
        tn == if target_first { (tn + sn) / 2 + (tn + sn) % 2 } else { (tn + sn) / 2 },
        forall|i: int| 0 <= i < old(target).len() ==> -134_217_728i32 <= #[trigger] old(target)[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < src.len() ==> -134_217_728i32 <= #[trigger] src[i] <= 134_217_728i32,
    ensures
        final(target).len() == old(target).len(),
        forall|i: int| 0 <= i < final(target).len() ==> -210_000_000i32 <= #[trigger] final(target)[i] <= 210_000_000i32,
        forall|r: int, c: int| 0 <= r < tn && 0 <= c < sw ==> {
            let rl = if target_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if target_first { if r < sn { r } else { sn as int - 1 } } else { if r + 1 < sn { r + 1 } else { sn as int - 1 } };
            #[trigger] final(target)[r * (sw as int) + c]
                == (old(target)[r * (sw as int) + c] as int
                    - ((((src[rl * (sw as int) + c] as int) + (src[rr * (sw as int) + c] as int) + 2) as i32) >> 2i32) as int) as i32
        },
))]
fn strip_lift_5_3_update(
    target: &mut [i32],
    src: &[i32],
    tn: usize,
    sn: usize,
    sw: usize,
    target_first: bool,
) {
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= tn,
            sw > 0,
            target.len() == tn * sw && old(target).len() == tn * sw,
            src.len() == sn * sw,
            tn + sn >= 2,
            tn == if target_first { (tn + sn) / 2 + (tn + sn) % 2 } else { (tn + sn) / 2 },
            forall|i: int| 0 <= i < src.len() ==> -134_217_728i32 <= #[trigger] src[i] <= 134_217_728i32,
            forall|i: int| 0 <= i < old(target).len() ==> -134_217_728i32 <= #[trigger] old(target)[i] <= 134_217_728i32,
            forall|row: int, c: int| r <= row < tn && 0 <= c < sw ==>
                target@[row * (sw as int) + c] == #[trigger] old(target)@[row * (sw as int) + c],
            forall|row: int, c: int| 0 <= row < r && 0 <= c < sw ==> {
                let rl = if target_first { if row == 0 { 0int } else { row - 1 } } else { row };
                let rr = if target_first { if row < sn { row } else { sn as int - 1 } } else { if row + 1 < sn { row + 1 } else { sn as int - 1 } };
                target@[row * (sw as int) + c]
                    == (#[trigger] old(target)@[row * (sw as int) + c] as int
                        - ((((src@[rl * (sw as int) + c] as int) + (src@[rr * (sw as int) + c] as int) + 2) as i32) >> 2i32) as int) as i32
            },
        decreases tn - r,
    ))]
    while r < tn {
        let rl = if target_first {
            if r == 0 { 0 } else { r - 1 }
        } else {
            r
        };
        let rr = if target_first {
            if r < sn { r } else { sn - 1 }
        } else if r + 1 < sn {
            r + 1
        } else {
            sn - 1
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((r + 1) * sw == r * sw + sw && (r + 1) * sw <= tn * sw
                && (rl + 1) * sw == rl * sw + sw && (rl + 1) * sw <= sn * sw
                && (rr + 1) * sw == rr * sw + sw && (rr + 1) * sw <= sn * sw) by(nonlinear_arith)
                requires r < tn, rl < sn, rr < sn;
        }
        let dst_off = r * sw;
        let left_row = &src[rl * sw..(rl + 1) * sw];
        let right_row = &src[rr * sw..(rr + 1) * sw];
        let mut c = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= sw,
                r < tn && sw > 0,
                dst_off == r * sw && dst_off + sw <= target.len(),
                target.len() == tn * sw && old(target).len() == tn * sw,
                left_row.len() == sw && right_row.len() == sw,
                (rl + 1) * sw == rl * sw + sw && (rl + 1) * sw <= src.len(),
                (rr + 1) * sw == rr * sw + sw && (rr + 1) * sw <= src.len(),
                left_row@ == src@.subrange((rl * sw) as int, ((rl + 1) * sw) as int),
                right_row@ == src@.subrange((rr * sw) as int, ((rr + 1) * sw) as int),
                forall|k: int| 0 <= k < src.len() ==> -134_217_728i32 <= #[trigger] src@[k] <= 134_217_728i32,
                forall|k: int| 0 <= k < old(target).len() ==> -134_217_728i32 <= #[trigger] old(target)@[k] <= 134_217_728i32,
                forall|row: int, col: int| (r + 1) as int <= row < tn && 0 <= col < sw ==>
                    target@[row * (sw as int) + col] == #[trigger] old(target)@[row * (sw as int) + col],
                forall|col: int| c <= col < sw ==>
                    target@[dst_off as int + col] == #[trigger] old(target)@[dst_off as int + col],
                forall|row: int, col: int| 0 <= row < r && 0 <= col < sw ==> {
                    let rl2 = if target_first { if row == 0 { 0int } else { row - 1 } } else { row };
                    let rr2 = if target_first { if row < sn { row } else { sn as int - 1 } } else { if row + 1 < sn { row + 1 } else { sn as int - 1 } };
                    target@[row * (sw as int) + col]
                        == (#[trigger] old(target)@[row * (sw as int) + col] as int
                            - ((((src@[rl2 * (sw as int) + col] as int) + (src@[rr2 * (sw as int) + col] as int) + 2) as i32) >> 2i32) as int) as i32
                },
                forall|col: int| 0 <= col < c ==> {
                    target@[dst_off as int + col]
                        == (#[trigger] old(target)@[dst_off as int + col] as int
                            - ((((left_row@[col] as int) + (right_row@[col] as int) + 2) as i32) >> 2i32) as int) as i32
                },
            decreases sw - c,
        ))]
        while c < sw {
            let a = left_row[c];
            let b = right_row[c];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[dst_off as int + c as int] == old(target)@[dst_off as int + c as int]);
                let sum = (a as int + b as int + 2) as i32;
                assert(-75_000_000i32 <= (sum >> 2i32) <= 75_000_000i32) by(bit_vector)
                    requires -300_000_000i32 <= sum <= 300_000_000i32;
                assert forall|row: int, col: int| #![trigger old(target)@[row * (sw as int) + col]]
                    0 <= row < tn && 0 <= col < sw && row != r as int implies
                    row * (sw as int) + col != dst_off as int + c as int by {
                    crate::specs::rowwise_index(row, col, sw as int);
                    crate::specs::rowwise_index(r as int, c as int, sw as int);
                }
            }
            target[dst_off + c] -= (a + b + 2) >> 2;
            c += 1;
        }
        r += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < target.len() implies -210_000_000i32 <= #[trigger] target@[i] <= 210_000_000i32 by {
            crate::specs::rowwise_coordinates(i, sw as int, tn as int);
            let row = i / (sw as int);
            let c = i % (sw as int);
            assert(row * (sw as int) + c == i);
            assert(old(target)@[row * (sw as int) + c] == old(target)@[i]);
            let rl = if target_first { if row == 0 { 0int } else { row - 1 } } else { row };
            let rr = if target_first { if row < sn { row } else { sn as int - 1 } } else { if row + 1 < sn { row + 1 } else { sn as int - 1 } };
            assert(0 <= rl * (sw as int) + c < src.len() && 0 <= rr * (sw as int) + c < src.len()) by(nonlinear_arith)
                requires 0 <= rl < sn, 0 <= rr < sn, 0 <= c < sw, src.len() == sn * sw;
            let a = src@[rl * (sw as int) + c];
            let b = src@[rr * (sw as int) + c];
            crate::specs::fast_dwt_5_3_update_bound(a, b);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        sw > 0,
        target.len() == tn * sw,
        src.len() == sn * sw,
        tn + sn >= 2 && tn + sn <= usize::MAX,
        sn == if low_first { (tn + sn) / 2 + (tn + sn) % 2 } else { (tn + sn) / 2 },
        forall|i: int| 0 <= i < old(target).len() ==> -134_217_728i32 <= #[trigger] old(target)[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < src.len() ==> -210_000_000i32 <= #[trigger] src[i] <= 210_000_000i32,
    ensures
        final(target).len() == old(target).len(),
        forall|r: int, c: int| 0 <= r < tn && 0 <= c < sw ==> {
            let rl = if low_first { r } else { if r == 0 { 0int } else { r - 1 } };
            let rr = if low_first { if r + 1 < sn { r + 1 } else { sn as int - 1 } } else { if r < sn { r } else { sn as int - 1 } };
            #[trigger] final(target)[r * (sw as int) + c]
                == (old(target)[r * (sw as int) + c] as int
                    + ((((src[rl * (sw as int) + c] as int) + (src[rr * (sw as int) + c] as int)) as i32) >> 1i32) as int) as i32
        },
))]
fn strip_lift_5_3_predict(
    target: &mut [i32],
    src: &[i32],
    tn: usize,
    sn: usize,
    sw: usize,
    low_first: bool,
) {
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= tn,
            sw > 0,
            target.len() == tn * sw && old(target).len() == tn * sw,
            src.len() == sn * sw,
            tn + sn >= 2,
            sn == if low_first { (tn + sn) / 2 + (tn + sn) % 2 } else { (tn + sn) / 2 },
            forall|i: int| 0 <= i < src.len() ==> -210_000_000i32 <= #[trigger] src[i] <= 210_000_000i32,
            forall|i: int| 0 <= i < old(target).len() ==> -134_217_728i32 <= #[trigger] old(target)[i] <= 134_217_728i32,
            forall|row: int, c: int| r <= row < tn && 0 <= c < sw ==>
                target@[row * (sw as int) + c] == #[trigger] old(target)@[row * (sw as int) + c],
            forall|row: int, c: int| 0 <= row < r && 0 <= c < sw ==> {
                let rl = if low_first { row } else { if row == 0 { 0int } else { row - 1 } };
                let rr = if low_first { if row + 1 < sn { row + 1 } else { sn as int - 1 } } else { if row < sn { row } else { sn as int - 1 } };
                target@[row * (sw as int) + c]
                    == (#[trigger] old(target)@[row * (sw as int) + c] as int
                        + ((((src@[rl * (sw as int) + c] as int) + (src@[rr * (sw as int) + c] as int)) as i32) >> 1i32) as int) as i32
            },
        decreases tn - r,
    ))]
    while r < tn {
        let rl = if low_first {
            r
        } else if r == 0 {
            0
        } else {
            r - 1
        };
        let rr = if low_first {
            if r + 1 < sn { r + 1 } else { sn - 1 }
        } else if r < sn {
            r
        } else {
            sn - 1
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((r + 1) * sw == r * sw + sw && (r + 1) * sw <= tn * sw
                && (rl + 1) * sw == rl * sw + sw && (rl + 1) * sw <= sn * sw
                && (rr + 1) * sw == rr * sw + sw && (rr + 1) * sw <= sn * sw) by(nonlinear_arith)
                requires r < tn, rl < sn, rr < sn;
        }
        let dst_off = r * sw;
        let left_row = &src[rl * sw..(rl + 1) * sw];
        let right_row = &src[rr * sw..(rr + 1) * sw];
        let mut c = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= sw,
                r < tn && sw > 0,
                dst_off == r * sw && dst_off + sw <= target.len(),
                target.len() == tn * sw && old(target).len() == tn * sw,
                left_row.len() == sw && right_row.len() == sw,
                (rl + 1) * sw == rl * sw + sw && (rl + 1) * sw <= src.len(),
                (rr + 1) * sw == rr * sw + sw && (rr + 1) * sw <= src.len(),
                left_row@ == src@.subrange((rl * sw) as int, ((rl + 1) * sw) as int),
                right_row@ == src@.subrange((rr * sw) as int, ((rr + 1) * sw) as int),
                forall|k: int| 0 <= k < src.len() ==> -210_000_000i32 <= #[trigger] src@[k] <= 210_000_000i32,
                forall|k: int| 0 <= k < old(target).len() ==> -134_217_728i32 <= #[trigger] old(target)@[k] <= 134_217_728i32,
                forall|row: int, col: int| (r + 1) as int <= row < tn && 0 <= col < sw ==>
                    target@[row * (sw as int) + col] == #[trigger] old(target)@[row * (sw as int) + col],
                forall|col: int| c <= col < sw ==>
                    target@[dst_off as int + col] == #[trigger] old(target)@[dst_off as int + col],
                forall|row: int, col: int| 0 <= row < r && 0 <= col < sw ==> {
                    let rl2 = if low_first { row } else { if row == 0 { 0int } else { row - 1 } };
                    let rr2 = if low_first { if row + 1 < sn { row + 1 } else { sn as int - 1 } } else { if row < sn { row } else { sn as int - 1 } };
                    target@[row * (sw as int) + col]
                        == (#[trigger] old(target)@[row * (sw as int) + col] as int
                            + ((((src@[rl2 * (sw as int) + col] as int) + (src@[rr2 * (sw as int) + col] as int)) as i32) >> 1i32) as int) as i32
                },
                forall|col: int| 0 <= col < c ==> {
                    target@[dst_off as int + col]
                        == (#[trigger] old(target)@[dst_off as int + col] as int
                            + ((((left_row@[col] as int) + (right_row@[col] as int)) as i32) >> 1i32) as int) as i32
                },
            decreases sw - c,
        ))]
        while c < sw {
            let a = left_row[c];
            let b = right_row[c];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[dst_off as int + c as int] == old(target)@[dst_off as int + c as int]);
                let sum = (a as int + b as int) as i32;
                assert(-210_000_000i32 <= (sum >> 1i32) <= 210_000_000i32) by(bit_vector)
                    requires -420_000_000i32 <= sum <= 420_000_000i32;
                assert forall|row: int, col: int| #![trigger old(target)@[row * (sw as int) + col]]
                    0 <= row < tn && 0 <= col < sw && row != r as int implies
                    row * (sw as int) + col != dst_off as int + c as int by {
                    crate::specs::rowwise_index(row, col, sw as int);
                    crate::specs::rowwise_index(r as int, c as int, sw as int);
                }
            }
            target[dst_off + c] += (a + b) >> 1;
            c += 1;
        }
        r += 1;
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        sw > 0,
        target.len() == tn * sw,
        src.len() == sn * sw,
        tn + sn >= 2 && tn + sn <= usize::MAX,
        tn == if target_first { (tn + sn) / 2 + (tn + sn) % 2 } else { (tn + sn) / 2 },
        0 <= target_bound <= 300_000_000i64,
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        0 <= out_bound <= 1_000_000_000i64,
        target_bound + delta_bound <= out_bound,
        -110_000i64 <= factor <= 110_000i64,
        (2 * src_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|i: int| 0 <= i < old(target).len() ==> -target_bound <= #[trigger] old(target)[i] <= target_bound,
        forall|i: int| 0 <= i < src.len() ==> -src_bound <= #[trigger] src[i] <= src_bound,
    ensures
        final(target).len() == old(target).len(),
        forall|i: int| 0 <= i < final(target).len() ==> -out_bound <= #[trigger] final(target)[i] <= out_bound,
        forall|r: int, c: int| 0 <= r < tn && 0 <= c < sw ==> {
            let rl = if target_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if target_first { if r < sn { r } else { sn as int - 1 } } else { if r + 1 < sn { r + 1 } else { sn as int - 1 } };
            #[trigger] final(target)[r * (sw as int) + c]
                == (old(target)[r * (sw as int) + c] as int
                    - (((((src[rl * (sw as int) + c] as int + src[rr * (sw as int) + c] as int) as i64 * factor + 32768i64) as i64) >> 16i64) as int)) as i32
        },
))]
fn strip_lift_9_7(
    target: &mut [i32],
    src: &[i32],
    tn: usize,
    sn: usize,
    sw: usize,
    target_first: bool,
    factor: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] target_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_bound: i64,
) {
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= tn,
            sw > 0,
            target.len() == tn * sw && old(target).len() == tn * sw,
            src.len() == sn * sw,
            tn + sn >= 2,
            tn == if target_first { (tn + sn) / 2 + (tn + sn) % 2 } else { (tn + sn) / 2 },
            0 <= target_bound <= 300_000_000i64,
            0 <= src_bound <= 300_000_000i64,
            0 <= delta_bound <= 600_000_000i64,
            0 <= out_bound <= 1_000_000_000i64,
            target_bound + delta_bound <= out_bound,
            -110_000i64 <= factor <= 110_000i64,
            (2 * src_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
                <= (delta_bound as int) * 65536 + 65535,
            forall|i: int| 0 <= i < src.len() ==> -src_bound <= #[trigger] src[i] <= src_bound,
            forall|i: int| 0 <= i < old(target).len() ==> -target_bound <= #[trigger] old(target)[i] <= target_bound,
            forall|row: int, c: int| r <= row < tn && 0 <= c < sw ==>
                target@[row * (sw as int) + c] == #[trigger] old(target)@[row * (sw as int) + c],
            forall|row: int, c: int| 0 <= row < r && 0 <= c < sw ==> {
                let rl = if target_first { if row == 0 { 0int } else { row - 1 } } else { row };
                let rr = if target_first { if row < sn { row } else { sn as int - 1 } } else { if row + 1 < sn { row + 1 } else { sn as int - 1 } };
                target@[row * (sw as int) + c]
                    == (#[trigger] old(target)@[row * (sw as int) + c] as int
                        - (((((src@[rl * (sw as int) + c] as int + src@[rr * (sw as int) + c] as int) as i64 * factor + 32768i64) as i64) >> 16i64) as int)) as i32
            },
        decreases tn - r,
    ))]
    while r < tn {
        let rl = if target_first {
            if r == 0 { 0 } else { r - 1 }
        } else {
            r
        };
        let rr = if target_first {
            if r < sn { r } else { sn - 1 }
        } else if r + 1 < sn {
            r + 1
        } else {
            sn - 1
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((r + 1) * sw == r * sw + sw && (r + 1) * sw <= tn * sw
                && (rl + 1) * sw == rl * sw + sw && (rl + 1) * sw <= sn * sw
                && (rr + 1) * sw == rr * sw + sw && (rr + 1) * sw <= sn * sw) by(nonlinear_arith)
                requires r < tn, rl < sn, rr < sn;
        }
        let dst_off = r * sw;
        let left_row = &src[rl * sw..(rl + 1) * sw];
        let right_row = &src[rr * sw..(rr + 1) * sw];
        let mut c = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= sw,
                r < tn && sw > 0,
                dst_off == r * sw && dst_off + sw <= target.len(),
                target.len() == tn * sw && old(target).len() == tn * sw,
                left_row.len() == sw && right_row.len() == sw,
                (rl + 1) * sw == rl * sw + sw && (rl + 1) * sw <= src.len(),
                (rr + 1) * sw == rr * sw + sw && (rr + 1) * sw <= src.len(),
                left_row@ == src@.subrange((rl * sw) as int, ((rl + 1) * sw) as int),
                right_row@ == src@.subrange((rr * sw) as int, ((rr + 1) * sw) as int),
                0 <= target_bound <= 300_000_000i64,
                0 <= src_bound <= 300_000_000i64,
                0 <= delta_bound <= 600_000_000i64,
                0 <= out_bound <= 1_000_000_000i64,
                target_bound + delta_bound <= out_bound,
                -110_000i64 <= factor <= 110_000i64,
                (2 * src_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
                    <= (delta_bound as int) * 65536 + 65535,
                forall|k: int| 0 <= k < src.len() ==> -src_bound <= #[trigger] src@[k] <= src_bound,
                forall|k: int| 0 <= k < old(target).len() ==> -target_bound <= #[trigger] old(target)@[k] <= target_bound,
                forall|row: int, col: int| (r + 1) as int <= row < tn && 0 <= col < sw ==>
                    target@[row * (sw as int) + col] == #[trigger] old(target)@[row * (sw as int) + col],
                forall|col: int| c <= col < sw ==>
                    target@[dst_off as int + col] == #[trigger] old(target)@[dst_off as int + col],
                forall|row: int, col: int| 0 <= row < r && 0 <= col < sw ==> {
                    let rl2 = if target_first { if row == 0 { 0int } else { row - 1 } } else { row };
                    let rr2 = if target_first { if row < sn { row } else { sn as int - 1 } } else { if row + 1 < sn { row + 1 } else { sn as int - 1 } };
                    target@[row * (sw as int) + col]
                        == (#[trigger] old(target)@[row * (sw as int) + col] as int
                            - (((((src@[rl2 * (sw as int) + col] as int + src@[rr2 * (sw as int) + col] as int) as i64 * factor + 32768i64) as i64) >> 16i64) as int)) as i32
                },
                forall|col: int| 0 <= col < c ==> {
                    target@[dst_off as int + col]
                        == (#[trigger] old(target)@[dst_off as int + col] as int
                            - (((((left_row@[col] as int + right_row@[col] as int) as i64 * factor + 32768i64) as i64) >> 16i64) as int)) as i32
                },
            decreases sw - c,
        ))]
        while c < sw {
            let a = left_row[c];
            let b = right_row[c];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[dst_off as int + c as int] == old(target)@[dst_off as int + c as int]);
                crate::specs::fast_dwt_q16_mul_bound((a as int + b as int) as i64, factor, (2 * src_bound) as i64, delta_bound);
                assert forall|row: int, col: int| #![trigger old(target)@[row * (sw as int) + col]]
                    0 <= row < tn && 0 <= col < sw && row != r as int implies
                    row * (sw as int) + col != dst_off as int + c as int by {
                    crate::specs::rowwise_index(row, col, sw as int);
                    crate::specs::rowwise_index(r as int, c as int, sw as int);
                }
            }
            target[dst_off + c] -= ((i64::from(a + b) * factor + 32_768) >> 16) as i32;
            c += 1;
        }
        r += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < target.len() implies -out_bound <= #[trigger] target@[i] <= out_bound by {
            crate::specs::rowwise_coordinates(i, sw as int, tn as int);
            let row = i / (sw as int);
            let c = i % (sw as int);
            assert(row * (sw as int) + c == i);
            assert(old(target)@[row * (sw as int) + c] == old(target)@[i]);
            let rl = if target_first { if row == 0 { 0int } else { row - 1 } } else { row };
            let rr = if target_first { if row < sn { row } else { sn as int - 1 } } else { if row + 1 < sn { row + 1 } else { sn as int - 1 } };
            assert(0 <= rl * (sw as int) + c < src.len() && 0 <= rr * (sw as int) + c < src.len()) by(nonlinear_arith)
                requires 0 <= rl < sn, 0 <= rr < sn, 0 <= c < sw, src.len() == sn * sw;
            let a = src@[rl * (sw as int) + c];
            let b = src@[rr * (sw as int) + c];
            crate::specs::fast_dwt_q16_mul_bound((a as int + b as int) as i64, factor, (2 * src_bound) as i64, delta_bound);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn strip_gathered(
    plane: Seq<i32>,
    stride: nat,
    y_off: nat,
    x0: nat,
    rows: nat,
    sw: nat,
    irreversible: bool,
    factor: i64,
    strip: Seq<i32>,
) -> bool {
    forall|row: int, c: int| #![trigger strip[row * (sw as int) + c]]
        0 <= row < rows && 0 <= c < sw ==> {
            let v = plane[(y_off as int + row) * (stride as int) + (x0 as int + c)];
            if irreversible {
                -MAX_9_7_1D_INPUT <= v <= MAX_9_7_1D_INPUT
                    && strip[row * (sw as int) + c] == (((((v as i64) * factor + 32768i64) as i64) >> 16i64) as i32)
            } else {
                -MAX_5_3_1D_INPUT <= v <= MAX_5_3_1D_INPUT
                    && strip[row * (sw as int) + c] == v
            }
        }
}
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride > 0,
        sw > 0 && x0 + sw <= stride,
        (y_off as nat + rows as nat) * (stride as nat) <= plane.len(),
        strip.len() == rows * sw,
        factor == K_LOW || factor == K_HIGH,
    ensures
        final(strip).len() == old(strip).len(),
        result ==> strip_gathered(
            plane@, stride as nat, y_off as nat, x0 as nat, rows as nat, sw as nat,
            irreversible, factor, final(strip)@,
        ),
))]
#[inline]
fn gather_strip_rows(
    plane: &[i32],
    stride: usize,
    y_off: usize,
    x0: usize,
    rows: usize,
    sw: usize,
    irreversible: bool,
    factor: i64,
    strip: &mut [i32],
) -> bool {
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= rows,
            sw > 0 && x0 + sw <= stride,
            (y_off as nat + rows as nat) * (stride as nat) <= plane.len(),
            strip.len() == rows * sw && old(strip).len() == rows * sw,
            factor == K_LOW || factor == K_HIGH,
            forall|row: int, c: int| #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)]]
                0 <= row < r && 0 <= c < sw ==> {
                let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                if irreversible {
                    -MAX_9_7_1D_INPUT <= v <= MAX_9_7_1D_INPUT
                        && strip@[row * (sw as int) + c] == (((((v as i64) * factor + 32768i64) as i64) >> 16i64) as i32)
                } else {
                    -MAX_5_3_1D_INPUT <= v <= MAX_5_3_1D_INPUT
                        && strip@[row * (sw as int) + c] == v
                }
            },
        decreases rows - r,
    ))]
    while r < rows {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(y_off + r < y_off + rows && (y_off + rows) <= plane.len()
                && (r + 1) * sw == r * sw + sw && (r + 1) * sw <= rows * sw
                && (y_off + r) * stride <= (y_off + rows) * stride
                && (y_off + r) * stride + x0 + sw <= (y_off + r + 1) * stride
                && (y_off + r + 1) * stride <= (y_off + rows) * stride) by(nonlinear_arith)
                requires r < rows, stride > 0, x0 + sw <= stride,
                    (y_off as nat + rows as nat) * (stride as nat) <= plane.len();
        }
        let src_off = (y_off + r) * stride + x0;
        let dst_off = r * sw;
        let mut c = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= sw,
                r < rows && sw > 0 && x0 + sw <= stride,
                src_off == (y_off + r) * stride + x0 && src_off + sw <= plane.len(),
                dst_off == r * sw && dst_off + sw <= strip.len(),
                strip.len() == rows * sw && old(strip).len() == rows * sw,
                factor == K_LOW || factor == K_HIGH,
                forall|row: int, col: int| #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)]]
                    0 <= row < r && 0 <= col < sw ==> {
                    let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)];
                    if irreversible {
                        -MAX_9_7_1D_INPUT <= v <= MAX_9_7_1D_INPUT
                            && strip@[row * (sw as int) + col] == (((((v as i64) * factor + 32768i64) as i64) >> 16i64) as i32)
                    } else {
                        -MAX_5_3_1D_INPUT <= v <= MAX_5_3_1D_INPUT
                            && strip@[row * (sw as int) + col] == v
                    }
                },
                forall|col: int| #![trigger plane@[src_off as int + col]] 0 <= col < c ==> {
                    let v = plane@[src_off as int + col];
                    if irreversible {
                        -MAX_9_7_1D_INPUT <= v <= MAX_9_7_1D_INPUT
                            && strip@[dst_off as int + col] == (((((v as i64) * factor + 32768i64) as i64) >> 16i64) as i32)
                    } else {
                        -MAX_5_3_1D_INPUT <= v <= MAX_5_3_1D_INPUT
                            && strip@[dst_off as int + col] == v
                    }
                },
            decreases sw - c,
        ))]
        while c < sw {
            let v = plane[src_off + c];
            if irreversible {
                #[allow(
                    clippy::manual_range_contains,
                    reason = "Direct comparisons keep Verus invariants simple."
                )]
                if v < -MAX_9_7_1D_INPUT || v > MAX_9_7_1D_INPUT {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    let out_b = if factor == K_LOW { 83_000_000i64 } else { 55_000_000i64 };
                    crate::specs::fast_dwt_q16_mul_bound(v as i64, factor, MAX_9_7_1D_INPUT as i64, out_b);
                    assert forall|row: int, col: int| #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)]]
                        0 <= row < r && 0 <= col < sw implies row * (sw as int) + col != dst_off as int + c as int by {
                        crate::specs::rowwise_index(row, col, sw as int);
                        crate::specs::rowwise_index(r as int, c as int, sw as int);
                    }
                }
                strip[dst_off + c] = ((i64::from(v) * factor + 32_768) >> 16) as i32;
            } else {
                #[allow(
                    clippy::manual_range_contains,
                    reason = "Direct comparisons keep Verus invariants simple."
                )]
                if v < -MAX_5_3_1D_INPUT || v > MAX_5_3_1D_INPUT {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|row: int, col: int| #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)]]
                        0 <= row < r && 0 <= col < sw implies row * (sw as int) + col != dst_off as int + c as int by {
                        crate::specs::rowwise_index(row, col, sw as int);
                        crate::specs::rowwise_index(r as int, c as int, sw as int);
                    }
                }
                strip[dst_off + c] = v;
            }
            c += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|col: int| #![trigger plane@[(y_off as int + r as int) * (stride as int) + (x0 as int + col)]]
                0 <= col < sw implies {
                let v = plane@[(y_off as int + r as int) * (stride as int) + (x0 as int + col)];
                if irreversible {
                    -MAX_9_7_1D_INPUT <= v <= MAX_9_7_1D_INPUT
                        && strip@[(r as int) * (sw as int) + col] == (((((v as i64) * factor + 32768i64) as i64) >> 16i64) as i32)
                } else {
                    -MAX_5_3_1D_INPUT <= v <= MAX_5_3_1D_INPUT
                        && strip@[(r as int) * (sw as int) + col] == v
                }
            } by {
                assert((y_off as int + r as int) * (stride as int) + (x0 as int + col) == src_off as int + col);
                assert((r as int) * (sw as int) + col == dst_off as int + col);
                let _ = plane@[src_off as int + col];
            }
        }
        r += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|row: int, c: int| 0 <= row < rows && 0 <= c < sw implies {
            let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
            if irreversible {
                -MAX_9_7_1D_INPUT <= v <= MAX_9_7_1D_INPUT
                    && #[trigger] strip@[row * (sw as int) + c] == (((((v as i64) * factor + 32768i64) as i64) >> 16i64) as i32)
            } else {
                -MAX_5_3_1D_INPUT <= v <= MAX_5_3_1D_INPUT
                    && #[trigger] strip@[row * (sw as int) + c] == v
            }
        } by {
            let _ = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        sw > 0 && x0 + sw <= stride,
        lh + hh >= 2 && lh + hh <= u32::MAX,
        lh == if low_first { ((lh + hh) / 2 + (lh + hh) % 2) as int } else { ((lh + hh) / 2) as int },
        ((lh + hh) as nat) * (stride as nat) <= old(plane).len(),
        strip_l.len() == lh * sw,
        strip_h.len() == hh * sw,
    ensures
        final(plane).len() == old(plane).len(),
        forall|r: int, c: int|
            0 <= r && 0 <= c < stride && (r * (stride as int) + c) < old(plane).len()
                && (r >= lh + hh || c < x0 || c >= x0 + sw) ==>
                #[trigger] final(plane)[r * (stride as int) + c] == old(plane)[r * (stride as int) + c],
        forall|r: int, c: int| 0 <= r < lh + hh && 0 <= c < sw ==>
            #[trigger] final(plane)[r * (stride as int) + (x0 as int + c)]
                == if (r % 2 == 0) == low_first {
                    strip_l@[(r / 2) * (sw as int) + c]
                } else {
                    strip_h@[(r / 2) * (sw as int) + c]
                },
))]
#[inline]
fn scatter_strip_rows(
    plane: &mut [i32],
    stride: usize,
    x0: usize,
    sw: usize,
    lh: usize,
    hh: usize,
    low_first: bool,
    strip_l: &[i32],
    strip_h: &[i32],
) {
    let out_h = lh + hh;
    let mut y = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            y <= out_h,
            sw > 0 && x0 + sw <= stride,
            lh + hh == out_h && out_h <= u32::MAX,
            lh == if low_first { (out_h / 2 + out_h % 2) as int } else { (out_h / 2) as int },
            (out_h as nat) * (stride as nat) <= plane.len(),
            plane.len() == old(plane).len(),
            strip_l.len() == lh * sw,
            strip_h.len() == hh * sw,
            forall|row: int, c: int|
                0 <= row && 0 <= c < stride && (row * (stride as int) + c) < plane.len()
                    && (row >= y || c < x0 || c >= x0 + sw) ==>
                    plane@[row * (stride as int) + c] == #[trigger] old(plane)[row * (stride as int) + c],
            forall|hr2: int, c: int| 0 <= hr2 < lh && 0 <= c < sw
                && (if low_first { 2 * hr2 } else { 2 * hr2 + 1 }) < y ==>
                plane@[(if low_first { 2 * hr2 } else { 2 * hr2 + 1 }) * (stride as int) + (x0 as int + c)]
                    == #[trigger] strip_l@[hr2 * (sw as int) + c],
            forall|hr2: int, c: int| 0 <= hr2 < hh && 0 <= c < sw
                && (if low_first { 2 * hr2 + 1 } else { 2 * hr2 }) < y ==>
                plane@[(if low_first { 2 * hr2 + 1 } else { 2 * hr2 }) * (stride as int) + (x0 as int + c)]
                    == #[trigger] strip_h@[hr2 * (sw as int) + c],
        decreases out_h - y,
    ))]
    while y < out_h {
        let is_low = (y & 1 == 0) == low_first;
        let hr = y >> 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y & 1usize == 0usize) == (y % 2 == 0)) by(bit_vector);
            assert((y >> 1usize) == y / 2) by(bit_vector);
            assert(y * stride + x0 + sw <= (y + 1) * stride && (y + 1) * stride <= out_h * stride) by(nonlinear_arith)
                requires y < out_h, x0 + sw <= stride;
            if is_low {
                assert((hr + 1) * sw == hr * sw + sw && (hr + 1) * sw <= lh * sw) by(nonlinear_arith)
                    requires hr < lh;
            } else {
                assert((hr + 1) * sw == hr * sw + sw && (hr + 1) * sw <= hh * sw) by(nonlinear_arith)
                    requires hr < hh;
            }
        }
        let src_row = if is_low {
            &strip_l[hr * sw..(hr + 1) * sw]
        } else {
            &strip_h[hr * sw..(hr + 1) * sw]
        };
        let dst_off = y * stride + x0;
        let mut c = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= sw,
                y < out_h && sw > 0 && x0 + sw <= stride,
                lh + hh == out_h,
                dst_off == y * stride + x0 && dst_off + sw <= plane.len(),
                plane.len() == old(plane).len(),
                strip_l.len() == lh * sw && strip_h.len() == hh * sw,
                src_row.len() == sw,
                is_low == ((y % 2 == 0) == low_first) && hr == y / 2,
                src_row@ == if is_low {
                    strip_l@.subrange((hr * sw) as int, ((hr + 1) * sw) as int)
                } else {
                    strip_h@.subrange((hr * sw) as int, ((hr + 1) * sw) as int)
                },
                forall|row: int, col: int|
                    0 <= row && 0 <= col < stride && (row * (stride as int) + col) < plane.len()
                        && (row > y || c < sw && row == y && col >= x0 + c || c == sw && row == y && col >= x0 + sw || col < x0 || col >= x0 + sw) ==>
                        plane@[row * (stride as int) + col] == #[trigger] old(plane)[row * (stride as int) + col],
                forall|hr2: int, col: int| 0 <= hr2 < lh && 0 <= col < sw
                    && (if low_first { 2 * hr2 } else { 2 * hr2 + 1 }) < y ==>
                    plane@[(if low_first { 2 * hr2 } else { 2 * hr2 + 1 }) * (stride as int) + (x0 as int + col)]
                        == #[trigger] strip_l@[hr2 * (sw as int) + col],
                forall|hr2: int, col: int| 0 <= hr2 < hh && 0 <= col < sw
                    && (if low_first { 2 * hr2 + 1 } else { 2 * hr2 }) < y ==>
                    plane@[(if low_first { 2 * hr2 + 1 } else { 2 * hr2 }) * (stride as int) + (x0 as int + col)]
                        == #[trigger] strip_h@[hr2 * (sw as int) + col],
                forall|col: int| #![trigger src_row@[col]] 0 <= col < c ==>
                    plane@[dst_off as int + col] == src_row@[col],
            decreases sw - c,
        ))]
        while c < sw {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|row: int, col: int| #![trigger old(plane)[row * (stride as int) + col]]
                    0 <= row && 0 <= col < stride && (row * (stride as int) + col) < plane.len()
                        && !(row == y as int && col == (x0 + c) as int) implies
                    row * (stride as int) + col != dst_off as int + c as int by {
                    crate::specs::rowwise_index(row, col, stride as int);
                    crate::specs::rowwise_index(y as int, (x0 + c) as int, stride as int);
                }
                assert forall|hr2: int, col: int| #![trigger strip_l@[hr2 * (sw as int) + col]]
                    0 <= hr2 < lh && 0 <= col < sw
                        && (if low_first { 2 * hr2 } else { 2 * hr2 + 1 }) < y implies
                    (if low_first { 2 * hr2 } else { 2 * hr2 + 1 }) * (stride as int) + (x0 as int + col) != dst_off as int + c as int by {
                    let row = if low_first { 2 * hr2 } else { 2 * hr2 + 1 };
                    crate::specs::rowwise_index(row, x0 as int + col, stride as int);
                    crate::specs::rowwise_index(y as int, (x0 + c) as int, stride as int);
                }
                assert forall|hr2: int, col: int| #![trigger strip_h@[hr2 * (sw as int) + col]]
                    0 <= hr2 < hh && 0 <= col < sw
                        && (if low_first { 2 * hr2 + 1 } else { 2 * hr2 }) < y implies
                    (if low_first { 2 * hr2 + 1 } else { 2 * hr2 }) * (stride as int) + (x0 as int + col) != dst_off as int + c as int by {
                    let row = if low_first { 2 * hr2 + 1 } else { 2 * hr2 };
                    crate::specs::rowwise_index(row, x0 as int + col, stride as int);
                    crate::specs::rowwise_index(y as int, (x0 + c) as int, stride as int);
                }
            }
            plane[dst_off + c] = src_row[c];
            c += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if is_low {
                assert forall|col: int| 0 <= col < sw implies
                    plane@[(y as int) * (stride as int) + (x0 as int + col)] == #[trigger] strip_l@[(hr as int) * (sw as int) + col] by {
                    let _ = src_row@[col];
                    assert(dst_off as int + col == (y as int) * (stride as int) + (x0 as int + col));
                }
            } else {
                assert forall|col: int| 0 <= col < sw implies
                    plane@[(y as int) * (stride as int) + (x0 as int + col)] == #[trigger] strip_h@[(hr as int) * (sw as int) + col] by {
                    let _ = src_row@[col];
                    assert(dst_off as int + col == (y as int) * (stride as int) + (x0 as int + col));
                }
            }
        }
        y += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|r: int, c: int| 0 <= r < out_h && 0 <= c < sw implies
            #[trigger] plane@[r * (stride as int) + (x0 as int + c)]
                == if (r % 2 == 0) == low_first {
                    strip_l@[(r / 2) * (sw as int) + c]
                } else {
                    strip_h@[(r / 2) * (sw as int) + c]
                } by {
            if (r % 2 == 0) == low_first {
                let hr2 = r / 2;
                assert((if low_first { 2 * hr2 } else { 2 * hr2 + 1 }) == r);
                let _ = strip_l@[hr2 * (sw as int) + c];
            } else {
                let hr2 = r / 2;
                assert((if low_first { 2 * hr2 + 1 } else { 2 * hr2 }) == r);
                let _ = strip_h@[hr2 * (sw as int) + c];
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        x0 + sw <= stride && sw > 0,
        lh + hh >= 2 && lh + hh <= u32::MAX,
        lh == crate::specs::part1_low_count((lh + hh) as u32, low_first) as nat,
        ((lh + hh) as nat) * (stride as nat) <= plane_orig.len(),
        strip_l.len() == lh * sw && strip_h.len() == hh * sw,
        strip_gathered(plane_orig@, stride as nat, 0, x0 as nat, lh as nat, sw as nat, true, K_LOW, strip_l@),
        strip_gathered(plane_orig@, stride as nat, lh as nat, x0 as nat, hh as nat, sw as nat, true, K_HIGH, strip_h@),
    ensures
        final(strip_l).len() == old(strip_l).len(),
        final(strip_h).len() == old(strip_h).len(),
        forall|c: int| 0 <= c < sw ==> {
            crate::specs::part1_inverse_nine_seven(
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, 0, lh as nat, x0 as int + c),
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, lh as nat, hh as nat, x0 as int + c),
                low_first,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_interleave_i32(
                    #[trigger] strip_col(final(strip_l)@, lh as nat, sw as nat, c),
                    strip_col(final(strip_h)@, hh as nat, sw as nat, c),
                    low_first,
                )
            )
        },
))]
#[inline]
fn dwt_vertical_strip_lift_9_7(
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plane_orig: &[i32],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] stride: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] x0: usize,
    sw: usize,
    lh: usize,
    hh: usize,
    low_first: bool,
    strip_l: &mut [i32],
    strip_h: &mut [i32],
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost sl_0 = strip_l@;
        let ghost sh_0 = strip_h@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((sw as int) * (lh as int) == (lh as int) * (sw as int)
            && (sw as int) * (hh as int) == (hh as int) * (sw as int)) by(nonlinear_arith);
        assert forall|i: int| 0 <= i < strip_l.len() implies -83_000_000i32 <= #[trigger] strip_l@[i] <= 83_000_000i32 by {
            crate::specs::rowwise_coordinates(i, sw as int, lh as int);
            let row = i / (sw as int);
            let c = i % (sw as int);
            assert(row * (sw as int) + c == i);
            let _ = strip_l@[row * (sw as int) + c];
            let v = plane_orig@[row * (stride as int) + (x0 as int + c)];
            crate::specs::fast_dwt_q16_mul_bound(v as i64, K_LOW, MAX_9_7_1D_INPUT as i64, 83_000_000i64);
        }
        assert forall|i: int| 0 <= i < strip_h.len() implies -55_000_000i32 <= #[trigger] strip_h@[i] <= 55_000_000i32 by {
            crate::specs::rowwise_coordinates(i, sw as int, hh as int);
            let row = i / (sw as int);
            let c = i % (sw as int);
            assert(row * (sw as int) + c == i);
            let _ = strip_h@[row * (sw as int) + c];
            let v = plane_orig@[(lh as int + row) * (stride as int) + (x0 as int + c)];
            crate::specs::fast_dwt_q16_mul_bound(v as i64, K_HIGH, MAX_9_7_1D_INPUT as i64, 55_000_000i64);
        }
    }
    strip_lift_9_7(
        strip_l,
        strip_h,
        lh,
        hh,
        sw,
        low_first,
        LIFT_0,
        83_000_000,
        55_000_000,
        49_000_000,
        132_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sl_1 = strip_l@; }
    strip_lift_9_7(
        strip_h,
        strip_l,
        hh,
        lh,
        sw,
        !low_first,
        LIFT_1,
        55_000_000,
        132_000_000,
        234_000_000,
        289_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sh_1 = strip_h@; }
    strip_lift_9_7(
        strip_l,
        strip_h,
        lh,
        hh,
        sw,
        low_first,
        LIFT_2,
        132_000_000,
        289_000_000,
        31_000_000,
        163_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sl_2 = strip_l@; }
    strip_lift_9_7(
        strip_h,
        strip_l,
        hh,
        lh,
        sw,
        !low_first,
        LIFT_3,
        289_000_000,
        163_000_000,
        518_000_000,
        807_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sh_2 = strip_h@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        dwt_vertical_strip_lift_9_7_proof(
            plane_orig@, stride, x0, sw, lh, hh, low_first, sl_0, sh_0, sl_1, sh_1, sl_2, sh_2,
        );
    }
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn dwt_vertical_strip_lift_9_7_col_proof(
    plane_orig: Seq<i32>,
    stride: usize,
    x0: usize,
    sw: usize,
    lh: usize,
    hh: usize,
    low_first: bool,
    sl_0: Seq<i32>,
    sh_0: Seq<i32>,
    sl_1: Seq<i32>,
    sh_1: Seq<i32>,
    sl_2: Seq<i32>,
    sh_2: Seq<i32>,
    c: int,
)
    requires
        stride > 0 && x0 + sw <= stride && sw > 0 && 0 <= c < sw,
        lh + hh >= 2 && lh + hh <= u32::MAX,
        lh == crate::specs::part1_low_count((lh + hh) as u32, low_first) as nat,
        ((lh + hh) as nat) * (stride as nat) <= plane_orig.len(),
        sl_0.len() == lh * sw && sh_0.len() == hh * sw,
        sl_1.len() == lh * sw && sh_1.len() == hh * sw,
        sl_2.len() == lh * sw && sh_2.len() == hh * sw,
        strip_gathered(plane_orig, stride as nat, 0, x0 as nat, lh as nat, sw as nat, true, K_LOW, sl_0),
        strip_gathered(plane_orig, stride as nat, lh as nat, x0 as nat, hh as nat, sw as nat, true, K_HIGH, sh_0),
        forall|i: int| 0 <= i < sl_0.len() ==> -83_000_000i32 <= #[trigger] sl_0[i] <= 83_000_000i32,
        forall|i: int| 0 <= i < sh_0.len() ==> -55_000_000i32 <= #[trigger] sh_0[i] <= 55_000_000i32,
        forall|i: int| 0 <= i < sl_1.len() ==> -132_000_000i32 <= #[trigger] sl_1[i] <= 132_000_000i32,
        forall|i: int| 0 <= i < sh_1.len() ==> -289_000_000i32 <= #[trigger] sh_1[i] <= 289_000_000i32,
        forall|i: int| 0 <= i < sl_2.len() ==> -163_000_000i32 <= #[trigger] sl_2[i] <= 163_000_000i32,
        forall|i: int| 0 <= i < sh_2.len() ==> -807_000_000i32 <= #[trigger] sh_2[i] <= 807_000_000i32,
        forall|r: int, col: int| 0 <= r < lh && 0 <= col < sw ==> {
            let rl = if low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if low_first { if r < hh { r } else { hh as int - 1 } } else { if r + 1 < hh { r + 1 } else { hh as int - 1 } };
            #[trigger] sl_1[r * (sw as int) + col]
                == (sl_0[r * (sw as int) + col] as int
                    - (((((sh_0[rl * (sw as int) + col] as int + sh_0[rr * (sw as int) + col] as int) as i64 * LIFT_0 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, col: int| 0 <= r < hh && 0 <= col < sw ==> {
            let rl = if !low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if !low_first { if r < lh { r } else { lh as int - 1 } } else { if r + 1 < lh { r + 1 } else { lh as int - 1 } };
            #[trigger] sh_1[r * (sw as int) + col]
                == (sh_0[r * (sw as int) + col] as int
                    - (((((sl_1[rl * (sw as int) + col] as int + sl_1[rr * (sw as int) + col] as int) as i64 * LIFT_1 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, col: int| 0 <= r < lh && 0 <= col < sw ==> {
            let rl = if low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if low_first { if r < hh { r } else { hh as int - 1 } } else { if r + 1 < hh { r + 1 } else { hh as int - 1 } };
            #[trigger] sl_2[r * (sw as int) + col]
                == (sl_1[r * (sw as int) + col] as int
                    - (((((sh_1[rl * (sw as int) + col] as int + sh_1[rr * (sw as int) + col] as int) as i64 * LIFT_2 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, col: int| 0 <= r < hh && 0 <= col < sw ==> {
            let rl = if !low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if !low_first { if r < lh { r } else { lh as int - 1 } } else { if r + 1 < lh { r + 1 } else { lh as int - 1 } };
            #[trigger] sh_2[r * (sw as int) + col]
                == (sh_1[r * (sw as int) + col] as int
                    - (((((sl_2[rl * (sw as int) + col] as int + sl_2[rr * (sw as int) + col] as int) as i64 * LIFT_3 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
    ensures
        crate::specs::part1_inverse_nine_seven(
            crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, 0, lh as nat, x0 as int + c),
            crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, lh as nat, hh as nat, x0 as int + c),
            low_first,
        ) == Ok::<Seq<i64>, crate::DecodeError>(
            crate::specs::fast_dwt_interleave_i32(
                strip_col(sl_2, lh as nat, sw as nat, c),
                strip_col(sh_2, hh as nat, sw as nat, c),
                low_first,
            )
        ),
{
    let x = x0 as int + c;
    let l_orig = Seq::new(lh as nat, |row: int| plane_orig[row * (stride as int) + x]);
    let h_orig = Seq::new(hh as nat, |row: int| plane_orig[(lh as int + row) * (stride as int) + x]);
    assert(crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, 0, lh as nat, x) =~= l_orig.map_values(|v: i32| v as i64));
    assert(crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, lh as nat, hh as nat, x) =~= h_orig.map_values(|v: i32| v as i64));
    let lc0 = strip_col(sl_0, lh as nat, sw as nat, c);
    let hc0 = strip_col(sh_0, hh as nat, sw as nat, c);
    let lc1 = strip_col(sl_1, lh as nat, sw as nat, c);
    let hc1 = strip_col(sh_1, hh as nat, sw as nat, c);
    let lc2 = strip_col(sl_2, lh as nat, sw as nat, c);
    let hc2 = strip_col(sh_2, hh as nat, sw as nat, c);
    assert forall|i: int| 0 <= i < lh implies
        -67_108_864i32 <= #[trigger] l_orig[i] <= 67_108_864i32
            && lc0[i] == (((((l_orig[i] as i64) * 80621i64 + 32768i64) as i64) >> 16i64) as i32) by {
        let _ = sl_0[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < hh implies
        -67_108_864i32 <= #[trigger] h_orig[i] <= 67_108_864i32
            && hc0[i] == (((((h_orig[i] as i64) * 53274i64 + 32768i64) as i64) >> 16i64) as i32) by {
        let _ = sh_0[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < lh implies -83_000_000i32 <= #[trigger] lc0[i] <= 83_000_000i32 by {
        assert(0 <= i * (sw as int) + c < (lh * sw) as int) by(nonlinear_arith) requires 0 <= i < lh, 0 <= c < sw;
        let _ = sl_0[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < hh implies -55_000_000i32 <= #[trigger] hc0[i] <= 55_000_000i32 by {
        assert(0 <= i * (sw as int) + c < (hh * sw) as int) by(nonlinear_arith) requires 0 <= i < hh, 0 <= c < sw;
        let _ = sh_0[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < lh implies -132_000_000i32 <= #[trigger] lc1[i] <= 132_000_000i32 by {
        assert(0 <= i * (sw as int) + c < (lh * sw) as int) by(nonlinear_arith) requires 0 <= i < lh, 0 <= c < sw;
        let _ = sl_1[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < hh implies -289_000_000i32 <= #[trigger] hc1[i] <= 289_000_000i32 by {
        assert(0 <= i * (sw as int) + c < (hh * sw) as int) by(nonlinear_arith) requires 0 <= i < hh, 0 <= c < sw;
        let _ = sh_1[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < lh implies -163_000_000i32 <= #[trigger] lc2[i] <= 163_000_000i32 by {
        assert(0 <= i * (sw as int) + c < (lh * sw) as int) by(nonlinear_arith) requires 0 <= i < lh, 0 <= c < sw;
        let _ = sl_2[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < hh implies -807_000_000i32 <= #[trigger] hc2[i] <= 807_000_000i32 by {
        assert(0 <= i * (sw as int) + c < (hh * sw) as int) by(nonlinear_arith) requires 0 <= i < hh, 0 <= c < sw;
        let _ = sh_2[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < lh implies {
        let nl = if low_first { if i == 0 { 0int } else { i - 1 } } else { i };
        let nr = if low_first { if i < hh { i } else { hh as int - 1 } } else { if i + 1 < hh { i + 1 } else { hh as int - 1 } };
        #[trigger] lc1[i] == (lc0[i] as int - (((((hc0[nl] as int + hc0[nr] as int) as i64 * LIFT_0 + 32768i64) as i64) >> 16i64) as int)) as i32
    } by {
        let _ = sl_1[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < hh implies {
        let nl = if !low_first { if i == 0 { 0int } else { i - 1 } } else { i };
        let nr = if !low_first { if i < lh { i } else { lh as int - 1 } } else { if i + 1 < lh { i + 1 } else { lh as int - 1 } };
        #[trigger] hc1[i] == (hc0[i] as int - (((((lc1[nl] as int + lc1[nr] as int) as i64 * LIFT_1 + 32768i64) as i64) >> 16i64) as int)) as i32
    } by {
        let _ = sh_1[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < lh implies {
        let nl = if low_first { if i == 0 { 0int } else { i - 1 } } else { i };
        let nr = if low_first { if i < hh { i } else { hh as int - 1 } } else { if i + 1 < hh { i + 1 } else { hh as int - 1 } };
        #[trigger] lc2[i] == (lc1[i] as int - (((((hc1[nl] as int + hc1[nr] as int) as i64 * LIFT_2 + 32768i64) as i64) >> 16i64) as int)) as i32
    } by {
        let _ = sl_2[i * (sw as int) + c];
    }
    assert forall|i: int| 0 <= i < hh implies {
        let nl = if !low_first { if i == 0 { 0int } else { i - 1 } } else { i };
        let nr = if !low_first { if i < lh { i } else { lh as int - 1 } } else { if i + 1 < lh { i + 1 } else { lh as int - 1 } };
        #[trigger] hc2[i] == (hc1[i] as int - (((((lc2[nl] as int + lc2[nr] as int) as i64 * LIFT_3 + 32768i64) as i64) >> 16i64) as int)) as i32
    } by {
        let _ = sh_2[i * (sw as int) + c];
    }
    dwt_row_9_7_proof(l_orig, h_orig, lc0, hc0, lc1, hc1, lc2, hc2, low_first);
}

#[verifier::spinoff_prover]
proof fn dwt_vertical_strip_lift_9_7_proof(
    plane_orig: Seq<i32>,
    stride: usize,
    x0: usize,
    sw: usize,
    lh: usize,
    hh: usize,
    low_first: bool,
    sl_0: Seq<i32>,
    sh_0: Seq<i32>,
    sl_1: Seq<i32>,
    sh_1: Seq<i32>,
    sl_2: Seq<i32>,
    sh_2: Seq<i32>,
)
    requires
        stride > 0 && x0 + sw <= stride && sw > 0,
        lh + hh >= 2 && lh + hh <= u32::MAX,
        lh == crate::specs::part1_low_count((lh + hh) as u32, low_first) as nat,
        ((lh + hh) as nat) * (stride as nat) <= plane_orig.len(),
        sl_0.len() == lh * sw && sh_0.len() == hh * sw,
        sl_1.len() == lh * sw && sh_1.len() == hh * sw,
        sl_2.len() == lh * sw && sh_2.len() == hh * sw,
        strip_gathered(plane_orig, stride as nat, 0, x0 as nat, lh as nat, sw as nat, true, K_LOW, sl_0),
        strip_gathered(plane_orig, stride as nat, lh as nat, x0 as nat, hh as nat, sw as nat, true, K_HIGH, sh_0),
        forall|i: int| 0 <= i < sl_0.len() ==> -83_000_000i32 <= #[trigger] sl_0[i] <= 83_000_000i32,
        forall|i: int| 0 <= i < sh_0.len() ==> -55_000_000i32 <= #[trigger] sh_0[i] <= 55_000_000i32,
        forall|i: int| 0 <= i < sl_1.len() ==> -132_000_000i32 <= #[trigger] sl_1[i] <= 132_000_000i32,
        forall|i: int| 0 <= i < sh_1.len() ==> -289_000_000i32 <= #[trigger] sh_1[i] <= 289_000_000i32,
        forall|i: int| 0 <= i < sl_2.len() ==> -163_000_000i32 <= #[trigger] sl_2[i] <= 163_000_000i32,
        forall|i: int| 0 <= i < sh_2.len() ==> -807_000_000i32 <= #[trigger] sh_2[i] <= 807_000_000i32,
        forall|r: int, c: int| 0 <= r < lh && 0 <= c < sw ==> {
            let rl = if low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if low_first { if r < hh { r } else { hh as int - 1 } } else { if r + 1 < hh { r + 1 } else { hh as int - 1 } };
            #[trigger] sl_1[r * (sw as int) + c]
                == (sl_0[r * (sw as int) + c] as int
                    - (((((sh_0[rl * (sw as int) + c] as int + sh_0[rr * (sw as int) + c] as int) as i64 * LIFT_0 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, c: int| 0 <= r < hh && 0 <= c < sw ==> {
            let rl = if !low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if !low_first { if r < lh { r } else { lh as int - 1 } } else { if r + 1 < lh { r + 1 } else { lh as int - 1 } };
            #[trigger] sh_1[r * (sw as int) + c]
                == (sh_0[r * (sw as int) + c] as int
                    - (((((sl_1[rl * (sw as int) + c] as int + sl_1[rr * (sw as int) + c] as int) as i64 * LIFT_1 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, c: int| 0 <= r < lh && 0 <= c < sw ==> {
            let rl = if low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if low_first { if r < hh { r } else { hh as int - 1 } } else { if r + 1 < hh { r + 1 } else { hh as int - 1 } };
            #[trigger] sl_2[r * (sw as int) + c]
                == (sl_1[r * (sw as int) + c] as int
                    - (((((sh_1[rl * (sw as int) + c] as int + sh_1[rr * (sw as int) + c] as int) as i64 * LIFT_2 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, c: int| 0 <= r < hh && 0 <= c < sw ==> {
            let rl = if !low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if !low_first { if r < lh { r } else { lh as int - 1 } } else { if r + 1 < lh { r + 1 } else { lh as int - 1 } };
            #[trigger] sh_2[r * (sw as int) + c]
                == (sh_1[r * (sw as int) + c] as int
                    - (((((sl_2[rl * (sw as int) + c] as int + sl_2[rr * (sw as int) + c] as int) as i64 * LIFT_3 + 32768i64) as i64) >> 16i64) as int)) as i32
        },
    ensures
        forall|c: int| 0 <= c < sw ==> {
            crate::specs::part1_inverse_nine_seven(
                crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, 0, lh as nat, x0 as int + c),
                crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, lh as nat, hh as nat, x0 as int + c),
                low_first,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_interleave_i32(
                    #[trigger] strip_col(sl_2, lh as nat, sw as nat, c),
                    strip_col(sh_2, hh as nat, sw as nat, c),
                    low_first,
                )
            )
        },
{
    assert forall|c: int| 0 <= c < sw implies {
        crate::specs::part1_inverse_nine_seven(
            crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, 0, lh as nat, x0 as int + c),
            crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, lh as nat, hh as nat, x0 as int + c),
            low_first,
        ) == Ok::<Seq<i64>, crate::DecodeError>(
            crate::specs::fast_dwt_interleave_i32(#[trigger] strip_col(sl_2, lh as nat, sw as nat, c), strip_col(sh_2, hh as nat, sw as nat, c), low_first)
        )
    } by {
        dwt_vertical_strip_lift_9_7_col_proof(
            plane_orig, stride, x0, sw, lh, hh, low_first, sl_0, sh_0, sl_1, sh_1, sl_2, sh_2, c,
        );
    }
}
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        x0 + sw <= stride && sw > 0,
        lh + hh >= 2 && lh + hh <= u32::MAX,
        lh == crate::specs::part1_low_count((lh + hh) as u32, low_first) as nat,
        ((lh + hh) as nat) * (stride as nat) <= plane_orig.len(),
        strip_l.len() == lh * sw && strip_h.len() == hh * sw,
        strip_gathered(plane_orig@, stride as nat, 0, x0 as nat, lh as nat, sw as nat, false, K_LOW, strip_l@),
        strip_gathered(plane_orig@, stride as nat, lh as nat, x0 as nat, hh as nat, sw as nat, false, K_HIGH, strip_h@),
    ensures
        final(strip_l).len() == old(strip_l).len(),
        final(strip_h).len() == old(strip_h).len(),
        forall|c: int| 0 <= c < sw ==> {
            crate::specs::part1_inverse_five_three(
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, 0, lh as nat, x0 as int + c),
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, lh as nat, hh as nat, x0 as int + c),
                low_first,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_interleave_i32(
                    #[trigger] strip_col(final(strip_l)@, lh as nat, sw as nat, c),
                    strip_col(final(strip_h)@, hh as nat, sw as nat, c),
                    low_first,
                )
            )
        },
))]
#[inline]
fn dwt_vertical_strip_lift_5_3(
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plane_orig: &[i32],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] stride: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] x0: usize,
    sw: usize,
    lh: usize,
    hh: usize,
    low_first: bool,
    strip_l: &mut [i32],
    strip_h: &mut [i32],
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost sl_0 = strip_l@;
        let ghost sh_0 = strip_h@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((sw as int) * (lh as int) == (lh as int) * (sw as int)
            && (sw as int) * (hh as int) == (hh as int) * (sw as int)) by(nonlinear_arith);
        assert forall|i: int| 0 <= i < strip_l.len() implies -MAX_5_3_1D_INPUT <= #[trigger] strip_l@[i] <= MAX_5_3_1D_INPUT by {
            crate::specs::rowwise_coordinates(i, sw as int, lh as int);
            let row = i / (sw as int);
            let c = i % (sw as int);
            assert(row * (sw as int) + c == i);
        }
        assert forall|i: int| 0 <= i < strip_h.len() implies -MAX_5_3_1D_INPUT <= #[trigger] strip_h@[i] <= MAX_5_3_1D_INPUT by {
            crate::specs::rowwise_coordinates(i, sw as int, hh as int);
            let row = i / (sw as int);
            let c = i % (sw as int);
            assert(row * (sw as int) + c == i);
        }
    }
    strip_lift_5_3_update(strip_l, strip_h, lh, hh, sw, low_first);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sl_1 = strip_l@; }
    strip_lift_5_3_predict(strip_h, strip_l, hh, lh, sw, low_first);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sh_1 = strip_h@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|c: int| 0 <= c < sw implies {
            crate::specs::part1_inverse_five_three(
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, 0, lh as nat, x0 as int + c),
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, lh as nat, hh as nat, x0 as int + c),
                low_first,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_interleave_i32(#[trigger] strip_col(sl_1, lh as nat, sw as nat, c), strip_col(sh_1, hh as nat, sw as nat, c), low_first)
            )
        } by {
            let x = x0 as int + c;
            let l_orig = Seq::new(lh as nat, |row: int| plane_orig@[row * (stride as int) + x]);
            let h_orig = Seq::new(hh as nat, |row: int| plane_orig@[(lh as int + row) * (stride as int) + x]);
            assert(crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, 0, lh as nat, x) =~= l_orig.map_values(|v: i32| v as i64));
            assert(crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, lh as nat, hh as nat, x) =~= h_orig.map_values(|v: i32| v as i64));
            let lc1 = strip_col(sl_1, lh as nat, sw as nat, c);
            let hc1 = strip_col(sh_1, hh as nat, sw as nat, c);
            assert(strip_col(sl_0, lh as nat, sw as nat, c) =~= l_orig);
            assert(strip_col(sh_0, hh as nat, sw as nat, c) =~= h_orig);
            assert forall|i: int| 0 <= i < lh implies -210_000_000i32 <= #[trigger] lc1[i] <= 210_000_000i32 by {
                assert(0 <= i * (sw as int) + c < (lh * sw) as int) by(nonlinear_arith)
                    requires 0 <= i < lh, 0 <= c < sw;
                let _ = sl_1[i * (sw as int) + c];
            }
            crate::specs::fast_dwt_interleave_matches(l_orig, h_orig, low_first);
            crate::specs::fast_dwt_5_3_update_step(l_orig, h_orig, lc1, low_first);
            crate::specs::fast_dwt_5_3_predict_step(lc1, h_orig, hc1, low_first);
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride > 0,
        x0 + sw <= out_w && out_w <= stride,
        sw > 0,
        lh + hh >= 2,
        lh + hh <= u32::MAX,
        lh == crate::specs::part1_low_count((lh + hh) as u32, low_first) as nat,
        ((lh + hh) as nat) * (stride as nat) <= old(plane).len(),
        strip_l.len() == lh * sw,
        strip_h.len() == hh * sw,
    ensures
        final(plane).len() == old(plane).len(),
        final(strip_l).len() == old(strip_l).len(),
        final(strip_h).len() == old(strip_h).len(),
        result ==> (
            (forall|r: int, c: int|
                0 <= r && 0 <= c < stride && (r * (stride as int) + c) < old(plane).len()
                    && (r >= lh + hh || c < x0 || c >= x0 + sw) ==>
                    #[trigger] final(plane)[r * (stride as int) + c] == old(plane)[r * (stride as int) + c])
            && (forall|c: int| 0 <= c < sw ==> {
                crate::specs::part1_inverse_sequence(
                    crate::specs::fast_dwt_i32_col(old(plane)@, stride as nat, 0, lh as nat, x0 as int + c),
                    crate::specs::fast_dwt_i32_col(old(plane)@, stride as nat, lh as nat, hh as nat, x0 as int + c),
                    low_first,
                    irreversible,
                ) == Ok::<Seq<i64>, crate::DecodeError>(
                    #[trigger] crate::specs::fast_dwt_i32_col(final(plane)@, stride as nat, 0, (lh + hh) as nat, x0 as int + c)
                )
            })
        ),
))]
fn dwt_vertical_strip_i32(
    plane: &mut [i32],
    stride: usize,
    x0: usize,
    sw: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_w: usize,
    lh: usize,
    hh: usize,
    low_first: bool,
    irreversible: bool,
    strip_l: &mut [i32],
    strip_h: &mut [i32],
) -> bool {
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    let out_h = lh + hh;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((lh as nat) * (stride as nat) <= (out_h as nat) * (stride as nat)
            && (sw as nat) * (lh as nat) == (lh as nat) * (sw as nat)
            && (sw as nat) * (hh as nat) == (hh as nat) * (sw as nat)) by(nonlinear_arith)
            requires lh + hh == out_h;
    }
    if !gather_strip_rows(plane, stride, 0, x0, lh, sw, irreversible, K_LOW, strip_l) {
        return false;
    }
    if !gather_strip_rows(plane, stride, lh, x0, hh, sw, irreversible, K_HIGH, strip_h) {
        return false;
    }

    if irreversible {
        dwt_vertical_strip_lift_9_7(plane, stride, x0, sw, lh, hh, low_first, strip_l, strip_h);
    } else {
        dwt_vertical_strip_lift_5_3(plane, stride, x0, sw, lh, hh, low_first, strip_l, strip_h);
    }

    // Scatter strip_l and strip_h back into interleaved rows of plane[0..out_h, x0..x0+sw].
    scatter_strip_rows(plane, stride, x0, sw, lh, hh, low_first, strip_l, strip_h);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|c: int| 0 <= c < sw implies {
            crate::specs::part1_inverse_sequence(
                crate::specs::fast_dwt_i32_col(old(plane)@, stride as nat, 0, lh as nat, x0 as int + c),
                crate::specs::fast_dwt_i32_col(old(plane)@, stride as nat, lh as nat, hh as nat, x0 as int + c),
                low_first,
                irreversible,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                #[trigger] crate::specs::fast_dwt_i32_col(plane@, stride as nat, 0, out_h as nat, x0 as int + c)
            )
        } by {
            let x = x0 as int + c;
            let ocol = crate::specs::fast_dwt_i32_col(plane@, stride as nat, 0, out_h as nat, x);
            assert(ocol =~= crate::specs::fast_dwt_interleave_i32(
                strip_col(strip_l@, lh as nat, sw as nat, c),
                strip_col(strip_h@, hh as nat, sw as nat, c),
                low_first,
            ));
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        out_w >= 4 && out_h >= 4 && out_w <= stride,
        (out_h as nat) * (stride as nat) <= old(plane).len(),
        lw == out_w / 2 + out_w % 2 && lh == out_h / 2 + out_h % 2,
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < lw ==>
            -MAX_5_3_1D_INPUT <= #[trigger] old(plane)[row * (stride as int) + c] <= MAX_5_3_1D_INPUT,
    ensures
        final(plane).len() == old(plane).len(),
        forall|row: int, c: int|
            0 <= row && 0 <= c < stride && (row * (stride as int) + c) < old(plane).len()
                && (row >= out_h || c >= out_w) ==>
                #[trigger] final(plane)[row * (stride as int) + c] == old(plane)[row * (stride as int) + c],
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w ==> {
            let i = c / 2;
            let a = old(plane)[row * (stride as int) + i];
            let b = if i + 1 < lw { old(plane)[row * (stride as int) + i + 1] } else { a };
            #[trigger] final(plane)[(2 * row) * (stride as int) + c]
                == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                && -MAX_5_3_1D_INPUT <= final(plane)[(2 * row) * (stride as int) + c] <= MAX_5_3_1D_INPUT
        },
))]
#[inline]
fn dwt_zero_detail_5_3_pass1(
    plane: &mut [i32],
    stride: usize,
    lw: usize,
    lh: usize,
    out_w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_h: usize,
) {
    let mut rem = lh;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            rem <= lh,
            out_w >= 4 && out_h >= 4 && out_w <= stride,
            lw == out_w / 2 + out_w % 2 && lh == out_h / 2 + out_h % 2,
            (out_h as nat) * (stride as nat) <= plane.len(),
            plane.len() == old(plane).len(),
            forall|row: int, c: int| 0 <= row < lh && 0 <= c < lw ==>
                -MAX_5_3_1D_INPUT <= #[trigger] old(plane)[row * (stride as int) + c] <= MAX_5_3_1D_INPUT,
            forall|row: int, c: int| 0 <= row < rem && 0 <= c < lw ==>
                plane@[row * (stride as int) + c] == #[trigger] old(plane)[row * (stride as int) + c],
            forall|row: int, c: int|
                0 <= row && 0 <= c < stride && (row * (stride as int) + c) < plane.len()
                    && (row >= out_h || c >= out_w) ==>
                    plane@[row * (stride as int) + c] == #[trigger] old(plane)[row * (stride as int) + c],
            forall|row: int, c: int| rem <= row < lh && 0 <= c < out_w ==> {
                let i = c / 2;
                let a = old(plane)[row * (stride as int) + i];
                let b = if i + 1 < lw { old(plane)[row * (stride as int) + i + 1] } else { a };
                #[trigger] plane@[(2 * row) * (stride as int) + c]
                    == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                    && -MAX_5_3_1D_INPUT <= plane@[(2 * row) * (stride as int) + c] <= MAX_5_3_1D_INPUT
            },
        decreases rem,
    ))]
    while rem > 0 {
        let row = rem - 1;
        let dst_row = 2 * row;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(row * stride + lw <= (row + 1) * stride && (row + 1) * stride <= out_h * stride
                && dst_row * stride + out_w <= (dst_row + 1) * stride && (dst_row + 1) * stride <= out_h * stride) by(nonlinear_arith)
                requires row < lh, dst_row == 2 * row, dst_row < out_h, lw <= out_w, out_w <= stride;
            assert(plane@[row * (stride as int) + (lw as int - 1)] == old(plane)[row * (stride as int) + (lw as int - 1)]);
        }
        let mut right = plane[row * stride + lw - 1];
        let mut ci = lw;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ci <= lw,
                row == rem - 1 && dst_row == 2 * row && dst_row < out_h,
                out_w >= 4 && out_h >= 4 && out_w <= stride,
                lw == out_w / 2 + out_w % 2 && lh == out_h / 2 + out_h % 2,
                (out_h as nat) * (stride as nat) <= plane.len(),
                row * stride + lw <= plane.len() && dst_row * stride + out_w <= plane.len(),
                plane.len() == old(plane).len(),
                ci < lw ==> right == old(plane)[row * (stride as int) + ci],
                ci == lw ==> right == old(plane)[row * (stride as int) + lw - 1],
                forall|r2: int, c: int| 0 <= r2 < lh && 0 <= c < lw ==>
                    -MAX_5_3_1D_INPUT <= #[trigger] old(plane)[r2 * (stride as int) + c] <= MAX_5_3_1D_INPUT,
                forall|r2: int, c: int| 0 <= r2 < row && 0 <= c < lw ==>
                    plane@[r2 * (stride as int) + c] == #[trigger] old(plane)[r2 * (stride as int) + c],
                forall|c: int| 0 <= c < ci ==>
                    plane@[row * (stride as int) + c] == #[trigger] old(plane)[row * (stride as int) + c],
                forall|r2: int, c: int|
                    0 <= r2 && 0 <= c < stride && (r2 * (stride as int) + c) < plane.len()
                        && (r2 >= out_h || c >= out_w) ==>
                        plane@[r2 * (stride as int) + c] == #[trigger] old(plane)[r2 * (stride as int) + c],
                forall|r2: int, c: int| rem <= r2 < lh && 0 <= c < out_w ==> {
                    let i = c / 2;
                    let a = old(plane)[r2 * (stride as int) + i];
                    let b = if i + 1 < lw { old(plane)[r2 * (stride as int) + i + 1] } else { a };
                    #[trigger] plane@[(2 * r2) * (stride as int) + c]
                        == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                        && -MAX_5_3_1D_INPUT <= plane@[(2 * r2) * (stride as int) + c] <= MAX_5_3_1D_INPUT
                },
                forall|c: int| 2 * ci <= c < out_w ==> {
                    let i = c / 2;
                    let a = old(plane)[row * (stride as int) + i];
                    let b = if i + 1 < lw { old(plane)[row * (stride as int) + i + 1] } else { a };
                    #[trigger] plane@[dst_row * (stride as int) + c]
                        == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                        && -MAX_5_3_1D_INPUT <= plane@[dst_row * (stride as int) + c] <= MAX_5_3_1D_INPUT
                },
            decreases ci,
        ))]
        while ci > 0 {
            let idx = ci - 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(plane@[row * (stride as int) + idx as int] == old(plane)[row * (stride as int) + idx as int]);
            }
            let a = plane[row * stride + idx];
            let avg = (a + right) >> 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                let sum = (a as int + right as int) as i32;
                assert(-MAX_5_3_1D_INPUT <= (sum >> 1i32) <= MAX_5_3_1D_INPUT) by(bit_vector)
                    requires -268_435_456i32 <= sum <= 268_435_456i32;
                assert forall|r2: int, c: int| #![trigger old(plane)[r2 * (stride as int) + c]]
                    0 <= r2 < row && 0 <= c < lw implies
                    r2 * (stride as int) + c < dst_row * (stride as int) + 2 * (idx as int) by {
                    assert(r2 * (stride as int) + c < dst_row * (stride as int)) by(nonlinear_arith)
                        requires 0 <= r2 < row, dst_row == 2 * row, 0 <= c < lw, lw <= stride;
                }
                assert forall|c: int| #![trigger old(plane)[row * (stride as int) + c]]
                    0 <= c < idx as int implies
                    row * (stride as int) + c < dst_row * (stride as int) + 2 * (idx as int) by {
                    assert(row * (stride as int) + c < dst_row * (stride as int) + 2 * (idx as int)) by(nonlinear_arith)
                        requires dst_row == 2 * row, 0 <= c < idx as int, stride > 0;
                }
                assert forall|r2: int, c: int| #![trigger old(plane)[r2 * (stride as int) + c]]
                    0 <= r2 && 0 <= c < stride && (r2 * (stride as int) + c) < plane.len()
                        && (r2 >= out_h || c >= out_w) implies
                    r2 * (stride as int) + c != dst_row * (stride as int) + 2 * (idx as int)
                        && (2 * idx + 1 < out_w ==> r2 * (stride as int) + c != dst_row * (stride as int) + 2 * (idx as int) + 1) by {
                    crate::specs::rowwise_index(r2, c, stride as int);
                    crate::specs::rowwise_index(dst_row as int, 2 * (idx as int), stride as int);
                    if 2 * idx + 1 < out_w {
                        crate::specs::rowwise_index(dst_row as int, 2 * (idx as int) + 1, stride as int);
                    }
                }
                assert forall|r2: int, c: int| #![trigger plane@[(2 * r2) * (stride as int) + c]]
                    rem <= r2 < lh && 0 <= c < out_w implies
                    (2 * r2) * (stride as int) + c > dst_row * (stride as int) + 2 * (idx as int) + 1 by {
                    assert((2 * r2) * (stride as int) + c >= (dst_row as int + 2) * (stride as int)) by(nonlinear_arith)
                        requires r2 >= rem, dst_row == 2 * (rem - 1), c >= 0, stride > 0;
                    assert(dst_row * (stride as int) + 2 * (idx as int) + 1 <= (dst_row as int + 1) * (stride as int)
                        && (dst_row as int + 1) * (stride as int) < (dst_row as int + 2) * (stride as int)) by(nonlinear_arith)
                        requires 2 * (idx as int) < out_w, out_w <= stride, stride > 0;
                }
            }
            if 2 * idx + 1 < out_w {
                plane[dst_row * stride + 2 * idx + 1] = avg;
            }
            plane[dst_row * stride + 2 * idx] = a;
            right = a;
            ci = idx;
        }
        rem = row;
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        out_w >= 4 && out_h >= 4 && out_w <= stride,
        (out_h as nat) * (stride as nat) <= old(plane).len(),
        lh == out_h / 2 + out_h % 2,
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w ==>
            -MAX_5_3_1D_INPUT <= #[trigger] old(plane)[(2 * row) * (stride as int) + c] <= MAX_5_3_1D_INPUT,
    ensures
        final(plane).len() == old(plane).len(),
        forall|row: int, c: int|
            0 <= row && 0 <= c < stride && (row * (stride as int) + c) < old(plane).len()
                && (row >= out_h || c >= out_w) ==>
                #[trigger] final(plane)[row * (stride as int) + c] == old(plane)[row * (stride as int) + c],
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w ==>
            #[trigger] final(plane)[(2 * row) * (stride as int) + c] == old(plane)[(2 * row) * (stride as int) + c],
        forall|row: int, c: int| 0 <= row < out_h - lh && 0 <= c < out_w ==> {
            let a = old(plane)[(2 * row) * (stride as int) + c];
            let b = if 2 * row + 2 < out_h { old(plane)[(2 * row + 2) * (stride as int) + c] } else { a };
            #[trigger] final(plane)[(2 * row + 1) * (stride as int) + c] == (((a as int) + (b as int)) as i32) >> 1i32
        },
))]
#[inline]
fn dwt_zero_detail_5_3_pass2(
    plane: &mut [i32],
    stride: usize,
    lh: usize,
    out_w: usize,
    out_h: usize,
) {
    let hh = out_h - lh;
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= hh,
            out_w >= 4 && out_h >= 4 && out_w <= stride,
            lh == out_h / 2 + out_h % 2 && hh == out_h - lh,
            (out_h as nat) * (stride as nat) <= plane.len(),
            plane.len() == old(plane).len(),
            forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w ==>
                -MAX_5_3_1D_INPUT <= #[trigger] old(plane)[(2 * row) * (stride as int) + c] <= MAX_5_3_1D_INPUT,
            forall|row: int, c: int|
                0 <= row && 0 <= c < stride && (row * (stride as int) + c) < plane.len()
                    && (row >= out_h || c >= out_w) ==>
                    plane@[row * (stride as int) + c] == #[trigger] old(plane)[row * (stride as int) + c],
            forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w ==>
                plane@[(2 * row) * (stride as int) + c] == #[trigger] old(plane)[(2 * row) * (stride as int) + c],
            forall|row: int, c: int| 0 <= row < r && 0 <= c < out_w ==> {
                let a = old(plane)[(2 * row) * (stride as int) + c];
                let b = if 2 * row + 2 < out_h { old(plane)[(2 * row + 2) * (stride as int) + c] } else { a };
                #[trigger] plane@[(2 * row + 1) * (stride as int) + c] == (((a as int) + (b as int)) as i32) >> 1i32
            },
        decreases hh - r,
    ))]
    while r < hh {
        let top = 2 * r;
        let bot = if 2 * r + 2 < out_h { 2 * r + 2 } else { top };
        let dst = 2 * r + 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(top * stride + out_w <= out_h * stride
                && bot * stride + out_w <= out_h * stride
                && dst * stride + out_w <= out_h * stride) by(nonlinear_arith)
                requires top < out_h, bot < out_h, dst < out_h, out_w <= stride;
        }
        let mut c = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= out_w,
                r < hh && out_w >= 4 && out_h >= 4 && out_w <= stride,
                lh == out_h / 2 + out_h % 2 && hh == out_h - lh,
                top == 2 * r && dst == 2 * r + 1 && dst < out_h
                    && bot == if 2 * r + 2 < out_h { 2 * r + 2 } else { 2 * r },
                top * stride + out_w <= plane.len() && bot * stride + out_w <= plane.len() && dst * stride + out_w <= plane.len(),
                plane.len() == old(plane).len(),
                forall|row: int, col: int| 0 <= row < lh && 0 <= col < out_w ==>
                    -MAX_5_3_1D_INPUT <= #[trigger] old(plane)[(2 * row) * (stride as int) + col] <= MAX_5_3_1D_INPUT,
                forall|row: int, col: int|
                    0 <= row && 0 <= col < stride && (row * (stride as int) + col) < plane.len()
                        && (row >= out_h || col >= out_w) ==>
                        plane@[row * (stride as int) + col] == #[trigger] old(plane)[row * (stride as int) + col],
                forall|row: int, col: int| 0 <= row < lh && 0 <= col < out_w ==>
                    plane@[(2 * row) * (stride as int) + col] == #[trigger] old(plane)[(2 * row) * (stride as int) + col],
                forall|row: int, col: int| 0 <= row < r && 0 <= col < out_w ==> {
                    let a = old(plane)[(2 * row) * (stride as int) + col];
                    let b = if 2 * row + 2 < out_h { old(plane)[(2 * row + 2) * (stride as int) + col] } else { a };
                    #[trigger] plane@[(2 * row + 1) * (stride as int) + col] == (((a as int) + (b as int)) as i32) >> 1i32
                },
                forall|col: int| 0 <= col < c ==> {
                    let a = old(plane)[top * (stride as int) + col];
                    let b = old(plane)[bot * (stride as int) + col];
                    #[trigger] plane@[dst * (stride as int) + col] == (((a as int) + (b as int)) as i32) >> 1i32
                },
            decreases out_w - c,
        ))]
        while c < out_w {
            let a = plane[top * stride + c];
            let b = plane[bot * stride + c];
            #[cfg(verus_keep_ghost)]
            proof! {
                let top_r = r as int;
                let bot_r = if 2 * r + 2 < out_h { r as int + 1 } else { r as int };
                assert(0 <= top_r < lh && 0 <= bot_r < lh);
                assert(plane@[(2 * top_r) * (stride as int) + c as int] == old(plane)[(2 * top_r) * (stride as int) + c as int]
                    && plane@[(2 * bot_r) * (stride as int) + c as int] == old(plane)[(2 * bot_r) * (stride as int) + c as int]);
                assert forall|row: int, col: int| #![trigger old(plane)[row * (stride as int) + col]]
                    0 <= row && 0 <= col < stride && (row * (stride as int) + col) < plane.len()
                        && (row >= out_h || col >= out_w) implies
                    row * (stride as int) + col != (dst * stride + c) as int by {
                    crate::specs::rowwise_index(row, col, stride as int);
                    crate::specs::rowwise_index(dst as int, c as int, stride as int);
                }
                assert forall|row: int, col: int| #![trigger old(plane)[(2 * row) * (stride as int) + col]]
                    0 <= row < lh && 0 <= col < out_w implies
                    (2 * row) * (stride as int) + col != (dst * stride + c) as int by {
                    crate::specs::rowwise_index(2 * row, col, stride as int);
                    crate::specs::rowwise_index(dst as int, c as int, stride as int);
                }
                assert forall|row: int, col: int| #![trigger plane@[(2 * row + 1) * (stride as int) + col]]
                    0 <= row < r && 0 <= col < out_w implies
                    (2 * row + 1) * (stride as int) + col != (dst * stride + c) as int by {
                    crate::specs::rowwise_index(2 * row + 1, col, stride as int);
                    crate::specs::rowwise_index(dst as int, c as int, stride as int);
                }
            }
            plane[dst * stride + c] = (a + b) >> 1;
            c += 1;
        }
        r += 1;
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(25), verus_spec(result =>
    requires
        stride > 0,
        out_w >= 4 && out_h >= 4,
        out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        (out_h as nat) * (stride as nat) <= old(plane).len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        lw == out_w / 2 + out_w % 2,
        lh == out_h / 2 + out_h % 2,
        crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat),
        crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, lh as nat, lw as nat, (out_h - lh) as nat),
        crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, (out_h - lh) as nat),
    ensures
        final(plane).len() == old(plane).len(),
        result ==> (
            (forall|r: int, c: int|
                0 <= r && 0 <= c < stride && (r * (stride as int) + c) < old(plane).len()
                    && (r >= out_h || c >= out_w) ==>
                    #[trigger] final(plane)[r * (stride as int) + c] == old(plane)[r * (stride as int) + c])
            && ({
                let ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(old(plane)@, stride as nat, 0, 0, lw as nat, lh as nat));
                let hl_band = ((out_w - lw) as u32, lh as u32, crate::specs::fast_dwt_region(old(plane)@, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat));
                let lh_band = (lw as u32, (out_h - lh) as u32, crate::specs::fast_dwt_region(old(plane)@, stride as nat, 0, lh as nat, lw as nat, (out_h - lh) as nat));
                let hh_band = ((out_w - lw) as u32, (out_h - lh) as u32, crate::specs::fast_dwt_region(old(plane)@, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, (out_h - lh) as nat));
                let lv = (ll_band, hl_band, lh_band, hh_band, out_w as u32, out_h as u32, true, true);
                crate::specs::part1_level_rows_and_columns(lv, false, (out_w * out_h) as usize)
                    == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
                        (out_w as u32, out_h as u32, 0u8, crate::specs::fast_dwt_region(final(plane)@, stride as nat, 0, 0, out_w as nat, out_h as nat))
                    )
            })
        ),
))]
fn dwt_zero_detail_5_3_in_place_i32(
    plane: &mut [i32],
    stride: usize,
    lw: usize,
    lh: usize,
    out_w: usize,
    out_h: usize,
) -> bool {
    // Bound-check LL first so in-place writes never mutate plane on bailout.
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= lh,
            lw <= out_w && out_w <= stride,
            (out_h as nat) * (stride as nat) <= plane.len(),
            lh <= out_h,
            plane@ == old(plane)@,
            forall|row: int, c: int| 0 <= row < r && 0 <= c < lw ==>
                -MAX_5_3_1D_INPUT <= #[trigger] plane@[row * (stride as int) + c] <= MAX_5_3_1D_INPUT,
        decreases lh - r,
    ))]
    while r < lh {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r * stride + lw <= (r + 1) * stride && (r + 1) * stride <= out_h * stride) by(nonlinear_arith)
                requires r < lh, lh <= out_h, lw <= stride;
        }
        let mut c = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= lw,
                r * stride + lw <= plane.len(),
                plane@ == old(plane)@,
                forall|k: int| 0 <= k < c ==>
                    -MAX_5_3_1D_INPUT <= #[trigger] plane@[(r * stride) as int + k] <= MAX_5_3_1D_INPUT,
            decreases lw - c,
        ))]
        while c < lw {
            let v = plane[r * stride + c];
            #[allow(
                clippy::manual_range_contains,
                reason = "Direct comparisons keep Verus invariants simple."
            )]
            if v < -MAX_5_3_1D_INPUT || v > MAX_5_3_1D_INPUT {
                return false;
            }
            c += 1;
        }
        r += 1;
    }

    dwt_zero_detail_5_3_pass1(plane, stride, lw, lh, out_w, out_h);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost after_p1 = plane@;
    }
    dwt_zero_detail_5_3_pass2(plane, stride, lh, out_w, out_h);

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w implies
            #[trigger] plane@[(2 * row) * (stride as int) + c] == after_p1[(2 * row) * (stride as int) + c] by {
            let _ = after_p1[(2 * row) * (stride as int) + c];
        }
        assert forall|row: int, c: int| 0 <= row < out_h - lh && 0 <= c < out_w implies {
            let a = plane@[(2 * row) * (stride as int) + c];
            let b = if 2 * row + 2 < out_h { plane@[(2 * row + 2) * (stride as int) + c] } else { a };
            #[trigger] plane@[(2 * row + 1) * (stride as int) + c] == (((a as int) + (b as int)) as i32) >> 1i32
        } by {
            let _ = after_p1[(2 * row) * (stride as int) + c];
            if 2 * row + 2 < out_h {
                assert(row + 1 < lh && 2 * (row + 1) == 2 * row + 2);
                let _ = after_p1[(2 * (row + 1)) * (stride as int) + c];
            }
            let _ = plane@[(2 * row + 1) * (stride as int) + c];
        }
        dwt_zero_detail_5_3_post_proof(old(plane)@, plane@, stride, lw, lh, out_w, out_h);
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn i32_avg_matches_i64(a: i32, b: i32)
    requires
        -MAX_5_3_1D_INPUT <= a <= MAX_5_3_1D_INPUT,
        -MAX_5_3_1D_INPUT <= b <= MAX_5_3_1D_INPUT,
    ensures
        ((((a as int) + (b as int)) as i32) >> 1i32) as i64 == (((a as i64) + (b as i64)) as i64) >> 1i64,
{
    assert(((((a as int) + (b as int)) as i32) >> 1i32) as i64 == (((a as i64) + (b as i64)) as i64) >> 1i64) by(bit_vector)
        requires -134_217_728i32 <= a <= 134_217_728i32, -134_217_728i32 <= b <= 134_217_728i32;
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn dwt_zero_detail_5_3_horiz_low_proof(
    orig: Seq<i32>,
    final_plane: Seq<i32>,
    stride: usize,
    lw: usize,
    lh: usize,
    out_w: usize,
    out_h: usize,
    low_rows: Seq<i64>,
)
    requires
        stride > 0,
        out_w >= 4 && out_h >= 4 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        (out_h as nat) * (stride as nat) <= orig.len(),
        final_plane.len() == orig.len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        lw == out_w / 2 + out_w % 2 && lh == out_h / 2 + out_h % 2,
        low_rows == Seq::new((out_w * lh) as nat, |idx: int| {
            let row = idx / (out_w as int);
            let col = idx % (out_w as int);
            final_plane[(2 * row) * (stride as int) + col] as i64
        }),
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < lw ==>
            -MAX_5_3_1D_INPUT <= #[trigger] orig[row * (stride as int) + c] <= MAX_5_3_1D_INPUT,
        crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat),
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w ==> {
            let i = c / 2;
            let a = orig[row * (stride as int) + i];
            let b = if i + 1 < lw { orig[row * (stride as int) + i + 1] } else { a };
            #[trigger] final_plane[(2 * row) * (stride as int) + c]
                == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
        },
    ensures ({
        let ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, lw as nat, lh as nat));
        let hl_band = ((out_w - lw) as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat));
        crate::specs::part1_transform_area(out_w as u32, lh as u32) == Ok((out_w * lh) as usize)
            && crate::specs::part1_horizontal_prefix(ll_band, hl_band, true, false, lh as nat) == Ok::<Seq<i64>, crate::DecodeError>(low_rows)
    }),
{
    let hw: nat = (out_w - lw) as nat;
    assert(lh <= out_h && lw <= out_w && hw <= out_w as nat);
    let ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, lw as nat, lh as nat));
    let hl_band = (hw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, 0, hw, lh as nat));
    assert((out_w as nat) * (lh as nat) <= (out_w as nat) * (out_h as nat)) by(nonlinear_arith)
        requires lh <= out_h;
    assert(crate::specs::part1_transform_area(out_w as u32, lh as u32) == Ok((out_w * lh) as usize));
    assert forall|row: int| 0 <= row < lh implies {
        let lr = ll_band.2.subrange(row * (lw as int), (row + 1) * (lw as int));
        let hr = hl_band.2.subrange(row * (hw as int), (row + 1) * (hw as int));
        crate::specs::part1_inverse_sequence(lr, hr, true, false)
            == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] low_rows.subrange(row * (out_w as int), (row + 1) * (out_w as int)))
    } by {
        assert((row + 1) * (lw as int) == row * (lw as int) + (lw as int)
            && (row + 1) * (lw as int) <= (lw as int) * (lh as int)
            && (row + 1) * (hw as int) == row * (hw as int) + (hw as int)
            && (row + 1) * (hw as int) <= (hw as int) * (lh as int)
            && (row + 1) * (out_w as int) == row * (out_w as int) + (out_w as int)
            && (row + 1) * (out_w as int) <= (out_w as int) * (lh as int)) by(nonlinear_arith)
            requires 0 <= row < lh;
        let l32 = Seq::new(lw as nat, |c: int| orig[row * (stride as int) + c]);
        let lr = ll_band.2.subrange(row * (lw as int), (row + 1) * (lw as int));
        let hr = hl_band.2.subrange(row * (hw as int), (row + 1) * (hw as int));
        assert(lr =~= l32.map_values(|v: i32| v as i64)) by {
            assert forall|c: int| 0 <= c < lw implies lr[c] == l32[c] as i64 by {
                assert(0 <= row * (lw as int) + c < (lw as int) * (lh as int)) by(nonlinear_arith)
                    requires 0 <= row < lh, 0 <= c < lw;
                crate::specs::rowwise_index(row, c, lw as int);
                assert(lr[c] == ll_band.2[row * (lw as int) + c]);
            }
        }
        assert(hr =~= Seq::new(hw, |_i: int| 0i64)) by {
            assert forall|c: int| 0 <= c < hw implies hr[c] == 0i64 by {
                assert(0 <= row * (hw as int) + c < (hw as int) * (lh as int)) by(nonlinear_arith)
                    requires 0 <= row < lh, 0 <= c < hw;
                crate::specs::rowwise_index(row, c, hw as int);
                assert(hr[c] == hl_band.2[row * (hw as int) + c]);
                assert(orig[(0 + row) * (stride as int) + (lw as int + c)] == 0i32);
            }
        }
        crate::specs::fast_dwt_5_3_zero_detail_1d(l32, out_w as nat);
        assert(low_rows.subrange(row * (out_w as int), (row + 1) * (out_w as int))
            =~= crate::specs::part1_inverse_five_three(lr, hr, true).get_Ok_0()) by {
            assert forall|c: int| 0 <= c < out_w implies
                low_rows.subrange(row * (out_w as int), (row + 1) * (out_w as int))[c]
                    == crate::specs::part1_inverse_five_three(lr, hr, true).get_Ok_0()[c] by {
                assert(0 <= row * (out_w as int) + c < (out_w as int) * (lh as int)) by(nonlinear_arith)
                    requires 0 <= row < lh, 0 <= c < out_w;
                crate::specs::rowwise_index(row, c, out_w as int);
                let _ = final_plane[(2 * row) * (stride as int) + c];
                if c % 2 != 0 {
                    let i = c / 2;
                    assert(0 <= i < lw);
                    let _ = orig[row * (stride as int) + i];
                    if i + 1 < lw {
                        let _ = orig[row * (stride as int) + (i + 1)];
                    }
                    let a = orig[row * (stride as int) + i];
                    let b = if i + 1 < lw { orig[row * (stride as int) + i + 1] } else { a };
                    i32_avg_matches_i64(a, b);
                }
            }
        }
    }
    crate::specs::fast_dwt_horizontal_prefix_from_rows(ll_band, hl_band, true, false, low_rows, lh as nat);
    assert((lh as int) * (out_w as int) == (out_w as int) * (lh as int)) by(nonlinear_arith);
    assert(low_rows.subrange(0, (lh as int) * (out_w as int)) =~= low_rows);
    assert(crate::specs::part1_horizontal_prefix(ll_band, hl_band, true, false, lh as nat) == Ok::<Seq<i64>, crate::DecodeError>(low_rows));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn dwt_zero_detail_5_3_horiz_high_proof(
    orig: Seq<i32>,
    stride: usize,
    lw: usize,
    lh: usize,
    out_w: usize,
    out_h: usize,
    high_rows: Seq<i64>,
)
    requires
        stride > 0,
        out_w >= 4 && out_h >= 4 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        (out_h as nat) * (stride as nat) <= orig.len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        lw == out_w / 2 + out_w % 2 && lh == out_h / 2 + out_h % 2,
        high_rows == Seq::new((out_w * (out_h - lh)) as nat, |_i: int| 0i64),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, lh as nat, lw as nat, (out_h - lh) as nat),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, (out_h - lh) as nat),
    ensures ({
        let hh = out_h - lh;
        let lh_band = (lw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, lh as nat, lw as nat, hh as nat));
        let hh_band = ((out_w - lw) as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, hh as nat));
        crate::specs::part1_transform_area(out_w as u32, hh as u32) == Ok((out_w * hh) as usize)
            && crate::specs::part1_horizontal_prefix(lh_band, hh_band, true, false, hh as nat) == Ok::<Seq<i64>, crate::DecodeError>(high_rows)
    }),
{
    let hh: nat = (out_h - lh) as nat;
    let hw: nat = (out_w - lw) as nat;
    assert(lh <= out_h && hh <= out_h as nat && lw <= out_w && hw <= out_w as nat);
    let lh_band = (lw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, lh as nat, lw as nat, hh));
    let hh_band = (hw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, lh as nat, hw, hh));
    assert((out_w as nat) * hh <= (out_w as nat) * (out_h as nat)) by(nonlinear_arith)
        requires hh <= out_h as nat;
    assert(crate::specs::part1_transform_area(out_w as u32, hh as u32) == Ok((out_w * hh) as usize));
    assert forall|row: int| 0 <= row < hh implies {
        let lr = lh_band.2.subrange(row * (lw as int), (row + 1) * (lw as int));
        let hr = hh_band.2.subrange(row * (hw as int), (row + 1) * (hw as int));
        crate::specs::part1_inverse_sequence(lr, hr, true, false)
            == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] high_rows.subrange(row * (out_w as int), (row + 1) * (out_w as int)))
    } by {
        assert((row + 1) * (lw as int) == row * (lw as int) + (lw as int)
            && (row + 1) * (lw as int) <= (lw as int) * (hh as int)
            && (row + 1) * (hw as int) == row * (hw as int) + (hw as int)
            && (row + 1) * (hw as int) <= (hw as int) * (hh as int)
            && (row + 1) * (out_w as int) == row * (out_w as int) + (out_w as int)
            && (row + 1) * (out_w as int) <= (out_w as int) * (hh as int)) by(nonlinear_arith)
            requires 0 <= row < hh;
        let l32 = Seq::new(lw as nat, |_i: int| 0i32);
        let h32 = Seq::new(hw, |_i: int| 0i32);
        let lr = lh_band.2.subrange(row * (lw as int), (row + 1) * (lw as int));
        let hr = hh_band.2.subrange(row * (hw as int), (row + 1) * (hw as int));
        assert(lr =~= l32.map_values(|v: i32| v as i64)) by {
            assert forall|c: int| 0 <= c < lw implies lr[c] == 0i64 by {
                assert(0 <= row * (lw as int) + c < (lw as int) * (hh as int)) by(nonlinear_arith)
                    requires 0 <= row < hh, 0 <= c < lw;
                crate::specs::rowwise_index(row, c, lw as int);
                assert(lr[c] == lh_band.2[row * (lw as int) + c]);
                assert(orig[(lh as int + row) * (stride as int) + (0int + c)] == 0i32);
            }
        }
        assert(hr =~= h32.map_values(|v: i32| v as i64)) by {
            assert forall|c: int| 0 <= c < hw implies hr[c] == 0i64 by {
                assert(0 <= row * (hw as int) + c < (hw as int) * (hh as int)) by(nonlinear_arith)
                    requires 0 <= row < hh, 0 <= c < hw;
                crate::specs::rowwise_index(row, c, hw as int);
                assert(hr[c] == hh_band.2[row * (hw as int) + c]);
                assert(orig[(lh as int + row) * (stride as int) + (lw as int + c)] == 0i32);
            }
        }
        crate::specs::fast_dwt_zero_1d(l32, h32, true, false);
        assert(high_rows.subrange(row * (out_w as int), (row + 1) * (out_w as int)) =~= Seq::new(out_w as nat, |_i: int| 0i64));
    }
    crate::specs::fast_dwt_horizontal_prefix_from_rows(lh_band, hh_band, true, false, high_rows, hh);
    assert((hh as int) * (out_w as int) == (out_w as int) * (hh as int)) by(nonlinear_arith);
    assert(high_rows.subrange(0, (hh as int) * (out_w as int)) =~= high_rows);
    assert(crate::specs::part1_horizontal_prefix(lh_band, hh_band, true, false, hh) == Ok::<Seq<i64>, crate::DecodeError>(high_rows));
}

#[verifier::spinoff_prover]
proof fn dwt_zero_detail_5_3_horiz_proof(
    orig: Seq<i32>,
    final_plane: Seq<i32>,
    stride: usize,
    lw: usize,
    lh: usize,
    out_w: usize,
    out_h: usize,
    low_rows: Seq<i64>,
    high_rows: Seq<i64>,
)
    requires
        stride > 0,
        out_w >= 4 && out_h >= 4 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        (out_h as nat) * (stride as nat) <= orig.len(),
        final_plane.len() == orig.len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        lw == out_w / 2 + out_w % 2 && lh == out_h / 2 + out_h % 2,
        low_rows == Seq::new((out_w * lh) as nat, |idx: int| {
            let row = idx / (out_w as int);
            let col = idx % (out_w as int);
            final_plane[(2 * row) * (stride as int) + col] as i64
        }),
        high_rows == Seq::new((out_w * (out_h - lh)) as nat, |_i: int| 0i64),
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < lw ==>
            -MAX_5_3_1D_INPUT <= #[trigger] orig[row * (stride as int) + c] <= MAX_5_3_1D_INPUT,
        crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, lh as nat, lw as nat, (out_h - lh) as nat),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, (out_h - lh) as nat),
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w ==> {
            let i = c / 2;
            let a = orig[row * (stride as int) + i];
            let b = if i + 1 < lw { orig[row * (stride as int) + i + 1] } else { a };
            #[trigger] final_plane[(2 * row) * (stride as int) + c]
                == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
        },
    ensures ({
        let hh = out_h - lh;
        let ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, lw as nat, lh as nat));
        let hl_band = ((out_w - lw) as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat));
        let lh_band = (lw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, lh as nat, lw as nat, hh as nat));
        let hh_band = ((out_w - lw) as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, hh as nat));
        crate::specs::part1_transform_area(out_w as u32, lh as u32) == Ok((out_w * lh) as usize)
            && crate::specs::part1_transform_area(out_w as u32, hh as u32) == Ok((out_w * hh) as usize)
            && crate::specs::part1_horizontal_prefix(ll_band, hl_band, true, false, lh as nat) == Ok::<Seq<i64>, crate::DecodeError>(low_rows)
            && crate::specs::part1_horizontal_prefix(lh_band, hh_band, true, false, hh as nat) == Ok::<Seq<i64>, crate::DecodeError>(high_rows)
    }),
{
    dwt_zero_detail_5_3_horiz_low_proof(orig, final_plane, stride, lw, lh, out_w, out_h, low_rows);
    dwt_zero_detail_5_3_horiz_high_proof(orig, stride, lw, lh, out_w, out_h, high_rows);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn dwt_zero_detail_5_3_post_proof(
    orig: Seq<i32>,
    final_plane: Seq<i32>,
    stride: usize,
    lw: usize,
    lh: usize,
    out_w: usize,
    out_h: usize,
)
    requires
        stride > 0,
        out_w >= 4 && out_h >= 4 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        (out_h as nat) * (stride as nat) <= orig.len(),
        final_plane.len() == orig.len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        lw == out_w / 2 + out_w % 2 && lh == out_h / 2 + out_h % 2,
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < lw ==>
            -MAX_5_3_1D_INPUT <= #[trigger] orig[row * (stride as int) + c] <= MAX_5_3_1D_INPUT,
        crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, lh as nat, lw as nat, (out_h - lh) as nat),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, (out_h - lh) as nat),
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w ==> {
            let i = c / 2;
            let a = orig[row * (stride as int) + i];
            let b = if i + 1 < lw { orig[row * (stride as int) + i + 1] } else { a };
            #[trigger] final_plane[(2 * row) * (stride as int) + c]
                == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
        },
        forall|row: int, c: int| 0 <= row < lh && 0 <= c < out_w ==>
            -MAX_5_3_1D_INPUT <= #[trigger] final_plane[(2 * row) * (stride as int) + c] <= MAX_5_3_1D_INPUT,
        forall|row: int, c: int| 0 <= row < (out_h - lh) && 0 <= c < out_w ==> {
            let a = final_plane[(2 * row) * (stride as int) + c];
            let b = if 2 * row + 2 < out_h { final_plane[(2 * row + 2) * (stride as int) + c] } else { a };
            #[trigger] final_plane[(2 * row + 1) * (stride as int) + c] == (((a as int) + (b as int)) as i32) >> 1i32
        },
    ensures ({
        let ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, lw as nat, lh as nat));
        let hl_band = ((out_w - lw) as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat));
        let lh_band = (lw as u32, (out_h - lh) as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, lh as nat, lw as nat, (out_h - lh) as nat));
        let hh_band = ((out_w - lw) as u32, (out_h - lh) as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, (out_h - lh) as nat));
        let lv = (ll_band, hl_band, lh_band, hh_band, out_w as u32, out_h as u32, true, true);
        crate::specs::part1_level_rows_and_columns(lv, false, (out_w * out_h) as usize)
            == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
                (out_w as u32, out_h as u32, 0u8, crate::specs::fast_dwt_region(final_plane, stride as nat, 0, 0, out_w as nat, out_h as nat))
            )
    }),
{
    let hh = out_h - lh;
    let out_reg = crate::specs::fast_dwt_region(final_plane, stride as nat, 0, 0, out_w as nat, out_h as nat);
    let low_rows = Seq::new((out_w * lh) as nat, |idx: int| {
        let row = idx / (out_w as int);
        let col = idx % (out_w as int);
        final_plane[(2 * row) * (stride as int) + col] as i64
    });
    let high_rows = Seq::new((out_w * hh) as nat, |_i: int| 0i64);
    dwt_zero_detail_5_3_horiz_proof(orig, final_plane, stride, lw, lh, out_w, out_h, low_rows, high_rows);
    assert forall|x: int| 0 <= x < out_w implies {
        crate::specs::part1_inverse_sequence(
            crate::specs::fast_dwt_col_seq(low_rows, out_w as nat, lh as nat, x),
            crate::specs::fast_dwt_col_seq(high_rows, out_w as nat, hh as nat, x),
            true,
            false,
        ) == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] crate::specs::fast_dwt_col_seq(out_reg, out_w as nat, out_h as nat, x))
    } by {
        let l32 = Seq::new(lh as nat, |row: int| final_plane[(2 * row) * (stride as int) + x]);
        let lcol = crate::specs::fast_dwt_col_seq(low_rows, out_w as nat, lh as nat, x);
        let hcol = crate::specs::fast_dwt_col_seq(high_rows, out_w as nat, hh as nat, x);
        let ocol = crate::specs::fast_dwt_col_seq(out_reg, out_w as nat, out_h as nat, x);
        assert(lcol =~= l32.map_values(|v: i32| v as i64)) by {
            assert forall|row: int| 0 <= row < lh implies lcol[row] == l32[row] as i64 by {
                assert(0 <= row * (out_w as int) + x < (out_w * lh) as int) by(nonlinear_arith)
                    requires 0 <= row < lh, 0 <= x < out_w;
                crate::specs::rowwise_index(row, x, out_w as int);
            }
        }
        assert(hcol =~= Seq::new(hh as nat, |_i: int| 0i64)) by {
            assert forall|row: int| 0 <= row < hh implies hcol[row] == 0i64 by {
                assert(0 <= row * (out_w as int) + x < (out_w * hh) as int) by(nonlinear_arith)
                    requires 0 <= row < hh, 0 <= x < out_w;
            }
        }
        crate::specs::fast_dwt_5_3_zero_detail_1d(l32, out_h as nat);
        assert(ocol =~= crate::specs::part1_inverse_five_three(lcol, hcol, true).get_Ok_0()) by {
            assert forall|row: int| 0 <= row < out_h implies
                ocol[row] == crate::specs::part1_inverse_five_three(lcol, hcol, true).get_Ok_0()[row] by {
                assert(0 <= row * (out_w as int) + x < (out_w * out_h) as int) by(nonlinear_arith)
                    requires 0 <= row < out_h, 0 <= x < out_w;
                crate::specs::rowwise_index(row, x, out_w as int);
                if row % 2 == 1 {
                    let r = row / 2;
                    assert(2 * r + 1 == row && 0 <= r < hh);
                    let _ = final_plane[(2 * r + 1) * (stride as int) + x];
                    let _ = final_plane[(2 * r) * (stride as int) + x];
                    if 2 * r + 2 < out_h {
                        assert(r + 1 < lh && 2 * (r + 1) == 2 * r + 2);
                        let _ = final_plane[(2 * (r + 1)) * (stride as int) + x];
                    }
                    let a = final_plane[(2 * r) * (stride as int) + x];
                    let b = if 2 * r + 2 < out_h { final_plane[(2 * r + 2) * (stride as int) + x] } else { a };
                    i32_avg_matches_i64(a, b);
                }
            }
        }
    }
    crate::specs::fast_dwt_vertical_prefix_from_columns(
        (out_w as u32, lh as u32, low_rows),
        (out_w as u32, hh as u32, high_rows),
        out_h as u32,
        true,
        false,
        out_reg,
        out_w as nat,
    );
    let vres = crate::specs::part1_vertical_prefix(
        (out_w as u32, lh as u32, low_rows),
        (out_w as u32, hh as u32, high_rows),
        out_h as u32,
        true,
        false,
        (out_w * out_h) as usize,
        out_w as nat,
    );
    assert(vres.is_ok() && vres.get_Ok_0() =~= out_reg);
}
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(60), verus_spec(result =>
    requires
        stride > 0,
        out_w > 0 && out_h > 0 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        lw + hw == out_w && lh + hh == out_h,
        lw == crate::specs::part1_low_count(out_w as u32, low_pass_first_x) as nat,
        (out_h as nat) * (stride as nat) <= old(plane).len(),
        !top_nz ==> (crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, 0, lw as nat, lh as nat)
            && crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, 0, hw as nat, lh as nat)),
        !bot_nz ==> (crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, lh as nat, lw as nat, hh as nat)
            && crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat)),
    ensures
        final(plane).len() == old(plane).len(),
        result ==> (
            (forall|row: int, c: int|
                0 <= row && 0 <= c < stride && (row * (stride as int) + c) < old(plane).len()
                    && (row >= out_h || c >= out_w) ==>
                    #[trigger] final(plane)[row * (stride as int) + c] == old(plane)[row * (stride as int) + c])
            && (forall|row: int| 0 <= row < out_h ==> {
                crate::specs::part1_inverse_sequence(
                    #[trigger] crate::specs::fast_dwt_i32_row(old(plane)@, stride as nat, 0, lw as nat, row),
                    crate::specs::fast_dwt_i32_row(old(plane)@, stride as nat, lw as nat, hw as nat, row),
                    low_pass_first_x,
                    irreversible,
                ) == Ok::<Seq<i64>, crate::DecodeError>(
                    crate::specs::fast_dwt_i32_row(final(plane)@, stride as nat, 0, out_w as nat, row)
                )
            })
        ),
))]
fn dwt_horizontal_rows_i32(
    plane: &mut [i32],
    stride: usize,
    lw: usize,
    hw: usize,
    lh: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] hh: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_w: usize,
    out_h: usize,
    low_pass_first_x: bool,
    irreversible: bool,
    top_nz: bool,
    bot_nz: bool,
    scratch: &mut FastDwtScratch,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost orig = plane@;
    }
    if !ensure_i32_len(&mut scratch.l_buf, lw) || !ensure_i32_len(&mut scratch.h_buf, hw) {
        return false;
    }
    let mut y = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            y <= out_h,
            out_w > 0 && out_h > 0 && out_w <= stride && out_w <= u32::MAX,
            lw + hw == out_w && lh + hh == out_h,
            lw == crate::specs::part1_low_count(out_w as u32, low_pass_first_x) as nat,
            (out_h as nat) * (stride as nat) <= plane.len(),
            plane.len() == orig.len() && orig.len() == old(plane).len(),
            scratch.l_buf.len() == lw && scratch.h_buf.len() == hw,
            !top_nz ==> (crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, 0, lw as nat, lh as nat)
                && crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, 0, hw as nat, lh as nat)),
            !bot_nz ==> (crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, lh as nat, lw as nat, hh as nat)
                && crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat)),
            forall|row: int, c: int|
                0 <= row && 0 <= c < stride && (row * (stride as int) + c) < plane.len()
                    && (row >= y || c >= out_w) ==>
                    plane@[row * (stride as int) + c] == #[trigger] orig[row * (stride as int) + c],
            forall|row: int| 0 <= row < y ==> {
                crate::specs::part1_inverse_sequence(
                    #[trigger] crate::specs::fast_dwt_i32_row(orig, stride as nat, 0, lw as nat, row),
                    crate::specs::fast_dwt_i32_row(orig, stride as nat, lw as nat, hw as nat, row),
                    low_pass_first_x,
                    irreversible,
                ) == Ok::<Seq<i64>, crate::DecodeError>(
                    crate::specs::fast_dwt_i32_row(plane@, stride as nat, 0, out_w as nat, row)
                )
            },
        decreases out_h - y,
    ))]
    while y < out_h {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(y * stride + out_w <= (y + 1) * stride && (y + 1) * stride <= out_h * stride) by(nonlinear_arith)
                requires y < out_h, out_w <= stride;
        }
        let row_active = if y < lh { top_nz } else { bot_nz };
        if row_active {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before_y = plane@;
            }
            if !dwt_row_i32(
                plane,
                y * stride,
                lw,
                hw,
                low_pass_first_x,
                irreversible,
                &mut scratch.l_buf,
                &mut scratch.h_buf,
            ) {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let l_sub = before_y.subrange((y * stride) as int, (y * stride + lw) as int).map_values(|v: i32| v as i64);
                let l_exp = crate::specs::fast_dwt_i32_row(orig, stride as nat, 0, lw as nat, y as int);
                assert(l_sub =~= l_exp) by {
                    assert forall|c: int| 0 <= c < lw implies l_sub[c] == l_exp[c] by {
                        assert((y as int) * (stride as int) + c < (out_h as int) * (stride as int)) by(nonlinear_arith)
                            requires y < out_h, 0 <= c < lw, lw <= out_w, out_w <= stride;
                        let _ = orig[(y as int) * (stride as int) + c];
                        assert(l_sub[c] == before_y[(y as int) * (stride as int) + c] as i64);
                        assert(l_exp[c] == orig[(y as int) * (stride as int) + c] as i64);
                    }
                }
                let h_sub = before_y.subrange((y * stride + lw) as int, (y * stride + out_w) as int).map_values(|v: i32| v as i64);
                let h_exp = crate::specs::fast_dwt_i32_row(orig, stride as nat, lw as nat, hw as nat, y as int);
                assert(h_sub =~= h_exp) by {
                    assert forall|c: int| 0 <= c < hw implies h_sub[c] == h_exp[c] by {
                        assert((y as int) * (stride as int) + (lw as int + c) < (out_h as int) * (stride as int)) by(nonlinear_arith)
                            requires y < out_h, 0 <= c < hw, lw + hw == out_w, out_w <= stride;
                        let _ = orig[(y as int) * (stride as int) + (lw as int + c)];
                        assert(h_sub[c] == before_y[(y as int) * (stride as int) + (lw as int + c)] as i64);
                        assert(h_exp[c] == orig[(y as int) * (stride as int) + (lw as int + c)] as i64);
                    }
                }
                assert(crate::specs::fast_dwt_i32_row(plane@, stride as nat, 0, out_w as nat, y as int)
                    =~= plane@.subrange((y * stride) as int, (y * stride + out_w) as int).map_values(|v: i32| v as i64));
                assert forall|row: int, c: int|
                    0 <= row && 0 <= c < stride && (row * (stride as int) + c) < plane.len()
                        && (row >= y + 1 || c >= out_w) implies
                    plane@[row * (stride as int) + c] == #[trigger] orig[row * (stride as int) + c] by {
                    if row >= y + 1 {
                        assert(row * (stride as int) + c >= (y * stride + out_w) as int) by(nonlinear_arith)
                            requires row >= y + 1, c >= 0, out_w <= stride;
                    } else if row < y {
                        assert(row * (stride as int) + c < (y * stride) as int) by(nonlinear_arith)
                            requires 0 <= row < y, 0 <= c < stride;
                    } else {
                        assert(row == y as int && c >= out_w);
                    }
                    assert(plane@[row * (stride as int) + c] == before_y[row * (stride as int) + c]);
                }
                assert forall|row: int| 0 <= row < y as int implies
                    crate::specs::fast_dwt_i32_row(plane@, stride as nat, 0, out_w as nat, row)
                        == crate::specs::fast_dwt_i32_row(before_y, stride as nat, 0, out_w as nat, row) by {
                    assert(row * (stride as int) + (out_w as int) <= (y * stride) as int
                        && (y * stride) as int <= before_y.len()) by(nonlinear_arith)
                        requires 0 <= row < y, out_w <= stride, (y * stride + out_w) <= before_y.len();
                    let r1 = crate::specs::fast_dwt_i32_row(plane@, stride as nat, 0, out_w as nat, row);
                    let r2 = crate::specs::fast_dwt_i32_row(before_y, stride as nat, 0, out_w as nat, row);
                    assert(r1 =~= r2) by {
                        assert forall|c: int| 0 <= c < out_w implies r1[c] == r2[c] by {
                            let k = row * (stride as int) + c;
                            assert(0 <= k < (y * stride) as int && k < before_y.len());
                            let _ = plane@[k];
                            assert(plane@[k] == before_y[k]);
                        }
                    }
                }
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let l32 = orig.subrange((y * stride) as int, (y * stride + lw) as int);
                let h32 = orig.subrange((y * stride + lw) as int, (y * stride + out_w) as int);
                assert forall|c: int| 0 <= c < lw implies #[trigger] l32[c] == 0i32 by {
                    if y < lh {
                        assert(orig[(0int + y as int) * (stride as int) + (0int + c)] == 0i32);
                    } else {
                        assert(orig[(lh as int + (y as int - lh as int)) * (stride as int) + (0int + c)] == 0i32);
                    }
                }
                assert forall|c: int| 0 <= c < hw implies #[trigger] h32[c] == 0i32 by {
                    if y < lh {
                        assert(orig[(0int + y as int) * (stride as int) + (lw as int + c)] == 0i32);
                    } else {
                        assert(orig[(lh as int + (y as int - lh as int)) * (stride as int) + (lw as int + c)] == 0i32);
                    }
                }
                crate::specs::fast_dwt_zero_1d(l32, h32, low_pass_first_x, irreversible);
                let o_row = plane@.subrange((y * stride) as int, (y * stride + out_w) as int).map_values(|v: i32| v as i64);
                assert(o_row =~= Seq::new(out_w as nat, |_i: int| 0i64)) by {
                    assert forall|c: int| 0 <= c < out_w implies o_row[c] == 0i64 by {
                        assert((y * stride) as int + c < (out_h * stride) as int) by(nonlinear_arith)
                            requires y < out_h, 0 <= c < out_w, out_w <= stride;
                        let _ = orig[(y * stride) as int + c];
                        if c < lw {
                            assert(l32[c] == 0i32);
                        } else {
                            assert(h32[c - lw as int] == 0i32);
                        }
                    }
                }
            }
        }
        y += 1;
    }
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride > 0,
        out_w > 0 && out_h >= 2 && out_w <= stride && out_h <= u32::MAX,
        lh + hh == out_h,
        lh == crate::specs::part1_low_count(out_h as u32, low_pass_first_y) as nat,
        (out_h as nat) * (stride as nat) <= old(plane).len(),
    ensures
        final(plane).len() == old(plane).len(),
        result ==> (
            (forall|r: int, c: int|
                0 <= r && 0 <= c < stride && (r * (stride as int) + c) < old(plane).len()
                    && (r >= out_h || c >= out_w) ==>
                    #[trigger] final(plane)[r * (stride as int) + c] == old(plane)[r * (stride as int) + c])
            && (forall|x: int| 0 <= x < out_w ==> {
                crate::specs::part1_inverse_sequence(
                    #[trigger] crate::specs::fast_dwt_i32_col(old(plane)@, stride as nat, 0, lh as nat, x),
                    crate::specs::fast_dwt_i32_col(old(plane)@, stride as nat, lh as nat, hh as nat, x),
                    low_pass_first_y,
                    irreversible,
                ) == Ok::<Seq<i64>, crate::DecodeError>(
                    crate::specs::fast_dwt_i32_col(final(plane)@, stride as nat, 0, out_h as nat, x)
                )
            })
        ),
))]
fn dwt_vertical_strips_i32(
    plane: &mut [i32],
    stride: usize,
    out_w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_h: usize,
    lh: usize,
    hh: usize,
    low_pass_first_y: bool,
    irreversible: bool,
    scratch: &mut FastDwtScratch,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost after_h = plane@;
    }
    let max_sw = if out_w < STRIP_WIDTH {
        out_w
    } else {
        STRIP_WIDTH
    };
    let Some(sl_cap) = lh.checked_mul(max_sw) else {
        return false;
    };
    let Some(sh_cap) = hh.checked_mul(max_sw) else {
        return false;
    };
    if !ensure_i32_len(&mut scratch.strip_l, sl_cap)
        || !ensure_i32_len(&mut scratch.strip_h, sh_cap)
    {
        return false;
    }
    let mut x0 = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            x0 <= out_w,
            out_w > 0 && out_h >= 2 && out_w <= stride && out_h <= u32::MAX,
            lh + hh == out_h,
            lh == crate::specs::part1_low_count(out_h as u32, low_pass_first_y) as nat,
            (out_h as nat) * (stride as nat) <= plane.len(),
            plane.len() == after_h.len() && after_h.len() == old(plane).len(),
            max_sw == if out_w < STRIP_WIDTH { out_w } else { STRIP_WIDTH },
            lh * max_sw <= usize::MAX && hh * max_sw <= usize::MAX,
            forall|r: int, c: int|
                0 <= r && 0 <= c < stride && (r * (stride as int) + c) < plane.len()
                    && (r >= out_h || c >= x0) ==>
                    plane@[r * (stride as int) + c] == #[trigger] after_h[r * (stride as int) + c],
            forall|x: int| 0 <= x < x0 ==> {
                crate::specs::part1_inverse_sequence(
                    #[trigger] crate::specs::fast_dwt_i32_col(after_h, stride as nat, 0, lh as nat, x),
                    crate::specs::fast_dwt_i32_col(after_h, stride as nat, lh as nat, hh as nat, x),
                    low_pass_first_y,
                    irreversible,
                ) == Ok::<Seq<i64>, crate::DecodeError>(
                    crate::specs::fast_dwt_i32_col(plane@, stride as nat, 0, out_h as nat, x)
                )
            },
        decreases out_w - x0,
    ))]
    while x0 < out_w {
        let rem = out_w - x0;
        let sw = if rem < max_sw { rem } else { max_sw };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before_strip = plane@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(lh * sw <= lh * max_sw && hh * sw <= hh * max_sw) by(nonlinear_arith)
                requires sw <= max_sw;
        }
        if !ensure_i32_len(&mut scratch.strip_l, lh * sw)
            || !ensure_i32_len(&mut scratch.strip_h, hh * sw)
        {
            return false;
        }
        if !dwt_vertical_strip_i32(
            plane,
            stride,
            x0,
            sw,
            out_w,
            lh,
            hh,
            low_pass_first_y,
            irreversible,
            &mut scratch.strip_l,
            &mut scratch.strip_h,
        ) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|x: int| 0 <= x < (x0 + sw) as int implies
                crate::specs::part1_inverse_sequence(
                    #[trigger] crate::specs::fast_dwt_i32_col(after_h, stride as nat, 0, lh as nat, x),
                    crate::specs::fast_dwt_i32_col(after_h, stride as nat, lh as nat, hh as nat, x),
                    low_pass_first_y,
                    irreversible,
                ) == Ok::<Seq<i64>, crate::DecodeError>(
                    crate::specs::fast_dwt_i32_col(plane@, stride as nat, 0, out_h as nat, x)
                ) by {
                if x < x0 as int {
                    assert(crate::specs::fast_dwt_i32_col(plane@, stride as nat, 0, out_h as nat, x)
                        =~= crate::specs::fast_dwt_i32_col(before_strip, stride as nat, 0, out_h as nat, x)) by {
                        assert forall|r: int| 0 <= r < out_h implies
                            #[trigger] plane@[r * (stride as int) + x] == before_strip[r * (stride as int) + x] by {
                            assert(r * (stride as int) + x < (out_h as int) * (stride as int)) by(nonlinear_arith)
                                requires 0 <= r < out_h, 0 <= x < stride;
                        }
                    }
                } else {
                    let c = x - x0 as int;
                    assert(crate::specs::fast_dwt_i32_col(plane@, stride as nat, 0, (lh + hh) as nat, x0 as int + c)
                        == crate::specs::fast_dwt_i32_col(plane@, stride as nat, 0, out_h as nat, x));
                    assert(crate::specs::fast_dwt_i32_col(before_strip, stride as nat, 0, lh as nat, x)
                        =~= crate::specs::fast_dwt_i32_col(after_h, stride as nat, 0, lh as nat, x)) by {
                        assert forall|r: int| 0 <= r < lh implies
                            before_strip[r * (stride as int) + x] == #[trigger] after_h[r * (stride as int) + x] by {
                            assert(r * (stride as int) + x < (out_h as int) * (stride as int)) by(nonlinear_arith)
                                requires 0 <= r < lh, lh <= out_h, 0 <= x < stride;
                        }
                    }
                    assert(crate::specs::fast_dwt_i32_col(before_strip, stride as nat, lh as nat, hh as nat, x)
                        =~= crate::specs::fast_dwt_i32_col(after_h, stride as nat, lh as nat, hh as nat, x)) by {
                        assert forall|r: int| 0 <= r < hh implies
                            before_strip[(lh as int + r) * (stride as int) + x] == #[trigger] after_h[(lh as int + r) * (stride as int) + x] by {
                            assert((lh as int + r) * (stride as int) + x < (out_h as int) * (stride as int)) by(nonlinear_arith)
                                requires 0 <= r < hh, lh + hh == out_h, 0 <= x < stride;
                        }
                    }
                }
            }
        }
        x0 += sw;
    }
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(40), verus_spec(result =>
    requires
        stride > 0,
        out_w > 0 && out_h > 0,
        out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        (out_h as nat) * (stride as nat) <= old(plane).len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        lw == crate::specs::part1_low_count(out_w as u32, low_pass_first_x) as nat,
        lh == crate::specs::part1_low_count(out_h as u32, low_pass_first_y) as nat,
        crate::specs::part1_quantization_budget((out_w as nat) * (out_h as nat), max_decoded_bytes) == Ok(()),
        !ll_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, 0, lw as nat, lh as nat),
        !hl_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat),
        !lh_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, lh as nat, lw as nat, (out_h - lh) as nat),
        !hh_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, (out_h - lh) as nat),
    ensures
        final(plane).len() == old(plane).len(),
        result ==> (
            (forall|r: int, c: int|
                0 <= r && 0 <= c < stride && (r * (stride as int) + c) < old(plane).len()
                    && (r >= out_h || c >= out_w) ==>
                    #[trigger] final(plane)[r * (stride as int) + c] == old(plane)[r * (stride as int) + c])
            && (!ll_nz && !hl_nz && !lh_nz && !hh_nz ==>
                crate::specs::fast_dwt_region_zero(final(plane)@, stride as nat, 0, 0, out_w as nat, out_h as nat))
            && ({
                let ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(old(plane)@, stride as nat, 0, 0, lw as nat, lh as nat));
                let hl_band = ((out_w - lw) as u32, lh as u32, crate::specs::fast_dwt_region(old(plane)@, stride as nat, lw as nat, 0, (out_w - lw) as nat, lh as nat));
                let lh_band = (lw as u32, (out_h - lh) as u32, crate::specs::fast_dwt_region(old(plane)@, stride as nat, 0, lh as nat, lw as nat, (out_h - lh) as nat));
                let hh_band = ((out_w - lw) as u32, (out_h - lh) as u32, crate::specs::fast_dwt_region(old(plane)@, stride as nat, lw as nat, lh as nat, (out_w - lw) as nat, (out_h - lh) as nat));
                let lv = (ll_band, hl_band, lh_band, hh_band, out_w as u32, out_h as u32, low_pass_first_x, low_pass_first_y);
                crate::specs::part1_inverse_level(lv, !reversible, max_decoded_bytes)
                    == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
                        (out_w as u32, out_h as u32, if reversible { 0u8 } else { 16u8 },
                         crate::specs::fast_dwt_region(final(plane)@, stride as nat, 0, 0, out_w as nat, out_h as nat))
                    )
            })
        ),
))]
pub(crate) fn inverse_level_in_place_i32(
    plane: &mut [i32],
    stride: usize,
    lw: usize,
    lh: usize,
    out_w: usize,
    out_h: usize,
    low_pass_first_x: bool,
    low_pass_first_y: bool,
    reversible: bool,
    ll_nz: bool,
    hl_nz: bool,
    lh_nz: bool,
    hh_nz: bool,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] max_decoded_bytes: u64,
    scratch: &mut FastDwtScratch,
) -> bool {
    let hw = out_w - lw;
    let hh = out_h - lh;
    let irreversible = !reversible;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost orig = plane@;
        let ghost ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, lw as nat, lh as nat));
        let ghost hl_band = (hw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, 0, hw as nat, lh as nat));
        let ghost lh_band = (lw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, lh as nat, lw as nat, hh as nat));
        let ghost hh_band = (hw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat));
        let ghost lv = (ll_band, hl_band, lh_band, hh_band, out_w as u32, out_h as u32, low_pass_first_x, low_pass_first_y);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((lw as nat) * (lh as nat) <= (out_w as nat) * (out_h as nat)
            && (hw as nat) * (lh as nat) <= (out_w as nat) * (out_h as nat)
            && (lw as nat) * (hh as nat) <= (out_w as nat) * (out_h as nat)
            && (hw as nat) * (hh as nat) <= (out_w as nat) * (out_h as nat)) by(nonlinear_arith)
            requires lw <= out_w, hw <= out_w, lh <= out_h, hh <= out_h;
        assert(crate::specs::part1_validate_level(lv) == Ok(()));
        assert(crate::specs::part1_transform_area(out_w as u32, out_h as u32) == Ok((out_w * out_h) as usize));
    }

    // Fast path 1: all 4 subbands are provably zero -> 0-cost no-op.
    if !ll_nz && !hl_nz && !lh_nz && !hh_nz {
        #[cfg(verus_keep_ghost)]
        proof! {
            inverse_level_all_zero_proof(
                orig, stride, lw, hw, lh, hh, out_w, out_h,
                low_pass_first_x, low_pass_first_y, irreversible, max_decoded_bytes,
            );
        }
        return true;
    }

    // Fast path 2: 5/3 zero-detail in-place 2x upsampling.
    if reversible
        && low_pass_first_x
        && low_pass_first_y
        && !hl_nz
        && !lh_nz
        && !hh_nz
        && out_w >= 4
        && out_h >= 4
    {
        if !dwt_zero_detail_5_3_in_place_i32(plane, stride, lw, lh, out_w, out_h) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            inverse_level_from_rc_proof(
                lv,
                crate::specs::fast_dwt_region(plane@, stride as nat, 0, 0, out_w as nat, out_h as nat),
                out_w, out_h, false, max_decoded_bytes,
            );
        }
        return true;
    }

    // General path: horizontal rows in place, then 64-column vertical strips.
    let top_nz = ll_nz || hl_nz;
    let bot_nz = lh_nz || hh_nz;
    if !dwt_horizontal_rows_i32(
        plane,
        stride,
        lw,
        hw,
        lh,
        hh,
        out_w,
        out_h,
        low_pass_first_x,
        irreversible,
        top_nz,
        bot_nz,
        scratch,
    ) {
        return false;
    }

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost after_h = plane@;
        let ghost low_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, 0, out_w as nat, lh as nat);
        let ghost high_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, lh as nat, out_w as nat, hh as nat);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        inverse_level_after_h_proof(
            orig, after_h, stride, lw, hw, lh, hh, out_w, out_h, low_pass_first_x, irreversible,
        );
    }

    // Vertical pass.
    if out_h == 1 {
        if !low_pass_first_y {
            let mut x = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    x <= out_w,
                    out_w <= stride && stride <= plane.len(),
                    plane.len() == after_h.len(),
                    forall|r: int, c: int|
                        0 <= r && 0 <= c < stride && (r * (stride as int) + c) < plane.len()
                            && (r >= 1 || c >= x) ==>
                            plane@[r * (stride as int) + c] == #[trigger] after_h[r * (stride as int) + c],
                    forall|c: int| 0 <= c < x ==> plane@[c] == (#[trigger] after_h[c] >> 1i32),
                decreases out_w - x,
            ))]
            while x < out_w {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(plane@[0 * (stride as int) + x as int] == after_h[0 * (stride as int) + x as int]);
                    assert forall|r: int, c: int| #![trigger after_h[r * (stride as int) + c]]
                        0 <= r && 0 <= c < stride && (r * (stride as int) + c) < plane.len()
                            && (r >= 1 || c >= x + 1) implies
                        r * (stride as int) + c != x as int by {
                        crate::specs::rowwise_index(r, c, stride as int);
                        crate::specs::rowwise_index(0, x as int, stride as int);
                    }
                }
                plane[x] >>= 1;
                x += 1;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|r: int, c: int|
                0 <= r && 0 <= c < stride && (r * (stride as int) + c) < orig.len()
                    && (r >= 1 || c >= out_w) implies
                #[trigger] plane@[r * (stride as int) + c] == orig[r * (stride as int) + c] by {
                let _ = after_h[r * (stride as int) + c];
                let _ = plane@[r * (stride as int) + c];
            }
            inverse_level_h1_v_proof(
                after_h, plane@, stride, out_w, lh, hh, low_pass_first_y, irreversible,
            );
            inverse_level_assemble_proof(
                lv, low_rows, high_rows,
                crate::specs::fast_dwt_region(plane@, stride as nat, 0, 0, out_w as nat, out_h as nat),
                out_w, out_h, lw, hw, lh, hh, irreversible, max_decoded_bytes,
            );
        }
        return true;
    }

    if !dwt_vertical_strips_i32(
        plane,
        stride,
        out_w,
        out_h,
        lh,
        hh,
        low_pass_first_y,
        irreversible,
        scratch,
    ) {
        return false;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|r: int, c: int|
            0 <= r && 0 <= c < stride && (r * (stride as int) + c) < orig.len()
                && (r >= out_h || c >= out_w) implies
            #[trigger] plane@[r * (stride as int) + c] == orig[r * (stride as int) + c] by {
            let _ = after_h[r * (stride as int) + c];
            let _ = plane@[r * (stride as int) + c];
        }
        inverse_level_after_v_proof(
            after_h, plane@, stride, out_w, out_h, lh, hh, low_pass_first_y, irreversible,
        );
        inverse_level_assemble_proof(
            lv, low_rows, high_rows,
            crate::specs::fast_dwt_region(plane@, stride as nat, 0, 0, out_w as nat, out_h as nat),
            out_w, out_h, lw, hw, lh, hh, irreversible, max_decoded_bytes,
        );
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn prove_wavelet_sample_count(w: usize, h: usize)
    requires
        w > 0 && w <= u32::MAX && h <= u32::MAX && (w as nat) * (h as nat) <= usize::MAX,
    ensures
        crate::specs::part1_wavelet_sample_count(w as u32, h as u32, (w * h) as usize),
{
    crate::specs::rowwise_index(h as int, 0, w as int);
    assert((h as int) * (w as int) == (w as int) * (h as int)) by(nonlinear_arith);
}

#[verifier::spinoff_prover]
proof fn inverse_level_from_rc_proof(
    lv: crate::specs::Part1WaveletLevel,
    out_reg: Seq<i64>,
    out_w: usize,
    out_h: usize,
    irreversible: bool,
    max_decoded_bytes: u64,
)
    requires
        out_w > 0 && out_h > 0 && out_w <= u32::MAX && out_h <= u32::MAX,
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        lv.4 == out_w as u32 && lv.5 == out_h as u32,
        crate::specs::part1_validate_level(lv) == Ok(()),
        crate::specs::part1_transform_area(out_w as u32, out_h as u32) == Ok((out_w * out_h) as usize),
        crate::specs::part1_quantization_budget((out_w as nat) * (out_h as nat), max_decoded_bytes) == Ok(()),
        crate::specs::part1_level_rows_and_columns(lv, irreversible, (out_w * out_h) as usize)
            == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
                (out_w as u32, out_h as u32, if !irreversible { 0u8 } else { 16u8 }, out_reg)
            ),
    ensures
        crate::specs::part1_inverse_level(lv, irreversible, max_decoded_bytes)
            == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
                (out_w as u32, out_h as u32, if !irreversible { 0u8 } else { 16u8 }, out_reg)
            ),
{
    hide(crate::specs::part1_level_rows_and_columns);
    prove_wavelet_sample_count(out_w, out_h);
}

#[verifier::spinoff_prover]
proof fn inverse_level_assemble_proof(
    lv: crate::specs::Part1WaveletLevel,
    low_rows: Seq<i64>,
    high_rows: Seq<i64>,
    out_reg: Seq<i64>,
    out_w: usize,
    out_h: usize,
    lw: usize,
    hw: usize,
    lh: usize,
    hh: usize,
    irreversible: bool,
    max_decoded_bytes: u64,
)
    requires
        out_w > 0 && out_h > 0 && out_w <= u32::MAX && out_h <= u32::MAX,
        lw + hw == out_w && lh + hh == out_h,
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        lv.0.0 == lw as u32 && lv.0.1 == lh as u32,
        lv.1.0 == hw as u32 && lv.1.1 == lh as u32,
        lv.2.0 == lw as u32 && lv.2.1 == hh as u32,
        lv.3.0 == hw as u32 && lv.3.1 == hh as u32,
        lv.4 == out_w as u32 && lv.5 == out_h as u32,
        crate::specs::part1_validate_level(lv) == Ok(()),
        crate::specs::part1_transform_area(out_w as u32, out_h as u32) == Ok((out_w * out_h) as usize),
        crate::specs::part1_quantization_budget((out_w as nat) * (out_h as nat), max_decoded_bytes) == Ok(()),
        crate::specs::part1_transform_area(out_w as u32, lh as u32) == Ok((out_w * lh) as usize),
        crate::specs::part1_transform_area(out_w as u32, hh as u32) == Ok((out_w * hh) as usize),
        crate::specs::part1_horizontal_prefix(lv.0, lv.1, lv.6, irreversible, lh as nat) == Ok::<Seq<i64>, crate::DecodeError>(low_rows),
        crate::specs::part1_horizontal_prefix(lv.2, lv.3, lv.6, irreversible, hh as nat) == Ok::<Seq<i64>, crate::DecodeError>(high_rows),
        crate::specs::part1_vertical_prefix(
            (out_w as u32, lh as u32, low_rows),
            (out_w as u32, hh as u32, high_rows),
            out_h as u32,
            lv.7,
            irreversible,
            (out_w * out_h) as usize,
            out_w as nat,
        ) == Ok::<Seq<i64>, crate::DecodeError>(out_reg),
    ensures
        crate::specs::part1_inverse_level(lv, irreversible, max_decoded_bytes)
            == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
                (out_w as u32, out_h as u32, if !irreversible { 0u8 } else { 16u8 }, out_reg)
            ),
{
    prove_wavelet_sample_count(out_w, out_h);
    assert(crate::specs::part1_level_rows_and_columns(lv, irreversible, (out_w * out_h) as usize)
        == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
            (out_w as u32, out_h as u32, if !irreversible { 0u8 } else { 16u8 }, out_reg)
        ));
}
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn inverse_level_all_zero_proof(
    orig: Seq<i32>,
    stride: usize,
    lw: usize,
    hw: usize,
    lh: usize,
    hh: usize,
    out_w: usize,
    out_h: usize,
    low_pass_first_x: bool,
    low_pass_first_y: bool,
    irreversible: bool,
    max_decoded_bytes: u64,
)
    requires
        stride > 0 && out_w > 0 && out_h > 0 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        lw + hw == out_w && lh + hh == out_h,
        (out_h as nat) * (stride as nat) <= orig.len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        lw == crate::specs::part1_low_count(out_w as u32, low_pass_first_x) as nat,
        lh == crate::specs::part1_low_count(out_h as u32, low_pass_first_y) as nat,
        crate::specs::part1_quantization_budget((out_w as nat) * (out_h as nat), max_decoded_bytes) == Ok(()),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, 0, lw as nat, lh as nat),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, 0, hw as nat, lh as nat),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, lh as nat, lw as nat, hh as nat),
        crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat),
    ensures ({
        let ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, lw as nat, lh as nat));
        let hl_band = (hw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, 0, hw as nat, lh as nat));
        let lh_band = (lw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, lh as nat, lw as nat, hh as nat));
        let hh_band = (hw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat));
        let lv = (ll_band, hl_band, lh_band, hh_band, out_w as u32, out_h as u32, low_pass_first_x, low_pass_first_y);
        crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, 0, out_w as nat, out_h as nat)
            && crate::specs::part1_inverse_level(lv, irreversible, max_decoded_bytes)
                == Ok::<crate::specs::Part1ReconstructedPlane, crate::DecodeError>(
                    (out_w as u32, out_h as u32, if !irreversible { 0u8 } else { 16u8 },
                     crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, out_w as nat, out_h as nat))
                )
    }),
{
    hide(crate::specs::part1_inverse_level);
    let ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, lw as nat, lh as nat));
    let hl_band = (hw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, 0, hw as nat, lh as nat));
    let lh_band = (lw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, lh as nat, lw as nat, hh as nat));
    let hh_band = (hw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat));
    let lv = (ll_band, hl_band, lh_band, hh_band, out_w as u32, out_h as u32, low_pass_first_x, low_pass_first_y);
    assert((lw as nat) * (lh as nat) <= (out_w as nat) * (out_h as nat)
        && (hw as nat) * (lh as nat) <= (out_w as nat) * (out_h as nat)
        && (lw as nat) * (hh as nat) <= (out_w as nat) * (out_h as nat)
        && (hw as nat) * (hh as nat) <= (out_w as nat) * (out_h as nat)) by(nonlinear_arith)
        requires lw <= out_w, hw <= out_w, lh <= out_h, hh <= out_h;
    assert(crate::specs::part1_validate_level(lv) == Ok(()));
    assert(crate::specs::part1_transform_area(out_w as u32, out_h as u32) == Ok((out_w * out_h) as usize));
    prove_wavelet_sample_count(out_w, out_h);
    assert forall|i: int| 0 <= i < ll_band.2.len() implies #[trigger] ll_band.2[i] == 0i64 by {
        assert(lw > 0 && lh > 0) by(nonlinear_arith) requires 0 <= i < (lw as int) * (lh as int);
        crate::specs::rowwise_coordinates(i, lw as int, lh as int);
    }
    assert forall|i: int| 0 <= i < hl_band.2.len() implies #[trigger] hl_band.2[i] == 0i64 by {
        assert(hw > 0 && lh > 0) by(nonlinear_arith) requires 0 <= i < (hw as int) * (lh as int);
        crate::specs::rowwise_coordinates(i, hw as int, lh as int);
    }
    assert forall|i: int| 0 <= i < lh_band.2.len() implies #[trigger] lh_band.2[i] == 0i64 by {
        assert(lw > 0 && hh > 0) by(nonlinear_arith) requires 0 <= i < (lw as int) * (hh as int);
        crate::specs::rowwise_coordinates(i, lw as int, hh as int);
    }
    assert forall|i: int| 0 <= i < hh_band.2.len() implies #[trigger] hh_band.2[i] == 0i64 by {
        assert(hw > 0 && hh > 0) by(nonlinear_arith) requires 0 <= i < (hw as int) * (hh as int);
        crate::specs::rowwise_coordinates(i, hw as int, hh as int);
    }
    crate::specs::fast_dwt_all_zero_level(lv, (out_w * out_h) as usize, irreversible, max_decoded_bytes);
    assert(crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, 0, out_w as nat, out_h as nat)) by {
        assert forall|r: int, c: int| 0 <= r < out_h && 0 <= c < out_w implies
            #[trigger] orig[(0int + r) * (stride as int) + (0int + c)] == 0i32 by {
            if r < lh {
                if c < lw {
                    assert(orig[(0int + r) * (stride as int) + (0int + c)] == 0i32);
                } else {
                    assert(orig[(0int + r) * (stride as int) + (lw as int + (c - lw as int))] == 0i32);
                }
            } else if c < lw {
                assert(orig[(lh as int + (r - lh as int)) * (stride as int) + (0int + c)] == 0i32);
            } else {
                assert(orig[(lh as int + (r - lh as int)) * (stride as int) + (lw as int + (c - lw as int))] == 0i32);
            }
        }
    }
    assert(crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, out_w as nat, out_h as nat)
        =~= Seq::new((out_w * out_h) as nat, |_i: int| 0i64)) by {
        assert forall|idx: int| 0 <= idx < (out_w * out_h) as int implies
            crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, out_w as nat, out_h as nat)[idx] == 0i64 by {
            crate::specs::rowwise_coordinates(idx, out_w as int, out_h as int);
            let r = idx / (out_w as int);
            let c = idx % (out_w as int);
            assert(orig[(0int + r) * (stride as int) + (0int + c)] == 0i32);
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(25)]
proof fn inverse_level_after_h_half_proof(
    orig: Seq<i32>,
    after_h: Seq<i32>,
    stride: usize,
    y_off: usize,
    lw: usize,
    hw: usize,
    rows: usize,
    out_w: usize,
    out_h: usize,
    low_pass_first_x: bool,
    irreversible: bool,
)
    requires
        stride > 0 && out_w > 0 && out_h > 0 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        lw + hw == out_w && y_off + rows <= out_h,
        lw == crate::specs::part1_low_count(out_w as u32, low_pass_first_x) as nat,
        (out_h as nat) * (stride as nat) <= orig.len() && after_h.len() == orig.len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        forall|row: int| 0 <= row < out_h ==> {
            crate::specs::part1_inverse_sequence(
                #[trigger] crate::specs::fast_dwt_i32_row(orig, stride as nat, 0, lw as nat, row),
                crate::specs::fast_dwt_i32_row(orig, stride as nat, lw as nat, hw as nat, row),
                low_pass_first_x,
                irreversible,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_i32_row(after_h, stride as nat, 0, out_w as nat, row)
            )
        },
    ensures ({
        let l_band = (lw as u32, rows as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, y_off as nat, lw as nat, rows as nat));
        let h_band = (hw as u32, rows as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, y_off as nat, hw as nat, rows as nat));
        let out_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, y_off as nat, out_w as nat, rows as nat);
        crate::specs::part1_transform_area(out_w as u32, rows as u32) == Ok((out_w * rows) as usize)
            && crate::specs::part1_horizontal_prefix(l_band, h_band, low_pass_first_x, irreversible, rows as nat) == Ok::<Seq<i64>, crate::DecodeError>(out_rows)
    }),
{
    let l_band = (lw as u32, rows as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, y_off as nat, lw as nat, rows as nat));
    let h_band = (hw as u32, rows as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, y_off as nat, hw as nat, rows as nat));
    let out_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, y_off as nat, out_w as nat, rows as nat);
    assert((out_w as nat) * (rows as nat) <= (out_w as nat) * (out_h as nat)) by(nonlinear_arith)
        requires rows <= out_h;
    assert(crate::specs::part1_transform_area(out_w as u32, rows as u32) == Ok((out_w * rows) as usize));
    assert forall|row: int| 0 <= row < rows implies {
        let lr = l_band.2.subrange(row * (lw as int), (row + 1) * (lw as int));
        let hr = h_band.2.subrange(row * (hw as int), (row + 1) * (hw as int));
        crate::specs::part1_inverse_sequence(lr, hr, low_pass_first_x, irreversible)
            == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] out_rows.subrange(row * (out_w as int), (row + 1) * (out_w as int)))
    } by {
        let r_full = y_off as int + row;
        assert((row + 1) * (lw as int) == row * (lw as int) + (lw as int)
            && (row + 1) * (lw as int) <= (lw as int) * (rows as int)
            && (row + 1) * (hw as int) == row * (hw as int) + (hw as int)
            && (row + 1) * (hw as int) <= (hw as int) * (rows as int)
            && (row + 1) * (out_w as int) == row * (out_w as int) + (out_w as int)
            && (row + 1) * (out_w as int) <= (out_w as int) * (rows as int)
            && 0 <= r_full * (stride as int)
            && r_full * (stride as int) + (out_w as int) <= (out_h as int) * (stride as int)) by(nonlinear_arith)
            requires 0 <= row < rows, r_full == y_off as int + row, y_off + rows <= out_h, out_w <= stride;
        let l_row = crate::specs::fast_dwt_i32_row(orig, stride as nat, 0, lw as nat, r_full);
        let h_row = crate::specs::fast_dwt_i32_row(orig, stride as nat, lw as nat, hw as nat, r_full);
        let o_row = crate::specs::fast_dwt_i32_row(after_h, stride as nat, 0, out_w as nat, r_full);
        let lr = l_band.2.subrange(row * (lw as int), (row + 1) * (lw as int));
        let hr = h_band.2.subrange(row * (hw as int), (row + 1) * (hw as int));
        assert(lr =~= l_row) by {
            assert forall|c: int| 0 <= c < lw implies lr[c] == l_row[c] by {
                assert(0 <= row * (lw as int) + c < (lw as int) * (rows as int)) by(nonlinear_arith)
                    requires 0 <= row < rows, 0 <= c < lw;
                crate::specs::rowwise_index(row, c, lw as int);
                assert(lr[c] == l_band.2[row * (lw as int) + c]);
            }
        }
        assert(hr =~= h_row) by {
            assert forall|c: int| 0 <= c < hw implies hr[c] == h_row[c] by {
                assert(0 <= row * (hw as int) + c < (hw as int) * (rows as int)) by(nonlinear_arith)
                    requires 0 <= row < rows, 0 <= c < hw;
                crate::specs::rowwise_index(row, c, hw as int);
                assert(hr[c] == h_band.2[row * (hw as int) + c]);
            }
        }
        assert(out_rows.subrange(row * (out_w as int), (row + 1) * (out_w as int)) =~= o_row) by {
            assert forall|c: int| 0 <= c < out_w implies
                out_rows.subrange(row * (out_w as int), (row + 1) * (out_w as int))[c] == o_row[c] by {
                assert(0 <= row * (out_w as int) + c < (out_w as int) * (rows as int)) by(nonlinear_arith)
                    requires 0 <= row < rows, 0 <= c < out_w;
                crate::specs::rowwise_index(row, c, out_w as int);
                assert(out_rows.subrange(row * (out_w as int), (row + 1) * (out_w as int))[c] == out_rows[row * (out_w as int) + c]);
            }
        }
    }
    crate::specs::fast_dwt_horizontal_prefix_from_rows(l_band, h_band, low_pass_first_x, irreversible, out_rows, rows as nat);
    assert(out_rows.subrange(0, (out_w * rows) as int) =~= out_rows);
}

#[verifier::spinoff_prover]
proof fn inverse_level_after_h_proof(
    orig: Seq<i32>,
    after_h: Seq<i32>,
    stride: usize,
    lw: usize,
    hw: usize,
    lh: usize,
    hh: usize,
    out_w: usize,
    out_h: usize,
    low_pass_first_x: bool,
    irreversible: bool,
)
    requires
        stride > 0 && out_w > 0 && out_h > 0 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        lw + hw == out_w && lh + hh == out_h,
        lw == crate::specs::part1_low_count(out_w as u32, low_pass_first_x) as nat,
        (out_h as nat) * (stride as nat) <= orig.len() && after_h.len() == orig.len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        forall|row: int| 0 <= row < out_h ==> {
            crate::specs::part1_inverse_sequence(
                #[trigger] crate::specs::fast_dwt_i32_row(orig, stride as nat, 0, lw as nat, row),
                crate::specs::fast_dwt_i32_row(orig, stride as nat, lw as nat, hw as nat, row),
                low_pass_first_x,
                irreversible,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_i32_row(after_h, stride as nat, 0, out_w as nat, row)
            )
        },
    ensures ({
        let ll_band = (lw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, 0, lw as nat, lh as nat));
        let hl_band = (hw as u32, lh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, 0, hw as nat, lh as nat));
        let lh_band = (lw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, 0, lh as nat, lw as nat, hh as nat));
        let hh_band = (hw as u32, hh as u32, crate::specs::fast_dwt_region(orig, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat));
        let low_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, 0, out_w as nat, lh as nat);
        let high_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, lh as nat, out_w as nat, hh as nat);
        crate::specs::part1_transform_area(out_w as u32, lh as u32) == Ok((out_w * lh) as usize)
            && crate::specs::part1_transform_area(out_w as u32, hh as u32) == Ok((out_w * hh) as usize)
            && crate::specs::part1_horizontal_prefix(ll_band, hl_band, low_pass_first_x, irreversible, lh as nat) == Ok::<Seq<i64>, crate::DecodeError>(low_rows)
            && crate::specs::part1_horizontal_prefix(lh_band, hh_band, low_pass_first_x, irreversible, hh as nat) == Ok::<Seq<i64>, crate::DecodeError>(high_rows)
    }),
{
    inverse_level_after_h_half_proof(orig, after_h, stride, 0, lw, hw, lh, out_w, out_h, low_pass_first_x, irreversible);
    inverse_level_after_h_half_proof(orig, after_h, stride, lh, lw, hw, hh, out_w, out_h, low_pass_first_x, irreversible);
}

#[verifier::spinoff_prover]
proof fn inverse_level_h1_v_proof(
    after_h: Seq<i32>,
    final_plane: Seq<i32>,
    stride: usize,
    out_w: usize,
    lh: usize,
    hh: usize,
    low_pass_first_y: bool,
    irreversible: bool,
)
    requires
        stride > 0 && out_w > 0 && out_w <= stride && out_w <= u32::MAX,
        stride <= after_h.len() && final_plane.len() == after_h.len(),
        lh + hh == 1 && lh == crate::specs::part1_low_count(1u32, low_pass_first_y) as nat,
        low_pass_first_y ==> final_plane == after_h,
        !low_pass_first_y ==> forall|c: int| 0 <= c < out_w ==> final_plane[c] == (#[trigger] after_h[c] >> 1i32),
    ensures ({
        let low_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, 0, out_w as nat, lh as nat);
        let high_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, lh as nat, out_w as nat, hh as nat);
        let out_reg = crate::specs::fast_dwt_region(final_plane, stride as nat, 0, 0, out_w as nat, 1);
        crate::specs::part1_vertical_prefix(
            (out_w as u32, lh as u32, low_rows),
            (out_w as u32, hh as u32, high_rows),
            1,
            low_pass_first_y,
            irreversible,
            out_w,
            out_w as nat,
        ) == Ok::<Seq<i64>, crate::DecodeError>(out_reg)
    }),
{
    let low_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, 0, out_w as nat, lh as nat);
    let high_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, lh as nat, out_w as nat, hh as nat);
    let out_reg = crate::specs::fast_dwt_region(final_plane, stride as nat, 0, 0, out_w as nat, 1);
    assert forall|x: int| 0 <= x < out_w implies {
        crate::specs::part1_inverse_sequence(
            crate::specs::fast_dwt_col_seq(low_rows, out_w as nat, lh as nat, x),
            crate::specs::fast_dwt_col_seq(high_rows, out_w as nat, hh as nat, x),
            low_pass_first_y,
            irreversible,
        ) == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] crate::specs::fast_dwt_col_seq(out_reg, out_w as nat, 1nat, x))
    } by {
        let lcol = crate::specs::fast_dwt_col_seq(low_rows, out_w as nat, lh as nat, x);
        let hcol = crate::specs::fast_dwt_col_seq(high_rows, out_w as nat, hh as nat, x);
        let ocol = crate::specs::fast_dwt_col_seq(out_reg, out_w as nat, 1nat, x);
        crate::specs::rowwise_index(0, x, out_w as int);
        assert((out_w as int) * 1 == out_w as int);
        if low_pass_first_y {
            assert(lh == 1 && hh == 0);
            let s0 = seq![after_h[x] as i64];
            assert(lcol =~= s0 && hcol =~= Seq::<i64>::empty());
            assert(crate::specs::part1_interleaved(lcol, hcol, true) == Ok::<Seq<i64>, crate::DecodeError>(s0)) by {
                assert(crate::specs::part1_interleaved(lcol, hcol, true).get_Ok_0() =~= s0);
            }
            if !irreversible {
                reveal_with_fuel(crate::specs::part1_lifting_prefix, 2);
                assert(s0.update(0, s0[0]) =~= s0);
                assert(crate::specs::part1_lifting_prefix(s0, true, 0, 0, 1)
                    == (Ok::<(), crate::DecodeError>(()), s0));
                assert(crate::specs::part1_lifting_prefix(s0, false, 1, 0, 1)
                    == (Ok::<(), crate::DecodeError>(()), s0));
            }
            assert(ocol =~= s0);
        } else {
            let v = after_h[x];
            assert(((v >> 1i32) as i64) == ((v as i64) >> 1i64)) by(bit_vector);
            let s0 = seq![v as i64];
            assert(lcol =~= Seq::<i64>::empty() && hcol =~= s0);
            assert(crate::specs::part1_interleaved(lcol, hcol, false) == Ok::<Seq<i64>, crate::DecodeError>(s0)) by {
                assert(crate::specs::part1_interleaved(lcol, hcol, false).get_Ok_0() =~= s0);
            }
            assert(s0.update(0, s0[0] >> 1i64) =~= seq![(v as i64) >> 1i64]);
            assert(ocol =~= seq![(v as i64) >> 1i64]);
        }
    }
    crate::specs::fast_dwt_vertical_prefix_from_columns(
        (out_w as u32, lh as u32, low_rows),
        (out_w as u32, hh as u32, high_rows),
        1,
        low_pass_first_y,
        irreversible,
        out_reg,
        out_w as nat,
    );
    let vres = crate::specs::part1_vertical_prefix(
        (out_w as u32, lh as u32, low_rows),
        (out_w as u32, hh as u32, high_rows),
        1,
        low_pass_first_y,
        irreversible,
        out_w,
        out_w as nat,
    );
    assert(vres.is_ok() && vres.get_Ok_0() =~= out_reg);
}

#[verifier::spinoff_prover]
proof fn inverse_level_after_v_proof(
    after_h: Seq<i32>,
    final_plane: Seq<i32>,
    stride: usize,
    out_w: usize,
    out_h: usize,
    lh: usize,
    hh: usize,
    low_pass_first_y: bool,
    irreversible: bool,
)
    requires
        stride > 0 && out_w > 0 && out_h >= 2 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        lh + hh == out_h,
        lh == crate::specs::part1_low_count(out_h as u32, low_pass_first_y) as nat,
        (out_h as nat) * (stride as nat) <= after_h.len() && final_plane.len() == after_h.len(),
        (out_w as nat) * (out_h as nat) <= usize::MAX,
        forall|x: int| 0 <= x < out_w ==> {
            crate::specs::part1_inverse_sequence(
                #[trigger] crate::specs::fast_dwt_i32_col(after_h, stride as nat, 0, lh as nat, x),
                crate::specs::fast_dwt_i32_col(after_h, stride as nat, lh as nat, hh as nat, x),
                low_pass_first_y,
                irreversible,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_i32_col(final_plane, stride as nat, 0, out_h as nat, x)
            )
        },
    ensures ({
        let low_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, 0, out_w as nat, lh as nat);
        let high_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, lh as nat, out_w as nat, hh as nat);
        let out_reg = crate::specs::fast_dwt_region(final_plane, stride as nat, 0, 0, out_w as nat, out_h as nat);
        crate::specs::part1_vertical_prefix(
            (out_w as u32, lh as u32, low_rows),
            (out_w as u32, hh as u32, high_rows),
            out_h as u32,
            low_pass_first_y,
            irreversible,
            (out_w * out_h) as usize,
            out_w as nat,
        ) == Ok::<Seq<i64>, crate::DecodeError>(out_reg)
    }),
{
    let low_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, 0, out_w as nat, lh as nat);
    let high_rows = crate::specs::fast_dwt_region(after_h, stride as nat, 0, lh as nat, out_w as nat, hh as nat);
    let out_reg = crate::specs::fast_dwt_region(final_plane, stride as nat, 0, 0, out_w as nat, out_h as nat);
    assert forall|x: int| 0 <= x < out_w implies {
        crate::specs::part1_inverse_sequence(
            crate::specs::fast_dwt_col_seq(low_rows, out_w as nat, lh as nat, x),
            crate::specs::fast_dwt_col_seq(high_rows, out_w as nat, hh as nat, x),
            low_pass_first_y,
            irreversible,
        ) == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] crate::specs::fast_dwt_col_seq(out_reg, out_w as nat, out_h as nat, x))
    } by {
        let lcol = crate::specs::fast_dwt_col_seq(low_rows, out_w as nat, lh as nat, x);
        let hcol = crate::specs::fast_dwt_col_seq(high_rows, out_w as nat, hh as nat, x);
        let ocol = crate::specs::fast_dwt_col_seq(out_reg, out_w as nat, out_h as nat, x);
        let lcol2 = crate::specs::fast_dwt_i32_col(after_h, stride as nat, 0, lh as nat, x);
        let hcol2 = crate::specs::fast_dwt_i32_col(after_h, stride as nat, lh as nat, hh as nat, x);
        let ocol2 = crate::specs::fast_dwt_i32_col(final_plane, stride as nat, 0, out_h as nat, x);
        assert(lcol =~= lcol2) by {
            assert forall|r: int| 0 <= r < lh implies lcol[r] == lcol2[r] by {
                assert(0 <= r * (out_w as int) + x < (out_w as int) * (lh as int)) by(nonlinear_arith)
                    requires 0 <= r < lh, 0 <= x < out_w;
                crate::specs::rowwise_index(r, x, out_w as int);
            }
        }
        assert(hcol =~= hcol2) by {
            assert forall|r: int| 0 <= r < hh implies hcol[r] == hcol2[r] by {
                assert(0 <= r * (out_w as int) + x < (out_w as int) * (hh as int)) by(nonlinear_arith)
                    requires 0 <= r < hh, 0 <= x < out_w;
                crate::specs::rowwise_index(r, x, out_w as int);
            }
        }
        assert(ocol =~= ocol2) by {
            assert forall|r: int| 0 <= r < out_h implies ocol[r] == ocol2[r] by {
                assert(0 <= r * (out_w as int) + x < (out_w as int) * (out_h as int)) by(nonlinear_arith)
                    requires 0 <= r < out_h, 0 <= x < out_w;
                crate::specs::rowwise_index(r, x, out_w as int);
            }
        }
    }
    crate::specs::fast_dwt_vertical_prefix_from_columns(
        (out_w as u32, lh as u32, low_rows),
        (out_w as u32, hh as u32, high_rows),
        out_h as u32,
        low_pass_first_y,
        irreversible,
        out_reg,
        out_w as nat,
    );
    let vres = crate::specs::part1_vertical_prefix(
        (out_w as u32, lh as u32, low_rows),
        (out_w as u32, hh as u32, high_rows),
        out_h as u32,
        low_pass_first_y,
        irreversible,
        (out_w * out_h) as usize,
        out_w as nat,
    );
    assert(vres.is_ok() && vres.get_Ok_0() =~= out_reg);
}
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use crate::limits::ResourceLimits;
    use crate::transform::{WaveletBand, WaveletLevel, inverse_level_5_3, inverse_level_9_7};

    fn low_count(len: usize, low_first: bool) -> usize {
        if low_first { len.div_ceil(2) } else { len / 2 }
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_level_bit_exact(
        out_w: usize,
        out_h: usize,
        stride: usize,
        low_pass_first_x: bool,
        low_pass_first_y: bool,
        reversible: bool,
        ll_nz: bool,
        hl_nz: bool,
        lh_nz: bool,
        hh_nz: bool,
        scale: i32,
    ) {
        let lw = low_count(out_w, low_pass_first_x);
        let lh = low_count(out_h, low_pass_first_y);
        let hw = out_w - lw;
        let hh = out_h - lh;
        let sentinel = 0x55AA_1234_i32;
        let total_h = out_h + 2;
        let mut plane = vec![sentinel; total_h * stride];

        let mut fill = |bx: usize, by: usize, bw: usize, bh: usize, nz: bool, seed: u64| {
            let mut s = seed;
            let mut band = Vec::with_capacity(bw * bh);
            for r in 0..bh {
                for c in 0..bw {
                    let v = if nz {
                        s = s
                            .wrapping_mul(6364136223846793005)
                            .wrapping_add(1442695040888963407);
                        let raw = ((s >> 33) as i32) % 257 - 128;
                        raw * scale
                    } else {
                        0
                    };
                    plane[(by + r) * stride + (bx + c)] = v;
                    band.push(i64::from(v));
                }
            }
            band
        };

        let ll_samples = fill(0, 0, lw, lh, ll_nz, 1);
        let hl_samples = fill(lw, 0, hw, lh, hl_nz, 2);
        let lh_samples = fill(0, lh, lw, hh, lh_nz, 3);
        let hh_samples = fill(lw, lh, hw, hh, hh_nz, 4);

        let level = WaveletLevel {
            ll: WaveletBand {
                width: lw as u32,
                height: lh as u32,
                samples: &ll_samples,
            },
            hl: WaveletBand {
                width: hw as u32,
                height: lh as u32,
                samples: &hl_samples,
            },
            lh: WaveletBand {
                width: lw as u32,
                height: hh as u32,
                samples: &lh_samples,
            },
            hh: WaveletBand {
                width: hw as u32,
                height: hh as u32,
                samples: &hh_samples,
            },
            output_width: out_w as u32,
            output_height: out_h as u32,
            low_pass_first_x,
            low_pass_first_y,
        };
        let limits = ResourceLimits::default();
        let expected = if reversible {
            inverse_level_5_3(level, &limits).unwrap()
        } else {
            inverse_level_9_7(level, &limits).unwrap()
        };

        let mut scratch = FastDwtScratch::new();
        assert!(inverse_level_in_place_i32(
            &mut plane,
            stride,
            lw,
            lh,
            out_w,
            out_h,
            low_pass_first_x,
            low_pass_first_y,
            reversible,
            ll_nz,
            hl_nz,
            lh_nz,
            hh_nz,
            limits.maximum_decoded_bytes(),
            &mut scratch,
        ));

        for r in 0..total_h {
            for c in 0..stride {
                if r < out_h && c < out_w {
                    assert_eq!(
                        i64::from(plane[r * stride + c]),
                        expected.samples()[r * out_w + c],
                        "mismatch at ({r}, {c}) for {out_w}x{out_h} rev={reversible} lpx={low_pass_first_x} lpy={low_pass_first_y}"
                    );
                } else {
                    assert_eq!(
                        plane[r * stride + c],
                        sentinel,
                        "clobbered outside ({r}, {c})"
                    );
                }
            }
        }
    }

    #[test]
    fn fast_dwt_5_3_and_9_7_match_reference_across_geometries_and_parity() {
        let dims = [(1, 1), (1, 7), (7, 1), (2, 3), (5, 4), (13, 17), (129, 131)];
        for &(w, h) in &dims {
            for &lpx in &[true, false] {
                for &lpy in &[true, false] {
                    verify_level_bit_exact(w, h, w + 5, lpx, lpy, true, true, true, true, true, 17);
                    verify_level_bit_exact(
                        w,
                        h,
                        w + 3,
                        lpx,
                        lpy,
                        false,
                        true,
                        true,
                        true,
                        true,
                        65_536,
                    );
                }
            }
        }
    }

    #[test]
    fn fast_dwt_zero_detail_and_all_zero_fast_paths_match_reference() {
        for &(w, h) in &[(4, 4), (5, 7), (64, 65), (130, 129)] {
            // 5/3 zero-detail fast path
            verify_level_bit_exact(w, h, w + 7, true, true, true, true, false, false, false, 9);
            // 9/7 with zero detail subbands (exercises row_active skip)
            verify_level_bit_exact(
                w,
                h,
                w + 7,
                true,
                true,
                false,
                true,
                false,
                false,
                false,
                65_536,
            );
            // All-zero no-op fast path (both 5/3 and 9/7)
            verify_level_bit_exact(
                w,
                h,
                w + 4,
                true,
                false,
                true,
                false,
                false,
                false,
                false,
                1,
            );
            verify_level_bit_exact(
                w,
                h,
                w + 4,
                false,
                true,
                false,
                false,
                false,
                false,
                false,
                1,
            );
        }
    }

    #[test]
    fn fast_dwt_bails_out_cleanly_on_overflow_bounds() {
        let mut scratch = FastDwtScratch::new();
        let mut plane = vec![MAX_5_3_1D_INPUT + 1; 16];
        assert!(!inverse_level_in_place_i32(
            &mut plane,
            4,
            2,
            2,
            4,
            4,
            true,
            true,
            true,
            true,
            false,
            false,
            false,
            1_000_000,
            &mut scratch,
        ));
        let mut plane97 = vec![MAX_9_7_1D_INPUT + 1; 16];
        assert!(!inverse_level_in_place_i32(
            &mut plane97,
            4,
            2,
            2,
            4,
            4,
            true,
            true,
            false,
            true,
            true,
            true,
            true,
            1_000_000,
            &mut scratch,
        ));
    }
}
