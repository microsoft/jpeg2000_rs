#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) const MAX_5_3_1D_INPUT: i32 = 134_217_728;
pub(crate) const MAX_9_7_1D_INPUT: i32 = 67_108_864;
const STRIP_WIDTH: usize = 16;
const INLINE_LINE_CAP: usize = 128;
const INLINE_STRIP_CAP: usize = 128;

const K_LOW: i32 = 80_621;
const K_HIGH: i32 = 53_274;
const LIFT_0: i32 = 29_066;
const LIFT_1: i32 = 57_862;
const LIFT_2: i32 = -3_472;
const LIFT_3: i32 = -103_949;

#[cfg(verus_keep_ghost)]
verus! {
    spec fn lift_9_7_factor(step: u8) -> i32 {
        if step == 0 {
            LIFT_0
        } else if step == 1 {
            LIFT_1
        } else if step == 2 {
            LIFT_2
        } else {
            LIFT_3
        }
    }
}

pub(crate) struct FastDwtScratch {
    l_inline: [i32; INLINE_LINE_CAP],
    h_inline: [i32; INLINE_LINE_CAP],
    strip_l_inline: [[i32; STRIP_WIDTH]; INLINE_STRIP_CAP],
    strip_h_inline: [[i32; STRIP_WIDTH]; INLINE_STRIP_CAP],
    l_buf: Vec<i32>,
    h_buf: Vec<i32>,
    strip_l: Vec<[i32; STRIP_WIDTH]>,
    strip_h: Vec<[i32; STRIP_WIDTH]>,
}

impl FastDwtScratch {
    pub(crate) fn new() -> Self {
        Self {
            l_inline: [0_i32; INLINE_LINE_CAP],
            h_inline: [0_i32; INLINE_LINE_CAP],
            strip_l_inline: [[0_i32; STRIP_WIDTH]; INLINE_STRIP_CAP],
            strip_h_inline: [[0_i32; STRIP_WIDTH]; INLINE_STRIP_CAP],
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

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result ==> final(buf).len() == len,
))]
fn ensure_strip_len(buf: &mut Vec<[i32; STRIP_WIDTH]>, len: usize) -> bool {
    if buf.len() < len {
        let extra = len - buf.len();
        if crate::allocation::reserve_additional(buf, extra).is_err() {
            return false;
        }
        buf.resize(len, [0_i32; STRIP_WIDTH]);
    } else if buf.len() > len {
        buf.truncate(len);
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        src.len() == dst.len(),
    ensures
        final(dst).len() == old(dst).len(),
        result ==> (
            final(dst)@ == src@
                && (forall|i: int| 0 <= i < src.len() ==> -MAX_5_3_1D_INPUT <= #[trigger] src@[i] <= MAX_5_3_1D_INPUT)
        ),
))]
#[inline]
fn copy_checked_5_3_i32(src: &[i32], dst: &mut [i32]) -> bool {
    let n = src.len();
    let out = &mut dst[..n];
    let mut oob = 0_u32;
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == src.len(),
            out.len() == n && old(dst).len() == n,
            forall|k: int| 0 <= k < i ==> out@[k] == #[trigger] src@[k]
                && (crate::specs::fast_dwt_oob_code(src@[k], MAX_5_3_1D_INPUT) | oob) == oob,
        decreases n - i,
    ))]
    while i < n {
        let v = src[i];
        let u = v.wrapping_add(MAX_5_3_1D_INPUT) as u32;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost old_oob = oob; }
        oob |= u;
        out[i] = v;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < i + 1 implies out@[k] == #[trigger] src@[k]
                && (crate::specs::fast_dwt_oob_code(src@[k], MAX_5_3_1D_INPUT) | oob) == oob by {
                if k < i {
                    let uk = crate::specs::fast_dwt_oob_code(src@[k], MAX_5_3_1D_INPUT);
                    crate::specs::fast_dwt_oob_or_monotone(uk, old_oob, u);
                } else {
                    crate::specs::fast_dwt_oob_or_monotone(u, old_oob, u);
                }
            }
        }
        i += 1;
    }
    if oob >= 268_435_456 {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(dst@ =~= src@);
        assert forall|k: int| 0 <= k < src.len() implies -MAX_5_3_1D_INPUT <= #[trigger] src@[k] <= MAX_5_3_1D_INPUT by {
            crate::specs::fast_dwt_oob_check_implies_range(src@[k], oob, MAX_5_3_1D_INPUT, 268_435_456u32);
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        src.len() == dst.len(),
        FACTOR == K_LOW || FACTOR == K_HIGH,
    ensures
        final(dst).len() == old(dst).len(),
        result ==> (
            forall|i: int| 0 <= i < src.len() ==>
                -MAX_9_7_1D_INPUT <= #[trigger] src@[i] <= MAX_9_7_1D_INPUT
                    && final(dst)@[i] == (((((src@[i] as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
        ),
))]
#[inline]
fn copy_scale_checked_9_7<const FACTOR: i32>(src: &[i32], dst: &mut [i32]) -> bool {
    let n = src.len();
    let out = &mut dst[..n];
    let mut oob = 0_u32;
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == src.len(),
            out.len() == n && old(dst).len() == n,
            FACTOR == K_LOW || FACTOR == K_HIGH,
            forall|k: int| 0 <= k < i ==>
                (crate::specs::fast_dwt_oob_code(#[trigger] src@[k], MAX_9_7_1D_INPUT) | oob) == oob
                    && out@[k] == (((((src@[k] as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32),
        decreases n - i,
    ))]
    while i < n {
        let v = src[i];
        let u = v.wrapping_add(MAX_9_7_1D_INPUT) as u32;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost old_oob = oob; }
        oob |= u;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(i64::MIN <= (v as int) * (FACTOR as int)
                && (v as int) * (FACTOR as int) <= i64::MAX
                && i64::MIN <= (v as int) * (FACTOR as int) + 32768
                && (v as int) * (FACTOR as int) + 32768 <= i64::MAX) by(nonlinear_arith)
                requires i32::MIN <= v <= i32::MAX, FACTOR == K_LOW || FACTOR == K_HIGH;
        }
        out[i] = ((i64::from(v) * i64::from(FACTOR) + 32_768) >> 16) as i32;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < i + 1 implies
                (crate::specs::fast_dwt_oob_code(#[trigger] src@[k], MAX_9_7_1D_INPUT) | oob) == oob
                    && out@[k] == (((((src@[k] as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32) by {
                if k < i {
                    let uk = crate::specs::fast_dwt_oob_code(src@[k], MAX_9_7_1D_INPUT);
                    crate::specs::fast_dwt_oob_or_monotone(uk, old_oob, u);
                } else {
                    crate::specs::fast_dwt_oob_or_monotone(u, old_oob, u);
                }
            }
        }
        i += 1;
    }
    if oob >= 134_217_728 {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < src.len() implies
            -MAX_9_7_1D_INPUT <= #[trigger] src@[k] <= MAX_9_7_1D_INPUT
                && dst@[k] == (((((src@[k] as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32) by {
            crate::specs::fast_dwt_oob_check_implies_range(src@[k], oob, MAX_9_7_1D_INPUT, 134_217_728u32);
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        forall|i: int| 0 <= i < old(t).len() ==> -134_217_728i32 <= #[trigger] old(t)[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < s0.len() ==> -134_217_728i32 <= #[trigger] s0[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < s1.len() ==> -134_217_728i32 <= #[trigger] s1[i] <= 134_217_728i32,
    ensures
        final(t).len() == old(t).len(),
        forall|i: int| 0 <= i < final(t).len() ==>
            #[trigger] final(t)[i] == (old(t)[i] as int - ((((s0[i] as int) + (s1[i] as int) + 2) as i32) >> 2i32) as int) as i32
                && -210_000_000i32 <= final(t)[i] <= 210_000_000i32,
))]
#[inline(always)]
fn lift_5_3_update_slice(t: &mut [i32], s0: &[i32], s1: &[i32]) {
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            forall|k: int| 0 <= k < n ==> -134_217_728i32 <= #[trigger] s0[k] <= 134_217_728i32,
            forall|k: int| 0 <= k < n ==> -134_217_728i32 <= #[trigger] s1[k] <= 134_217_728i32,
            forall|k: int| i <= k < n ==> t@[k] == #[trigger] old(t)@[k] && -134_217_728i32 <= old(t)@[k] <= 134_217_728i32,
            forall|k: int| 0 <= k < i ==>
                #[trigger] t@[k] == (old(t)@[k] as int - ((((s0[k] as int) + (s1[k] as int) + 2) as i32) >> 2i32) as int) as i32
                    && -210_000_000i32 <= t@[k] <= 210_000_000i32,
        decreases n - i,
    ))]
    while i < n {
        let a = s0[i];
        let b = s1[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(t@[i as int] == old(t)@[i as int]);
            crate::specs::fast_dwt_5_3_update_bound(a, b);
        }
        t[i] -= (a + b + 2) >> 2;
        i += 1;
    }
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
            crate::specs::fast_dwt_5_3_update_bound(s0, s0);
        }
        target[0] -= (s0 + s0 + 2) >> 2;
        let mid_end = if tn < sn { tn } else { sn };
        lift_5_3_update_slice(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
        );
        if tn > sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[(tn - 1) as int] == old(target)@[(tn - 1) as int]);
                crate::specs::fast_dwt_5_3_update_bound(sl, sl);
            }
            target[tn - 1] -= (sl + sl + 2) >> 2;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < tn implies {
                let left = if i == 0 { src[0] } else { src[i - 1] };
                let right = if i < sn { src[i] } else { src[sn - 1] };
                #[trigger] target@[i] == (old(target)@[i] as int - ((((left as int) + (right as int) + 2) as i32) >> 2i32) as int) as i32
                    && -210_000_000i32 <= target@[i] <= 210_000_000i32
            } by {
                let _ = old(target)@[i];
            }
        }
    } else {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        lift_5_3_update_slice(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
        );
        if tn == sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(target@[(tn - 1) as int] == old(target)@[(tn - 1) as int]);
                crate::specs::fast_dwt_5_3_update_bound(sl, sl);
            }
            target[tn - 1] -= (sl + sl + 2) >> 2;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < tn implies {
                let left = src[i];
                let right = if i + 1 < sn { src[i + 1] } else { src[sn - 1] };
                #[trigger] target@[i] == (old(target)@[i] as int - ((((left as int) + (right as int) + 2) as i32) >> 2i32) as int) as i32
                    && -210_000_000i32 <= target@[i] <= 210_000_000i32
            } by {
                let _ = old(target)@[i];
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        forall|i: int| 0 <= i < old(t).len() ==> -134_217_728i32 <= #[trigger] old(t)[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < s0.len() ==> -210_000_000i32 <= #[trigger] s0[i] <= 210_000_000i32,
        forall|i: int| 0 <= i < s1.len() ==> -210_000_000i32 <= #[trigger] s1[i] <= 210_000_000i32,
    ensures
        final(t).len() == old(t).len(),
        forall|i: int| 0 <= i < final(t).len() ==>
            #[trigger] final(t)[i] == (old(t)[i] as int + ((((s0[i] as int) + (s1[i] as int)) as i32) >> 1i32) as int) as i32
                && -350_000_000i32 <= final(t)[i] <= 350_000_000i32,
))]
#[inline(always)]
fn lift_5_3_predict_slice(t: &mut [i32], s0: &[i32], s1: &[i32]) {
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            forall|k: int| 0 <= k < n ==> -210_000_000i32 <= #[trigger] s0[k] <= 210_000_000i32,
            forall|k: int| 0 <= k < n ==> -210_000_000i32 <= #[trigger] s1[k] <= 210_000_000i32,
            forall|k: int| i <= k < n ==> t@[k] == #[trigger] old(t)@[k] && -134_217_728i32 <= old(t)@[k] <= 134_217_728i32,
            forall|k: int| 0 <= k < i ==>
                #[trigger] t@[k] == (old(t)@[k] as int + ((((s0[k] as int) + (s1[k] as int)) as i32) >> 1i32) as int) as i32
                    && -350_000_000i32 <= t@[k] <= 350_000_000i32,
        decreases n - i,
    ))]
    while i < n {
        let a = s0[i];
        let b = s1[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(t@[i as int] == old(t)@[i as int]);
            crate::specs::fast_dwt_5_3_predict_bound(a, b);
        }
        t[i] += (a + b) >> 1;
        i += 1;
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
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(25))]
#[inline]
fn lift_5_3_predict_1d(target: &mut [i32], src: &[i32], low_first: bool) {
    let tn = target.len();
    let sn = src.len();
    if low_first {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        lift_5_3_predict_slice(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
        );
        if tn == sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_dwt_5_3_predict_bound(sl, sl);
            }
            target[tn - 1] += (sl + sl) >> 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < target.len() implies {
                let left = src[i];
                let right = if i + 1 < src.len() { src[i + 1] } else { src[src.len() - 1] };
                #[trigger] target[i] == (old(target)[i] as int + ((((left as int) + (right as int)) as i32) >> 1i32) as int) as i32
                    && -350_000_000i32 <= target[i] <= 350_000_000i32
            } by {
                if i < mid_end {
                    assert(target[i] == (old(target)[i] as int + ((((src[i] as int) + (src[i + 1] as int)) as i32) >> 1i32) as int) as i32);
                } else {
                    assert(tn == sn && i == tn - 1);
                }
            }
        }
    } else {
        let s0 = src[0];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_5_3_predict_bound(s0, s0);
        }
        target[0] += (s0 + s0) >> 1;
        let mid_end = if tn < sn { tn } else { sn };
        lift_5_3_predict_slice(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
        );
        if tn > sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_dwt_5_3_predict_bound(sl, sl);
            }
            target[tn - 1] += (sl + sl) >> 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < target.len() implies {
                let left = if i > 0 { src[i - 1] } else { src[0] };
                let right = if i < src.len() { src[i] } else { src[src.len() - 1] };
                #[trigger] target[i] == (old(target)[i] as int + ((((left as int) + (right as int)) as i32) >> 1i32) as int) as i32
                    && -350_000_000i32 <= target[i] <= 350_000_000i32
            } by {
                if i == 0 {
                } else if i < mid_end {
                    let k = i - 1;
                    assert(target[i] == (old(target)[i] as int + ((((src[k] as int) + (src[k + 1] as int)) as i32) >> 1i32) as int) as i32);
                } else {
                    assert(tn > sn && i == tn - 1);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        forall|i: int| 0 <= i < s0.len() ==> -210_000_000i32 <= #[trigger] s0[i] <= 210_000_000i32,
        forall|i: int| 0 <= i < s1.len() ==> -210_000_000i32 <= #[trigger] s1[i] <= 210_000_000i32,
    ensures
        final(t).len() == old(t).len(),
        forall|i: int| 0 <= i < final(t).len() ==>
            #[trigger] final(t)[i] == ((((s0[i] as int) + (s1[i] as int)) as i32) >> 1i32)
                && -350_000_000i32 <= final(t)[i] <= 350_000_000i32,
))]
#[inline(always)]
fn lift_5_3_predict_from_zero_slice(t: &mut [i32], s0: &[i32], s1: &[i32]) {
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            forall|k: int| 0 <= k < n ==> -210_000_000i32 <= #[trigger] s0[k] <= 210_000_000i32,
            forall|k: int| 0 <= k < n ==> -210_000_000i32 <= #[trigger] s1[k] <= 210_000_000i32,
            forall|k: int| 0 <= k < i ==>
                #[trigger] t@[k] == ((((s0[k] as int) + (s1[k] as int)) as i32) >> 1i32)
                    && -350_000_000i32 <= t@[k] <= 350_000_000i32,
        decreases n - i,
    ))]
    while i < n {
        let a = s0[i];
        let b = s1[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_5_3_predict_bound(a, b);
        }
        t[i] = (a + b) >> 1;
        i += 1;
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
            #[trigger] final(target)[i] == ((((left as int) + (right as int)) as i32) >> 1i32)
                && -350_000_000i32 <= final(target)[i] <= 350_000_000i32
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(25))]
#[inline]
fn lift_5_3_predict_1d_from_zero(target: &mut [i32], src: &[i32], low_first: bool) {
    let tn = target.len();
    let sn = src.len();
    if low_first {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        lift_5_3_predict_from_zero_slice(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
        );
        if tn == sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_dwt_5_3_predict_bound(sl, sl);
            }
            target[tn - 1] = (sl + sl) >> 1;
        }
    } else {
        let s0 = src[0];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_5_3_predict_bound(s0, s0);
        }
        target[0] = (s0 + s0) >> 1;
        let mid_end = if tn < sn { tn } else { sn };
        lift_5_3_predict_from_zero_slice(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
        );
        if tn > sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_dwt_5_3_predict_bound(sl, sl);
            }
            target[tn - 1] = (sl + sl) >> 1;
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        0 <= target_bound <= 300_000_000i64,
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        target_bound + delta_bound <= 1_000_000_000i64,
        (2 * src_bound as int) * (if lift_9_7_factor(STEP) >= 0 { lift_9_7_factor(STEP) as int } else { -(lift_9_7_factor(STEP) as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|i: int| 0 <= i < old(t).len() ==> -target_bound <= #[trigger] old(t)[i] <= target_bound,
        forall|i: int| 0 <= i < s0.len() ==> -src_bound <= #[trigger] s0[i] <= src_bound,
        forall|i: int| 0 <= i < s1.len() ==> -src_bound <= #[trigger] s1[i] <= src_bound,
    ensures
        final(t).len() == old(t).len(),
        forall|i: int| 0 <= i < final(t).len() ==>
            #[trigger] final(t)[i] == (old(t)[i] as int
                - (((((s0[i] as int + s1[i] as int) as i64 * (lift_9_7_factor(STEP) as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                && -(target_bound + delta_bound) <= final(t)[i] <= target_bound + delta_bound,
))]
#[inline(always)]
fn lift_9_7_slice<const STEP: u8>(
    t: &mut [i32],
    s0: &[i32],
    s1: &[i32],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] target_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
) {
    let factor: i32 = match STEP {
        0 => LIFT_0,
        1 => LIFT_1,
        2 => LIFT_2,
        _ => LIFT_3,
    };
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            factor == lift_9_7_factor(STEP),
            0 <= target_bound <= 300_000_000i64,
            0 <= src_bound <= 300_000_000i64,
            0 <= delta_bound <= 600_000_000i64,
            target_bound + delta_bound <= 1_000_000_000i64,
            (2 * src_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
                <= (delta_bound as int) * 65536 + 65535,
            forall|k: int| 0 <= k < n ==> -src_bound <= #[trigger] s0[k] <= src_bound,
            forall|k: int| 0 <= k < n ==> -src_bound <= #[trigger] s1[k] <= src_bound,
            forall|k: int| i <= k < n ==> t@[k] == #[trigger] old(t)@[k] && -target_bound <= old(t)@[k] <= target_bound,
            forall|k: int| 0 <= k < i ==>
                #[trigger] t@[k] == (old(t)@[k] as int
                    - (((((s0[k] as int + s1[k] as int) as i64 * (factor as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                    && -(target_bound + delta_bound) <= t@[k] <= target_bound + delta_bound,
        decreases n - i,
    ))]
    while i < n {
        let a = s0[i];
        let b = s1[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(t@[i as int] == old(t)@[i as int]);
            crate::specs::fast_dwt_q16_mul_bound((a as int + b as int) as i64, factor as i64, (2 * src_bound) as i64, delta_bound);
        }
        t[i] -= ((i64::from(a + b) * i64::from(factor) + 32_768) >> 16) as i32;
        i += 1;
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
        (2 * src_bound as int) * (if lift_9_7_factor(STEP) >= 0 { lift_9_7_factor(STEP) as int } else { -(lift_9_7_factor(STEP) as int) }) + 32768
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
                - (((((left as int + right as int) as i64 * (lift_9_7_factor(STEP) as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
))]
#[inline]
fn lift_9_7_1d<const STEP: u8>(
    target: &mut [i32],
    src: &[i32],
    target_first: bool,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] target_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
) {
    let factor: i32 = match STEP {
        0 => LIFT_0,
        1 => LIFT_1,
        2 => LIFT_2,
        _ => LIFT_3,
    };
    let tn = target.len();
    let sn = src.len();
    if target_first {
        let s0 = src[0];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_q16_mul_bound((s0 as int + s0 as int) as i64, factor as i64, (2 * src_bound) as i64, delta_bound);
        }
        target[0] -= ((i64::from(s0 + s0) * i64::from(factor) + 32_768) >> 16) as i32;
        let mid_end = if tn < sn { tn } else { sn };
        lift_9_7_slice::<STEP>(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
            target_bound,
            src_bound,
            delta_bound,
        );
        if tn > sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_dwt_q16_mul_bound((sl as int + sl as int) as i64, factor as i64, (2 * src_bound) as i64, delta_bound);
            }
            target[tn - 1] -= ((i64::from(sl + sl) * i64::from(factor) + 32_768) >> 16) as i32;
        }
    } else {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        lift_9_7_slice::<STEP>(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
            target_bound,
            src_bound,
            delta_bound,
        );
        if tn == sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_dwt_q16_mul_bound((sl as int + sl as int) as i64, factor as i64, (2 * src_bound) as i64, delta_bound);
            }
            target[tn - 1] -= ((i64::from(sl + sl) * i64::from(factor) + 32_768) >> 16) as i32;
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        -110_000i32 <= FACTOR && FACTOR <= 110_000i32,
        (2 * src_bound as int) * (if FACTOR >= 0 { FACTOR as int } else { -(FACTOR as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|i: int| 0 <= i < s0.len() ==> -src_bound <= #[trigger] s0[i] <= src_bound,
        forall|i: int| 0 <= i < s1.len() ==> -src_bound <= #[trigger] s1[i] <= src_bound,
    ensures
        final(t).len() == old(t).len(),
        forall|i: int| 0 <= i < final(t).len() ==>
            #[trigger] final(t)[i] == (0int
                - (((((s0[i] as int + s1[i] as int) as i64 * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                && -delta_bound <= final(t)[i] <= delta_bound,
))]
#[inline(always)]
fn lift_9_7_from_zero_slice<const FACTOR: i32>(
    t: &mut [i32],
    s0: &[i32],
    s1: &[i32],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
) {
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            0 <= src_bound <= 300_000_000i64,
            0 <= delta_bound <= 600_000_000i64,
            -110_000i32 <= FACTOR && FACTOR <= 110_000i32,
            (2 * src_bound as int) * (if FACTOR >= 0 { FACTOR as int } else { -(FACTOR as int) }) + 32768
                <= (delta_bound as int) * 65536 + 65535,
            forall|k: int| 0 <= k < n ==> -src_bound <= #[trigger] s0[k] <= src_bound,
            forall|k: int| 0 <= k < n ==> -src_bound <= #[trigger] s1[k] <= src_bound,
            forall|k: int| 0 <= k < i ==>
                #[trigger] t@[k] == (0int
                    - (((((s0[k] as int + s1[k] as int) as i64 * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                    && -delta_bound <= t@[k] <= delta_bound,
        decreases n - i,
    ))]
    while i < n {
        let a = s0[i];
        let b = s1[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_q16_mul_bound((a as int + b as int) as i64, FACTOR as i64, (2 * src_bound) as i64, delta_bound);
        }
        t[i] = -(((i64::from(a + b) * i64::from(FACTOR) + 32_768) >> 16) as i32);
        i += 1;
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
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        -110_000i32 <= FACTOR && FACTOR <= 110_000i32,
        (2 * src_bound as int) * (if FACTOR >= 0 { FACTOR as int } else { -(FACTOR as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|i: int| 0 <= i < src.len() ==> -src_bound <= #[trigger] src[i] <= src_bound,
    ensures
        final(target).len() == old(target).len(),
        forall|i: int| 0 <= i < final(target).len() ==>
            -delta_bound <= #[trigger] final(target)[i] <= delta_bound,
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
            #[trigger] final(target)[i] == (0int
                - (((((left as int + right as int) as i64 * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
))]
#[inline]
fn lift_9_7_1d_from_zero<const FACTOR: i32>(
    target: &mut [i32],
    src: &[i32],
    target_first: bool,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
) {
    let tn = target.len();
    let sn = src.len();
    if target_first {
        let s0 = src[0];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_q16_mul_bound((s0 as int + s0 as int) as i64, FACTOR as i64, (2 * src_bound) as i64, delta_bound);
        }
        target[0] = -(((i64::from(s0 + s0) * i64::from(FACTOR) + 32_768) >> 16) as i32);
        let mid_end = if tn < sn { tn } else { sn };
        lift_9_7_from_zero_slice::<FACTOR>(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
            src_bound,
            delta_bound,
        );
        if tn > sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_dwt_q16_mul_bound((sl as int + sl as int) as i64, FACTOR as i64, (2 * src_bound) as i64, delta_bound);
            }
            target[tn - 1] = -(((i64::from(sl + sl) * i64::from(FACTOR) + 32_768) >> 16) as i32);
        }
    } else {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        lift_9_7_from_zero_slice::<FACTOR>(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
            src_bound,
            delta_bound,
        );
        if tn == sn {
            let sl = src[sn - 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_dwt_q16_mul_bound((sl as int + sl as int) as i64, FACTOR as i64, (2 * src_bound) as i64, delta_bound);
            }
            target[tn - 1] = -(((i64::from(sl + sl) * i64::from(FACTOR) + 32_768) >> 16) as i32);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(dst).len() == first.len() + second.len(),
        first.len() == second.len() || first.len() == second.len() + 1,
    ensures
        final(dst).len() == old(dst).len(),
        forall|k: int| 0 <= k < final(dst).len() ==>
            #[trigger] final(dst)[k] == if k % 2 == 0 { first@[k / 2] } else { second@[k / 2] },
))]
#[inline(always)]
fn interleave_pairs_i32(first: &[i32], second: &[i32], dst: &mut [i32]) {
    let pairs = second.len();
    let f = &first[..pairs];
    let s = &second[..pairs];
    let d = &mut dst[..2 * pairs];
    let mut i = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pairs,
            pairs == second.len() && pairs <= first.len(),
            f.len() == pairs && s.len() == pairs && d.len() == 2 * pairs,
            f@ == first@.subrange(0, pairs as int),
            s@ == second@.subrange(0, pairs as int),
            forall|k: int| 0 <= k < 2 * i ==>
                #[trigger] d@[k] == if k % 2 == 0 { first@[k / 2] } else { second@[k / 2] },
        decreases pairs - i,
    ))]
    while i < pairs {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(f@[i as int] == first@[i as int] && s@[i as int] == second@[i as int]);
        }
        d[2 * i] = f[i];
        d[2 * i + 1] = s[i];
        i += 1;
    }
    if first.len() > pairs {
        dst[2 * pairs] = first[pairs];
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
    let w = low.len() + high.len();
    if row_off + w > plane.len() {
        return;
    }
    let dst = &mut plane[row_off..row_off + w];
    if low_first {
        interleave_pairs_i32(low, high, dst);
    } else {
        interleave_pairs_i32(high, low, dst);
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
            && l_sc[i] == (((((l_orig[i] as i64) * (K_LOW as i64) + 32768i64) as i64) >> 16i64) as i32),
        forall|i: int| 0 <= i < h_orig.len() ==> -MAX_9_7_1D_INPUT <= #[trigger] h_orig[i] <= MAX_9_7_1D_INPUT
            && h_sc[i] == (((((h_orig[i] as i64) * (K_HIGH as i64) + 32768i64) as i64) >> 16i64) as i32),
        forall|i: int| 0 <= i < l_sc.len() ==> -83_000_000i32 <= #[trigger] l_sc[i] <= 83_000_000i32,
        forall|i: int| 0 <= i < h_sc.len() ==> -55_000_000i32 <= #[trigger] h_sc[i] <= 55_000_000i32,
        forall|i: int| 0 <= i < l1.len() ==> -132_000_000i32 <= #[trigger] l1[i] <= 132_000_000i32,
        forall|i: int| 0 <= i < h1.len() ==> -289_000_000i32 <= #[trigger] h1[i] <= 289_000_000i32,
        forall|i: int| 0 <= i < l2.len() ==> -163_000_000i32 <= #[trigger] l2[i] <= 163_000_000i32,
        forall|i: int| 0 <= i < h2.len() ==> -807_000_000i32 <= #[trigger] h2[i] <= 807_000_000i32,
        forall|i: int| 0 <= i < l1.len() ==> {
            let nl = if low_first { if i == 0 { 0int } else { i - 1 } } else { i };
            let nr = if low_first { if i < h_sc.len() { i } else { h_sc.len() as int - 1 } } else { if i + 1 < h_sc.len() { i + 1 } else { h_sc.len() as int - 1 } };
            #[trigger] l1[i] == (l_sc[i] as int - (((((h_sc[nl] as int + h_sc[nr] as int) as i64 * (LIFT_0 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|i: int| 0 <= i < h1.len() ==> {
            let nl = if !low_first { if i == 0 { 0int } else { i - 1 } } else { i };
            let nr = if !low_first { if i < l1.len() { i } else { l1.len() as int - 1 } } else { if i + 1 < l1.len() { i + 1 } else { l1.len() as int - 1 } };
            #[trigger] h1[i] == (h_sc[i] as int - (((((l1[nl] as int + l1[nr] as int) as i64 * (LIFT_1 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|i: int| 0 <= i < l2.len() ==> {
            let nl = if low_first { if i == 0 { 0int } else { i - 1 } } else { i };
            let nr = if low_first { if i < h1.len() { i } else { h1.len() as int - 1 } } else { if i + 1 < h1.len() { i + 1 } else { h1.len() as int - 1 } };
            #[trigger] l2[i] == (l1[i] as int - (((((h1[nl] as int + h1[nr] as int) as i64 * (LIFT_2 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|i: int| 0 <= i < h2.len() ==> {
            let nl = if !low_first { if i == 0 { 0int } else { i - 1 } } else { i };
            let nr = if !low_first { if i < l2.len() { i } else { l2.len() as int - 1 } } else { if i + 1 < l2.len() { i + 1 } else { l2.len() as int - 1 } };
            #[trigger] h2[i] == (h1[i] as int - (((((l2[nl] as int + l2[nr] as int) as i64 * (LIFT_3 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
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
    crate::specs::fast_dwt_9_7_lift_step(l_sc, h_sc, l1, h_sc, low_first, true, LIFT_0 as i64, 83_000_000, 55_000_000, 49_000_000, 132_000_000);
    crate::specs::fast_dwt_9_7_lift_step(l1, h_sc, l1, h1, low_first, false, LIFT_1 as i64, 55_000_000, 132_000_000, 234_000_000, 289_000_000);
    crate::specs::fast_dwt_9_7_lift_step(l1, h1, l2, h1, low_first, true, LIFT_2 as i64, 132_000_000, 289_000_000, 31_000_000, 163_000_000);
    crate::specs::fast_dwt_9_7_lift_step(l2, h1, l2, h2, low_first, false, LIFT_3 as i64, 289_000_000, 163_000_000, 518_000_000, 807_000_000);
}
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(30), verus_spec(result =>
    requires
        row_off + lw + hw <= old(plane).len(),
        lw + hw >= 2,
        lw == if low_first { ((lw + hw) / 2 + (lw + hw) % 2) as int } else { ((lw + hw) / 2) as int },
        l_buf.len() == lw,
        h_buf.len() == hw,
        !high_nz ==> forall|k: int| 0 <= k < hw ==> #[trigger] old(plane)[(row_off + lw) as int + k] == 0i32,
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
    high_nz: bool,
    l_buf: &mut [i32],
    h_buf: &mut [i32],
) -> bool {
    let w = lw + hw;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost l_orig = plane@.subrange(row_off as int, (row_off + lw) as int);
        let ghost h_orig = plane@.subrange((row_off + lw) as int, (row_off + w) as int);
    }
    if !copy_scale_checked_9_7::<K_LOW>(&plane[row_off..row_off + lw], l_buf) {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost l_sc = l_buf@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < l_buf.len() implies -83_000_000i32 <= #[trigger] l_buf@[i] <= 83_000_000i32 by {
            let v = l_orig[i];
            crate::specs::fast_dwt_q16_mul_bound(v as i64, K_LOW as i64, MAX_9_7_1D_INPUT as i64, 83_000_000i64);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost h_sc: Seq<i32>;
        let ghost l1: Seq<i32>;
    }
    if high_nz {
        if !copy_scale_checked_9_7::<K_HIGH>(&plane[row_off + lw..row_off + w], h_buf) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            h_sc = h_buf@;
            assert forall|i: int| 0 <= i < h_buf.len() implies -55_000_000i32 <= #[trigger] h_buf@[i] <= 55_000_000i32 by {
                let v = h_orig[i];
                crate::specs::fast_dwt_q16_mul_bound(v as i64, K_HIGH as i64, MAX_9_7_1D_INPUT as i64, 55_000_000i64);
            }
        }
        lift_9_7_1d::<0>(l_buf, h_buf, low_first, 83_000_000, 55_000_000, 49_000_000);
        #[cfg(verus_keep_ghost)]
        proof! { l1 = l_buf@; }
        lift_9_7_1d::<1>(
            h_buf,
            l_buf,
            !low_first,
            55_000_000,
            132_000_000,
            234_000_000,
        );
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < hw implies #[trigger] h_orig[k] == 0i32 by {
                assert(plane@[(row_off + lw) as int + k] == 0i32);
            }
            h_sc = Seq::new(hw as nat, |_i: int| 0i32);
            l1 = l_sc;
            crate::specs::fast_dwt_q16_mul_zero(K_HIGH);
            crate::specs::fast_dwt_q16_mul_zero(LIFT_0);
        }
        lift_9_7_1d_from_zero::<LIFT_1>(h_buf, l_buf, !low_first, 132_000_000, 234_000_000);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost h1 = h_buf@; }
    lift_9_7_1d::<2>(
        l_buf,
        h_buf,
        low_first,
        132_000_000,
        289_000_000,
        31_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost l2 = l_buf@; }
    lift_9_7_1d::<3>(
        h_buf,
        l_buf,
        !low_first,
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

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(30), verus_spec(result =>
    requires
        row_off + lw + hw <= old(plane).len(),
        lw + hw >= 2,
        lw == if low_first { ((lw + hw) / 2 + (lw + hw) % 2) as int } else { ((lw + hw) / 2) as int },
        l_buf.len() == lw,
        h_buf.len() == hw,
        !high_nz ==> forall|k: int| 0 <= k < hw ==> #[trigger] old(plane)[(row_off + lw) as int + k] == 0i32,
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
    high_nz: bool,
    l_buf: &mut [i32],
    h_buf: &mut [i32],
) -> bool {
    let w = lw + hw;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost l_orig = plane@.subrange(row_off as int, (row_off + lw) as int);
        let ghost h_orig = plane@.subrange((row_off + lw) as int, (row_off + w) as int);
    }
    if !copy_checked_5_3_i32(&plane[row_off..row_off + lw], l_buf) {
        return false;
    }
    if high_nz {
        if !copy_checked_5_3_i32(&plane[row_off + lw..row_off + w], h_buf) {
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
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < hw implies #[trigger] h_orig[k] == 0i32 by {
                assert(plane@[(row_off + lw) as int + k] == 0i32);
            }
            assert((2i32 >> 2i32) == 0i32) by(bit_vector);
            crate::specs::fast_dwt_interleave_matches(l_orig, h_orig, low_first);
            crate::specs::fast_dwt_5_3_update_step(l_orig, h_orig, l_orig, low_first);
        }
        lift_5_3_predict_1d_from_zero(h_buf, l_buf, low_first);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost h1 = h_buf@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_5_3_predict_step(l_orig, h_orig, h1, low_first);
        }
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
        !high_nz ==> forall|k: int| 0 <= k < hw ==> #[trigger] old(plane)[(row_off + lw) as int + k] == 0i32,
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
    high_nz: bool,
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
        dwt_row_9_7_i32(plane, row_off, lw, hw, low_first, high_nz, l_buf, h_buf)
    } else {
        dwt_row_5_3_i32(plane, row_off, lw, hw, low_first, high_nz, l_buf, h_buf)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn strip16_col(strip: Seq<[i32; STRIP_WIDTH]>, c: int) -> Seq<i32> {
        Seq::new(strip.len(), |r: int| strip[r][c])
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        forall|c: int| 0 <= c < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] old(dst)@[c] <= 134_217_728i32,
        forall|c: int| 0 <= c < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] left@[c] <= 134_217_728i32,
        forall|c: int| 0 <= c < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] right@[c] <= 134_217_728i32,
    ensures
        forall|c: int| 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(dst)@[c]
                == (old(dst)@[c] as int
                    - ((((left@[c] as int) + (right@[c] as int) + 2) as i32) >> 2i32) as int) as i32
                && -210_000_000i32 <= final(dst)@[c] <= 210_000_000i32,
))]
#[inline(always)]
fn strip16_row_5_3_update(
    dst: &mut [i32; STRIP_WIDTH],
    left: &[i32; STRIP_WIDTH],
    right: &[i32; STRIP_WIDTH],
) {
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= STRIP_WIDTH,
            forall|col: int| 0 <= col < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] left@[col] <= 134_217_728i32,
            forall|col: int| 0 <= col < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] right@[col] <= 134_217_728i32,
            forall|col: int| 0 <= col < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] old(dst)@[col] <= 134_217_728i32,
            forall|col: int| c <= col < STRIP_WIDTH ==> dst@[col] == #[trigger] old(dst)@[col],
            forall|col: int| 0 <= col < c ==>
                #[trigger] dst@[col]
                    == (old(dst)@[col] as int
                        - ((((left@[col] as int) + (right@[col] as int) + 2) as i32) >> 2i32) as int) as i32
                    && -210_000_000i32 <= dst@[col] <= 210_000_000i32,
        decreases STRIP_WIDTH - c,
    ))]
    while c < STRIP_WIDTH {
        let a = left[c];
        let b = right[c];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(dst@[c as int] == old(dst)@[c as int]);
            crate::specs::fast_dwt_5_3_update_bound(a, b);
        }
        dst[c] -= (a + b + 2) >> 2;
        c += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        forall|r: int, c: int| 0 <= r < old(t).len() && 0 <= c < STRIP_WIDTH ==>
            -134_217_728i32 <= #[trigger] old(t)[r][c] <= 134_217_728i32,
        forall|r: int, c: int| 0 <= r < s0.len() && 0 <= c < STRIP_WIDTH ==>
            -134_217_728i32 <= #[trigger] s0[r][c] <= 134_217_728i32,
        forall|r: int, c: int| 0 <= r < s1.len() && 0 <= c < STRIP_WIDTH ==>
            -134_217_728i32 <= #[trigger] s1[r][c] <= 134_217_728i32,
    ensures
        final(t).len() == old(t).len(),
        forall|r: int, c: int| 0 <= r < final(t).len() && 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(t)[r][c]
                == (old(t)[r][c] as int
                    - ((((s0[r][c] as int) + (s1[r][c] as int) + 2) as i32) >> 2i32) as int) as i32
                && -210_000_000i32 <= final(t)[r][c] <= 210_000_000i32,
))]
#[inline(always)]
fn strip16_slice_5_3_update(
    t: &mut [[i32; STRIP_WIDTH]],
    s0: &[[i32; STRIP_WIDTH]],
    s1: &[[i32; STRIP_WIDTH]],
) {
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] s0@[row][c] <= 134_217_728i32,
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] s1@[row][c] <= 134_217_728i32,
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] old(t)@[row][c] <= 134_217_728i32,
            forall|row: int| r <= row < n ==> t@[row] == #[trigger] old(t)@[row],
            forall|row: int, c: int| 0 <= row < r && 0 <= c < STRIP_WIDTH ==>
                #[trigger] t@[row][c]
                    == (old(t)@[row][c] as int
                        - ((((s0@[row][c] as int) + (s1@[row][c] as int) + 2) as i32) >> 2i32) as int) as i32
                    && -210_000_000i32 <= t@[row][c] <= 210_000_000i32,
        decreases n - r,
    ))]
    while r < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev = t@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(t@[r as int] == old(t)@[r as int]);
        }
        strip16_row_5_3_update(&mut t[r], &s0[r], &s1[r]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|row: int, col: int| 0 <= row < r + 1 && 0 <= col < STRIP_WIDTH implies
                #[trigger] t@[row][col]
                    == (old(t)@[row][col] as int
                        - ((((s0@[row][col] as int) + (s1@[row][col] as int) + 2) as i32) >> 2i32) as int) as i32
                    && -210_000_000i32 <= t@[row][col] <= 210_000_000i32 by {
                if row < r as int {
                    assert(t@[row] == prev[row]);
                }
            }
        }
        r += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        target.len() + src.len() >= 2 && target.len() + src.len() <= usize::MAX,
        target.len() == if target_first {
            (target.len() + src.len()) / 2 + (target.len() + src.len()) % 2
        } else {
            (target.len() + src.len()) / 2
        },
        forall|r: int, c: int| 0 <= r < old(target).len() && 0 <= c < STRIP_WIDTH ==>
            -134_217_728i32 <= #[trigger] old(target)[r][c] <= 134_217_728i32,
        forall|r: int, c: int| 0 <= r < src.len() && 0 <= c < STRIP_WIDTH ==>
            -134_217_728i32 <= #[trigger] src[r][c] <= 134_217_728i32,
    ensures
        final(target).len() == old(target).len(),
        forall|r: int, c: int| 0 <= r < final(target).len() && 0 <= c < STRIP_WIDTH ==> {
            let tn = old(target).len();
            let sn = src.len();
            let rl = if target_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if target_first { if r < sn { r } else { sn as int - 1 } } else { if r + 1 < sn { r + 1 } else { sn as int - 1 } };
            #[trigger] final(target)[r][c]
                == (old(target)[r][c] as int
                    - ((((src[rl][c] as int) + (src[rr][c] as int) + 2) as i32) >> 2i32) as int) as i32
                && -210_000_000i32 <= final(target)[r][c] <= 210_000_000i32
        },
))]
#[inline]
fn strip16_lift_5_3_update(
    target: &mut [[i32; STRIP_WIDTH]],
    src: &[[i32; STRIP_WIDTH]],
    target_first: bool,
) {
    let tn = target.len();
    let sn = src.len();
    if target_first {
        strip16_row_5_3_update(&mut target[0], &src[0], &src[0]);
        let mid_end = if tn < sn { tn } else { sn };
        strip16_slice_5_3_update(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
        );
        if tn > sn {
            strip16_row_5_3_update(&mut target[tn - 1], &src[sn - 1], &src[sn - 1]);
        }
    } else {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        strip16_slice_5_3_update(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
        );
        if tn == sn {
            strip16_row_5_3_update(&mut target[tn - 1], &src[sn - 1], &src[sn - 1]);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        forall|c: int| 0 <= c < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] old(dst)@[c] <= 134_217_728i32,
        forall|c: int| 0 <= c < STRIP_WIDTH ==> -210_000_000i32 <= #[trigger] left@[c] <= 210_000_000i32,
        forall|c: int| 0 <= c < STRIP_WIDTH ==> -210_000_000i32 <= #[trigger] right@[c] <= 210_000_000i32,
    ensures
        forall|c: int| 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(dst)@[c]
                == (old(dst)@[c] as int
                    + ((((left@[c] as int) + (right@[c] as int)) as i32) >> 1i32) as int) as i32,
))]
#[inline(always)]
fn strip16_row_5_3_predict(
    dst: &mut [i32; STRIP_WIDTH],
    left: &[i32; STRIP_WIDTH],
    right: &[i32; STRIP_WIDTH],
) {
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= STRIP_WIDTH,
            forall|col: int| 0 <= col < STRIP_WIDTH ==> -210_000_000i32 <= #[trigger] left@[col] <= 210_000_000i32,
            forall|col: int| 0 <= col < STRIP_WIDTH ==> -210_000_000i32 <= #[trigger] right@[col] <= 210_000_000i32,
            forall|col: int| 0 <= col < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] old(dst)@[col] <= 134_217_728i32,
            forall|col: int| c <= col < STRIP_WIDTH ==> dst@[col] == #[trigger] old(dst)@[col],
            forall|col: int| 0 <= col < c ==>
                #[trigger] dst@[col]
                    == (old(dst)@[col] as int
                        + ((((left@[col] as int) + (right@[col] as int)) as i32) >> 1i32) as int) as i32,
        decreases STRIP_WIDTH - c,
    ))]
    while c < STRIP_WIDTH {
        let a = left[c];
        let b = right[c];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(dst@[c as int] == old(dst)@[c as int]);
            crate::specs::fast_dwt_5_3_predict_bound(a, b);
        }
        dst[c] += (a + b) >> 1;
        c += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        forall|r: int, c: int| 0 <= r < old(t).len() && 0 <= c < STRIP_WIDTH ==>
            -134_217_728i32 <= #[trigger] old(t)[r][c] <= 134_217_728i32,
        forall|r: int, c: int| 0 <= r < s0.len() && 0 <= c < STRIP_WIDTH ==>
            -210_000_000i32 <= #[trigger] s0[r][c] <= 210_000_000i32,
        forall|r: int, c: int| 0 <= r < s1.len() && 0 <= c < STRIP_WIDTH ==>
            -210_000_000i32 <= #[trigger] s1[r][c] <= 210_000_000i32,
    ensures
        final(t).len() == old(t).len(),
        forall|r: int, c: int| 0 <= r < final(t).len() && 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(t)[r][c]
                == (old(t)[r][c] as int
                    + ((((s0[r][c] as int) + (s1[r][c] as int)) as i32) >> 1i32) as int) as i32,
))]
#[inline(always)]
fn strip16_slice_5_3_predict(
    t: &mut [[i32; STRIP_WIDTH]],
    s0: &[[i32; STRIP_WIDTH]],
    s1: &[[i32; STRIP_WIDTH]],
) {
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==> -210_000_000i32 <= #[trigger] s0@[row][c] <= 210_000_000i32,
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==> -210_000_000i32 <= #[trigger] s1@[row][c] <= 210_000_000i32,
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==> -134_217_728i32 <= #[trigger] old(t)@[row][c] <= 134_217_728i32,
            forall|row: int| r <= row < n ==> t@[row] == #[trigger] old(t)@[row],
            forall|row: int, c: int| 0 <= row < r && 0 <= c < STRIP_WIDTH ==>
                #[trigger] t@[row][c]
                    == (old(t)@[row][c] as int
                        + ((((s0@[row][c] as int) + (s1@[row][c] as int)) as i32) >> 1i32) as int) as i32,
        decreases n - r,
    ))]
    while r < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev = t@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(t@[r as int] == old(t)@[r as int]);
        }
        strip16_row_5_3_predict(&mut t[r], &s0[r], &s1[r]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|row: int, col: int| 0 <= row < r + 1 && 0 <= col < STRIP_WIDTH implies
                #[trigger] t@[row][col]
                    == (old(t)@[row][col] as int
                        + ((((s0@[row][col] as int) + (s1@[row][col] as int)) as i32) >> 1i32) as int) as i32 by {
                if row < r as int {
                    assert(t@[row] == prev[row]);
                }
            }
        }
        r += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        target.len() + src.len() >= 2 && target.len() + src.len() <= usize::MAX,
        src.len() == if low_first {
            (target.len() + src.len()) / 2 + (target.len() + src.len()) % 2
        } else {
            (target.len() + src.len()) / 2
        },
        forall|r: int, c: int| 0 <= r < old(target).len() && 0 <= c < STRIP_WIDTH ==>
            -134_217_728i32 <= #[trigger] old(target)[r][c] <= 134_217_728i32,
        forall|r: int, c: int| 0 <= r < src.len() && 0 <= c < STRIP_WIDTH ==>
            -210_000_000i32 <= #[trigger] src[r][c] <= 210_000_000i32,
    ensures
        final(target).len() == old(target).len(),
        forall|r: int, c: int| 0 <= r < final(target).len() && 0 <= c < STRIP_WIDTH ==> {
            let sn = src.len();
            let rl = if low_first { r } else { if r == 0 { 0int } else { r - 1 } };
            let rr = if low_first { if r + 1 < sn { r + 1 } else { sn as int - 1 } } else { if r < sn { r } else { sn as int - 1 } };
            #[trigger] final(target)[r][c]
                == (old(target)[r][c] as int
                    + ((((src[rl][c] as int) + (src[rr][c] as int)) as i32) >> 1i32) as int) as i32
        },
))]
#[inline]
fn strip16_lift_5_3_predict(
    target: &mut [[i32; STRIP_WIDTH]],
    src: &[[i32; STRIP_WIDTH]],
    low_first: bool,
) {
    let tn = target.len();
    let sn = src.len();
    if low_first {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        strip16_slice_5_3_predict(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
        );
        if tn == sn {
            strip16_row_5_3_predict(&mut target[tn - 1], &src[sn - 1], &src[sn - 1]);
        }
    } else {
        strip16_row_5_3_predict(&mut target[0], &src[0], &src[0]);
        let mid_end = if tn < sn { tn } else { sn };
        strip16_slice_5_3_predict(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
        );
        if tn > sn {
            strip16_row_5_3_predict(&mut target[tn - 1], &src[sn - 1], &src[sn - 1]);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        forall|c: int| 0 <= c < STRIP_WIDTH ==>
            -210_000_000i32 <= #[trigger] left@[c] <= 210_000_000i32
                && -210_000_000i32 <= right@[c] <= 210_000_000i32,
    ensures
        forall|c: int| 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(dst)@[c]
                == ((((left@[c] as int) + (right@[c] as int)) as i32) >> 1i32),
))]
#[inline(always)]
fn strip16_row_5_3_predict_from_zero(
    dst: &mut [i32; STRIP_WIDTH],
    left: &[i32; STRIP_WIDTH],
    right: &[i32; STRIP_WIDTH],
) {
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= STRIP_WIDTH,
            forall|col: int| 0 <= col < STRIP_WIDTH ==>
                -210_000_000i32 <= #[trigger] left@[col] <= 210_000_000i32
                    && -210_000_000i32 <= right@[col] <= 210_000_000i32,
            forall|col: int| 0 <= col < c ==>
                #[trigger] dst@[col]
                    == ((((left@[col] as int) + (right@[col] as int)) as i32) >> 1i32),
        decreases STRIP_WIDTH - c,
    ))]
    while c < STRIP_WIDTH {
        let a = left[c];
        let b = right[c];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_5_3_predict_bound(a, b);
        }
        dst[c] = (a + b) >> 1;
        c += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        forall|r: int, c: int| 0 <= r < s0.len() && 0 <= c < STRIP_WIDTH ==>
            -210_000_000i32 <= #[trigger] s0[r][c] <= 210_000_000i32,
        forall|r: int, c: int| 0 <= r < s1.len() && 0 <= c < STRIP_WIDTH ==>
            -210_000_000i32 <= #[trigger] s1[r][c] <= 210_000_000i32,
    ensures
        final(t).len() == old(t).len(),
        forall|r: int, c: int| 0 <= r < final(t).len() && 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(t)[r][c]
                == ((((s0[r][c] as int) + (s1[r][c] as int)) as i32) >> 1i32),
))]
#[inline(always)]
fn strip16_slice_5_3_predict_from_zero(
    t: &mut [[i32; STRIP_WIDTH]],
    s0: &[[i32; STRIP_WIDTH]],
    s1: &[[i32; STRIP_WIDTH]],
) {
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==>
                -210_000_000i32 <= #[trigger] s0@[row][c] <= 210_000_000i32
                    && -210_000_000i32 <= s1@[row][c] <= 210_000_000i32,
            forall|row: int, c: int| 0 <= row < r && 0 <= c < STRIP_WIDTH ==>
                #[trigger] t@[row][c]
                    == ((((s0@[row][c] as int) + (s1@[row][c] as int)) as i32) >> 1i32),
        decreases n - r,
    ))]
    while r < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev = t@; }
        strip16_row_5_3_predict_from_zero(&mut t[r], &s0[r], &s1[r]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|row: int, col: int| 0 <= row < r + 1 && 0 <= col < STRIP_WIDTH implies
                #[trigger] t@[row][col]
                    == ((((s0@[row][col] as int) + (s1@[row][col] as int)) as i32) >> 1i32) by {
                if row < r as int {
                    assert(t@[row] == prev[row]);
                }
            }
        }
        r += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        target.len() + src.len() >= 2 && target.len() + src.len() <= usize::MAX,
        src.len() == if low_first {
            (target.len() + src.len()) / 2 + (target.len() + src.len()) % 2
        } else {
            (target.len() + src.len()) / 2
        },
        forall|r: int, c: int| 0 <= r < src.len() && 0 <= c < STRIP_WIDTH ==>
            -210_000_000i32 <= #[trigger] src[r][c] <= 210_000_000i32,
    ensures
        final(target).len() == old(target).len(),
        forall|r: int, c: int| 0 <= r < final(target).len() && 0 <= c < STRIP_WIDTH ==> {
            let sn = src.len();
            let rl = if low_first { r } else { if r == 0 { 0int } else { r - 1 } };
            let rr = if low_first { if r + 1 < sn { r + 1 } else { sn as int - 1 } } else { if r < sn { r } else { sn as int - 1 } };
            #[trigger] final(target)[r][c]
                == ((((src[rl][c] as int) + (src[rr][c] as int)) as i32) >> 1i32)
        },
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(25))]
#[inline]
fn strip16_lift_5_3_predict_from_zero(
    target: &mut [[i32; STRIP_WIDTH]],
    src: &[[i32; STRIP_WIDTH]],
    low_first: bool,
) {
    let tn = target.len();
    let sn = src.len();
    if low_first {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        strip16_slice_5_3_predict_from_zero(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
        );
        if tn == sn {
            strip16_row_5_3_predict_from_zero(&mut target[tn - 1], &src[sn - 1], &src[sn - 1]);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|r: int, c: int| 0 <= r < target.len() && 0 <= c < STRIP_WIDTH implies {
                let rl = r;
                let rr = if r + 1 < src.len() { r + 1 } else { src.len() - 1 };
                #[trigger] target[r][c]
                    == ((((src[rl][c] as int) + (src[rr][c] as int)) as i32) >> 1i32)
            } by {
                if r < mid_end {
                    assert(target[r][c] == ((((src[r][c] as int) + (src[r + 1][c] as int)) as i32) >> 1i32));
                } else {
                    assert(tn == sn && r == tn - 1);
                }
            }
        }
    } else {
        strip16_row_5_3_predict_from_zero(&mut target[0], &src[0], &src[0]);
        let mid_end = if tn < sn { tn } else { sn };
        strip16_slice_5_3_predict_from_zero(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
        );
        if tn > sn {
            strip16_row_5_3_predict_from_zero(&mut target[tn - 1], &src[sn - 1], &src[sn - 1]);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|r: int, c: int| 0 <= r < target.len() && 0 <= c < STRIP_WIDTH implies {
                let rl = if r > 0 { r - 1 } else { 0 };
                let rr = if r < src.len() { r } else { src.len() - 1 };
                #[trigger] target[r][c]
                    == ((((src[rl][c] as int) + (src[rr][c] as int)) as i32) >> 1i32)
            } by {
                if r == 0 {
                } else if r < mid_end {
                    let k = r - 1;
                    assert(target[r][c] == ((((src[k][c] as int) + (src[k + 1][c] as int)) as i32) >> 1i32));
                } else {
                    assert(tn > sn && r == tn - 1);
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        0 <= target_bound <= 300_000_000i64,
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        0 <= out_bound <= 1_000_000_000i64,
        target_bound + delta_bound <= out_bound,
        (2 * src_bound as int) * (if lift_9_7_factor(STEP) >= 0 { lift_9_7_factor(STEP) as int } else { -(lift_9_7_factor(STEP) as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|c: int| 0 <= c < STRIP_WIDTH ==> -target_bound <= #[trigger] old(dst)@[c] <= target_bound,
        forall|c: int| 0 <= c < STRIP_WIDTH ==> -src_bound <= #[trigger] left@[c] <= src_bound,
        forall|c: int| 0 <= c < STRIP_WIDTH ==> -src_bound <= #[trigger] right@[c] <= src_bound,
    ensures
        forall|c: int| 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(dst)@[c]
                == (old(dst)@[c] as int
                    - (((((left@[c] as int + right@[c] as int) as i64 * (lift_9_7_factor(STEP) as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                && -out_bound <= final(dst)@[c] <= out_bound,
))]
#[inline(always)]
fn strip16_row_9_7<const STEP: u8>(
    dst: &mut [i32; STRIP_WIDTH],
    left: &[i32; STRIP_WIDTH],
    right: &[i32; STRIP_WIDTH],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] target_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_bound: i64,
) {
    let factor: i32 = match STEP {
        0 => LIFT_0,
        1 => LIFT_1,
        2 => LIFT_2,
        _ => LIFT_3,
    };
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= STRIP_WIDTH,
            factor == lift_9_7_factor(STEP),
            0 <= target_bound <= 300_000_000i64,
            0 <= src_bound <= 300_000_000i64,
            0 <= delta_bound <= 600_000_000i64,
            0 <= out_bound <= 1_000_000_000i64,
            target_bound + delta_bound <= out_bound,
            (2 * src_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
                <= (delta_bound as int) * 65536 + 65535,
            forall|col: int| 0 <= col < STRIP_WIDTH ==> -src_bound <= #[trigger] left@[col] <= src_bound,
            forall|col: int| 0 <= col < STRIP_WIDTH ==> -src_bound <= #[trigger] right@[col] <= src_bound,
            forall|col: int| 0 <= col < STRIP_WIDTH ==> -target_bound <= #[trigger] old(dst)@[col] <= target_bound,
            forall|col: int| c <= col < STRIP_WIDTH ==> dst@[col] == #[trigger] old(dst)@[col],
            forall|col: int| 0 <= col < c ==>
                #[trigger] dst@[col]
                    == (old(dst)@[col] as int
                        - (((((left@[col] as int + right@[col] as int) as i64 * (factor as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                    && -out_bound <= dst@[col] <= out_bound,
        decreases STRIP_WIDTH - c,
    ))]
    while c < STRIP_WIDTH {
        let a = left[c];
        let b = right[c];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(dst@[c as int] == old(dst)@[c as int]);
            crate::specs::fast_dwt_q16_mul_bound((a as int + b as int) as i64, factor as i64, (2 * src_bound) as i64, delta_bound);
        }
        dst[c] -= ((i64::from(a + b) * i64::from(factor) + 32_768) >> 16) as i32;
        c += 1;
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        0 <= target_bound <= 300_000_000i64,
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        0 <= out_bound <= 1_000_000_000i64,
        target_bound + delta_bound <= out_bound,
        (2 * src_bound as int) * (if lift_9_7_factor(STEP) >= 0 { lift_9_7_factor(STEP) as int } else { -(lift_9_7_factor(STEP) as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|r: int, c: int| 0 <= r < old(t).len() && 0 <= c < STRIP_WIDTH ==>
            -target_bound <= #[trigger] old(t)[r][c] <= target_bound,
        forall|r: int, c: int| 0 <= r < s0.len() && 0 <= c < STRIP_WIDTH ==>
            -src_bound <= #[trigger] s0[r][c] <= src_bound,
        forall|r: int, c: int| 0 <= r < s1.len() && 0 <= c < STRIP_WIDTH ==>
            -src_bound <= #[trigger] s1[r][c] <= src_bound,
    ensures
        final(t).len() == old(t).len(),
        forall|r: int, c: int| 0 <= r < final(t).len() && 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(t)[r][c]
                == (old(t)[r][c] as int
                    - (((((s0[r][c] as int + s1[r][c] as int) as i64 * (lift_9_7_factor(STEP) as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                && -out_bound <= final(t)[r][c] <= out_bound,
))]
#[inline(always)]
fn strip16_slice_9_7<const STEP: u8>(
    t: &mut [[i32; STRIP_WIDTH]],
    s0: &[[i32; STRIP_WIDTH]],
    s1: &[[i32; STRIP_WIDTH]],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] target_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_bound: i64,
) {
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            0 <= target_bound <= 300_000_000i64,
            0 <= src_bound <= 300_000_000i64,
            0 <= delta_bound <= 600_000_000i64,
            0 <= out_bound <= 1_000_000_000i64,
            target_bound + delta_bound <= out_bound,
            (2 * src_bound as int) * (if lift_9_7_factor(STEP) >= 0 { lift_9_7_factor(STEP) as int } else { -(lift_9_7_factor(STEP) as int) }) + 32768
                <= (delta_bound as int) * 65536 + 65535,
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==> -src_bound <= #[trigger] s0@[row][c] <= src_bound,
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==> -src_bound <= #[trigger] s1@[row][c] <= src_bound,
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==> -target_bound <= #[trigger] old(t)@[row][c] <= target_bound,
            forall|row: int| r <= row < n ==> t@[row] == #[trigger] old(t)@[row],
            forall|row: int, c: int| 0 <= row < r && 0 <= c < STRIP_WIDTH ==>
                #[trigger] t@[row][c]
                    == (old(t)@[row][c] as int
                        - (((((s0@[row][c] as int + s1@[row][c] as int) as i64 * (lift_9_7_factor(STEP) as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                    && -out_bound <= t@[row][c] <= out_bound,
        decreases n - r,
    ))]
    while r < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev = t@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(t@[r as int] == old(t)@[r as int]);
        }
        strip16_row_9_7::<STEP>(
            &mut t[r],
            &s0[r],
            &s1[r],
            target_bound,
            src_bound,
            delta_bound,
            out_bound,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|row: int, col: int| 0 <= row < r + 1 && 0 <= col < STRIP_WIDTH implies
                #[trigger] t@[row][col]
                    == (old(t)@[row][col] as int
                        - (((((s0@[row][col] as int + s1@[row][col] as int) as i64 * (lift_9_7_factor(STEP) as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                    && -out_bound <= t@[row][col] <= out_bound by {
                if row < r as int {
                    assert(t@[row] == prev[row]);
                }
            }
        }
        r += 1;
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        target.len() + src.len() >= 2 && target.len() + src.len() <= usize::MAX,
        target.len() == if target_first {
            (target.len() + src.len()) / 2 + (target.len() + src.len()) % 2
        } else {
            (target.len() + src.len()) / 2
        },
        0 <= target_bound <= 300_000_000i64,
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        0 <= out_bound <= 1_000_000_000i64,
        target_bound + delta_bound <= out_bound,
        (2 * src_bound as int) * (if lift_9_7_factor(STEP) >= 0 { lift_9_7_factor(STEP) as int } else { -(lift_9_7_factor(STEP) as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|r: int, c: int| 0 <= r < old(target).len() && 0 <= c < STRIP_WIDTH ==>
            -target_bound <= #[trigger] old(target)[r][c] <= target_bound,
        forall|r: int, c: int| 0 <= r < src.len() && 0 <= c < STRIP_WIDTH ==>
            -src_bound <= #[trigger] src[r][c] <= src_bound,
    ensures
        final(target).len() == old(target).len(),
        forall|r: int, c: int| 0 <= r < final(target).len() && 0 <= c < STRIP_WIDTH ==> {
            let sn = src.len();
            let rl = if target_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if target_first { if r < sn { r } else { sn as int - 1 } } else { if r + 1 < sn { r + 1 } else { sn as int - 1 } };
            #[trigger] final(target)[r][c]
                == (old(target)[r][c] as int
                    - (((((src[rl][c] as int + src[rr][c] as int) as i64 * (lift_9_7_factor(STEP) as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                && -out_bound <= final(target)[r][c] <= out_bound
        },
))]
#[inline]
fn strip16_lift_9_7<const STEP: u8>(
    target: &mut [[i32; STRIP_WIDTH]],
    src: &[[i32; STRIP_WIDTH]],
    target_first: bool,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] target_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_bound: i64,
) {
    let tn = target.len();
    let sn = src.len();
    if target_first {
        strip16_row_9_7::<STEP>(
            &mut target[0],
            &src[0],
            &src[0],
            target_bound,
            src_bound,
            delta_bound,
            out_bound,
        );
        let mid_end = if tn < sn { tn } else { sn };
        strip16_slice_9_7::<STEP>(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
            target_bound,
            src_bound,
            delta_bound,
            out_bound,
        );
        if tn > sn {
            strip16_row_9_7::<STEP>(
                &mut target[tn - 1],
                &src[sn - 1],
                &src[sn - 1],
                target_bound,
                src_bound,
                delta_bound,
                out_bound,
            );
        }
    } else {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        strip16_slice_9_7::<STEP>(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
            target_bound,
            src_bound,
            delta_bound,
            out_bound,
        );
        if tn == sn {
            strip16_row_9_7::<STEP>(
                &mut target[tn - 1],
                &src[sn - 1],
                &src[sn - 1],
                target_bound,
                src_bound,
                delta_bound,
                out_bound,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        0 <= out_bound <= 1_000_000_000i64,
        delta_bound <= out_bound,
        -110_000i32 <= FACTOR && FACTOR <= 110_000i32,
        (2 * src_bound as int) * (if FACTOR >= 0 { FACTOR as int } else { -(FACTOR as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|c: int| 0 <= c < STRIP_WIDTH ==>
            -src_bound <= #[trigger] left@[c] <= src_bound
                && -src_bound <= right@[c] <= src_bound,
    ensures
        forall|c: int| 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(dst)@[c]
                == (0int
                    - (((((left@[c] as int + right@[c] as int) as i64 * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                && -out_bound <= final(dst)@[c] <= out_bound,
))]
#[inline(always)]
fn strip16_row_9_7_from_zero<const FACTOR: i32>(
    dst: &mut [i32; STRIP_WIDTH],
    left: &[i32; STRIP_WIDTH],
    right: &[i32; STRIP_WIDTH],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_bound: i64,
) {
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= STRIP_WIDTH,
            0 <= src_bound <= 300_000_000i64,
            0 <= delta_bound <= 600_000_000i64,
            0 <= out_bound <= 1_000_000_000i64,
            delta_bound <= out_bound,
            -110_000i32 <= FACTOR && FACTOR <= 110_000i32,
            (2 * src_bound as int) * (if FACTOR >= 0 { FACTOR as int } else { -(FACTOR as int) }) + 32768
                <= (delta_bound as int) * 65536 + 65535,
            forall|col: int| 0 <= col < STRIP_WIDTH ==>
                -src_bound <= #[trigger] left@[col] <= src_bound
                    && -src_bound <= right@[col] <= src_bound,
            forall|col: int| 0 <= col < c ==>
                #[trigger] dst@[col]
                    == (0int
                        - (((((left@[col] as int + right@[col] as int) as i64 * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                    && -out_bound <= dst@[col] <= out_bound,
        decreases STRIP_WIDTH - c,
    ))]
    while c < STRIP_WIDTH {
        let a = left[c];
        let b = right[c];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::fast_dwt_q16_mul_bound((a as int + b as int) as i64, FACTOR as i64, (2 * src_bound) as i64, delta_bound);
        }
        dst[c] = -(((i64::from(a + b) * i64::from(FACTOR) + 32_768) >> 16) as i32);
        c += 1;
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        old(t).len() == s0.len() && s0.len() == s1.len(),
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        0 <= out_bound <= 1_000_000_000i64,
        delta_bound <= out_bound,
        -110_000i32 <= FACTOR && FACTOR <= 110_000i32,
        (2 * src_bound as int) * (if FACTOR >= 0 { FACTOR as int } else { -(FACTOR as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|r: int, c: int| 0 <= r < s0.len() && 0 <= c < STRIP_WIDTH ==>
            -src_bound <= #[trigger] s0[r][c] <= src_bound,
        forall|r: int, c: int| 0 <= r < s1.len() && 0 <= c < STRIP_WIDTH ==>
            -src_bound <= #[trigger] s1[r][c] <= src_bound,
    ensures
        final(t).len() == old(t).len(),
        forall|r: int, c: int| 0 <= r < final(t).len() && 0 <= c < STRIP_WIDTH ==>
            #[trigger] final(t)[r][c]
                == (0int
                    - (((((s0[r][c] as int + s1[r][c] as int) as i64 * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                && -out_bound <= final(t)[r][c] <= out_bound,
))]
#[inline(always)]
fn strip16_slice_9_7_from_zero<const FACTOR: i32>(
    t: &mut [[i32; STRIP_WIDTH]],
    s0: &[[i32; STRIP_WIDTH]],
    s1: &[[i32; STRIP_WIDTH]],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_bound: i64,
) {
    let n = t.len();
    let s0 = &s0[..n];
    let s1 = &s1[..n];
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= n,
            n == t.len() && n == old(t).len() && n == s0.len() && n == s1.len(),
            0 <= src_bound <= 300_000_000i64,
            0 <= delta_bound <= 600_000_000i64,
            0 <= out_bound <= 1_000_000_000i64,
            delta_bound <= out_bound,
            -110_000i32 <= FACTOR && FACTOR <= 110_000i32,
            (2 * src_bound as int) * (if FACTOR >= 0 { FACTOR as int } else { -(FACTOR as int) }) + 32768
                <= (delta_bound as int) * 65536 + 65535,
            forall|row: int, c: int| 0 <= row < n && 0 <= c < STRIP_WIDTH ==>
                -src_bound <= #[trigger] s0@[row][c] <= src_bound
                    && -src_bound <= s1@[row][c] <= src_bound,
            forall|row: int, c: int| 0 <= row < r && 0 <= c < STRIP_WIDTH ==>
                #[trigger] t@[row][c]
                    == (0int
                        - (((((s0@[row][c] as int + s1@[row][c] as int) as i64 * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                    && -out_bound <= t@[row][c] <= out_bound,
        decreases n - r,
    ))]
    while r < n {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prev = t@; }
        strip16_row_9_7_from_zero::<FACTOR>(
            &mut t[r],
            &s0[r],
            &s1[r],
            src_bound,
            delta_bound,
            out_bound,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|row: int, col: int| 0 <= row < r + 1 && 0 <= col < STRIP_WIDTH implies
                #[trigger] t@[row][col]
                    == (0int
                        - (((((s0@[row][col] as int + s1@[row][col] as int) as i64 * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                    && -out_bound <= t@[row][col] <= out_bound by {
                if row < r as int {
                    assert(t@[row] == prev[row]);
                }
            }
        }
        r += 1;
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        target.len() + src.len() >= 2 && target.len() + src.len() <= usize::MAX,
        target.len() == if target_first {
            (target.len() + src.len()) / 2 + (target.len() + src.len()) % 2
        } else {
            (target.len() + src.len()) / 2
        },
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        0 <= out_bound <= 1_000_000_000i64,
        delta_bound <= out_bound,
        -110_000i32 <= FACTOR && FACTOR <= 110_000i32,
        (2 * src_bound as int) * (if FACTOR >= 0 { FACTOR as int } else { -(FACTOR as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        forall|r: int, c: int| 0 <= r < src.len() && 0 <= c < STRIP_WIDTH ==>
            -src_bound <= #[trigger] src[r][c] <= src_bound,
    ensures
        final(target).len() == old(target).len(),
        forall|r: int, c: int| 0 <= r < final(target).len() && 0 <= c < STRIP_WIDTH ==> {
            let sn = src.len();
            let rl = if target_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if target_first { if r < sn { r } else { sn as int - 1 } } else { if r + 1 < sn { r + 1 } else { sn as int - 1 } };
            #[trigger] final(target)[r][c]
                == (0int
                    - (((((src[rl][c] as int + src[rr][c] as int) as i64 * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
                && -out_bound <= final(target)[r][c] <= out_bound
        },
))]
#[inline]
fn strip16_lift_9_7_from_zero<const FACTOR: i32>(
    target: &mut [[i32; STRIP_WIDTH]],
    src: &[[i32; STRIP_WIDTH]],
    target_first: bool,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] src_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] delta_bound: i64,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_bound: i64,
) {
    let tn = target.len();
    let sn = src.len();
    if target_first {
        strip16_row_9_7_from_zero::<FACTOR>(
            &mut target[0],
            &src[0],
            &src[0],
            src_bound,
            delta_bound,
            out_bound,
        );
        let mid_end = if tn < sn { tn } else { sn };
        strip16_slice_9_7_from_zero::<FACTOR>(
            &mut target[1..mid_end],
            &src[0..mid_end - 1],
            &src[1..mid_end],
            src_bound,
            delta_bound,
            out_bound,
        );
        if tn > sn {
            strip16_row_9_7_from_zero::<FACTOR>(
                &mut target[tn - 1],
                &src[sn - 1],
                &src[sn - 1],
                src_bound,
                delta_bound,
                out_bound,
            );
        }
    } else {
        let mid_end = if tn < sn - 1 { tn } else { sn - 1 };
        strip16_slice_9_7_from_zero::<FACTOR>(
            &mut target[..mid_end],
            &src[..mid_end],
            &src[1..mid_end + 1],
            src_bound,
            delta_bound,
            out_bound,
        );
        if tn == sn {
            strip16_row_9_7_from_zero::<FACTOR>(
                &mut target[tn - 1],
                &src[sn - 1],
                &src[sn - 1],
                src_bound,
                delta_bound,
                out_bound,
            );
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn strip16_gathered(
    plane: Seq<i32>,
    stride: nat,
    y_off: nat,
    x0: nat,
    rows: nat,
    sw: nat,
    irreversible: bool,
    factor: i32,
    strip: Seq<[i32; STRIP_WIDTH]>,
) -> bool {
    strip.len() == rows
        && (forall|row: int, c: int| #![trigger strip[row][c]]
            0 <= row < rows && 0 <= c < STRIP_WIDTH ==> {
                if c < sw {
                    let v = plane[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                    if irreversible {
                        -MAX_9_7_1D_INPUT <= v <= MAX_9_7_1D_INPUT
                            && strip[row][c] == (((((v as i64) * (factor as i64) + 32768i64) as i64) >> 16i64) as i32)
                    } else {
                        -MAX_5_3_1D_INPUT <= v <= MAX_5_3_1D_INPUT
                            && strip[row][c] == v
                    }
                } else {
                    strip[row][c] == 0i32
                }
            })
}
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        src.len() == STRIP_WIDTH,
        FACTOR == K_LOW || FACTOR == K_HIGH,
    ensures
        forall|col: int| 0 <= col < STRIP_WIDTH ==> {
            let v = #[trigger] src@[col];
            (crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT) | result) == result
                && final(dst)@[col] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
        },
))]
#[inline(always)]
fn gather_row16_9_7<const FACTOR: i32>(src: &[i32], dst: &mut [i32; STRIP_WIDTH]) -> u32 {
    let s = &src[..STRIP_WIDTH];
    let mut oob = 0_u32;
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= STRIP_WIDTH,
            s.len() == STRIP_WIDTH && s@ == src@,
            FACTOR == K_LOW || FACTOR == K_HIGH,
            forall|col: int| 0 <= col < c ==> {
                let v = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT) | oob) == oob
                    && dst@[col] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
            },
        decreases STRIP_WIDTH - c,
    ))]
    while c < STRIP_WIDTH {
        let v = s[c];
        let u = v.wrapping_add(MAX_9_7_1D_INPUT) as u32;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost old_oob = oob; }
        oob |= u;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(i64::MIN <= (v as int) * (FACTOR as int)
                && (v as int) * (FACTOR as int) <= i64::MAX
                && i64::MIN <= (v as int) * (FACTOR as int) + 32768
                && (v as int) * (FACTOR as int) + 32768 <= i64::MAX) by(nonlinear_arith)
                requires i32::MIN <= v <= i32::MAX, FACTOR == K_LOW || FACTOR == K_HIGH;
        }
        dst[c] = ((i64::from(v) * i64::from(FACTOR) + 32_768) >> 16) as i32;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|col: int| 0 <= col < c + 1 implies {
                let v2 = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v2, MAX_9_7_1D_INPUT) | oob) == oob
                    && dst@[col] == (((((v2 as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
            } by {
                if col < c {
                    let uk = crate::specs::fast_dwt_oob_code(src@[col], MAX_9_7_1D_INPUT);
                    crate::specs::fast_dwt_oob_or_monotone(uk, old_oob, u);
                } else {
                    crate::specs::fast_dwt_oob_or_monotone(u, old_oob, u);
                }
            }
        }
        c += 1;
    }
    oob
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        0 < src.len() && src.len() < STRIP_WIDTH,
        FACTOR == K_LOW || FACTOR == K_HIGH,
    ensures
        forall|col: int| 0 <= col < STRIP_WIDTH ==> {
            if col < src.len() {
                let v = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT) | result) == result
                    && final(dst)@[col] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
            } else {
                final(dst)@[col] == 0i32
            }
        },
))]
#[inline(always)]
fn gather_row_partial_9_7<const FACTOR: i32>(src: &[i32], dst: &mut [i32; STRIP_WIDTH]) -> u32 {
    let sw = src.len();
    let mut oob = 0_u32;
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= sw && 0 < sw && sw < STRIP_WIDTH && sw == src.len(),
            FACTOR == K_LOW || FACTOR == K_HIGH,
            forall|col: int| 0 <= col < c ==> {
                let v = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT) | oob) == oob
                    && dst@[col] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
            },
        decreases sw - c,
    ))]
    while c < sw {
        let v = src[c];
        let u = v.wrapping_add(MAX_9_7_1D_INPUT) as u32;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost old_oob = oob; }
        oob |= u;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(i64::MIN <= (v as int) * (FACTOR as int)
                && (v as int) * (FACTOR as int) <= i64::MAX
                && i64::MIN <= (v as int) * (FACTOR as int) + 32768
                && (v as int) * (FACTOR as int) + 32768 <= i64::MAX) by(nonlinear_arith)
                requires i32::MIN <= v <= i32::MAX, FACTOR == K_LOW || FACTOR == K_HIGH;
        }
        dst[c] = ((i64::from(v) * i64::from(FACTOR) + 32_768) >> 16) as i32;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|col: int| 0 <= col < c + 1 implies {
                let v2 = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v2, MAX_9_7_1D_INPUT) | oob) == oob
                    && dst@[col] == (((((v2 as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
            } by {
                if col < c {
                    let uk = crate::specs::fast_dwt_oob_code(src@[col], MAX_9_7_1D_INPUT);
                    crate::specs::fast_dwt_oob_or_monotone(uk, old_oob, u);
                } else {
                    crate::specs::fast_dwt_oob_or_monotone(u, old_oob, u);
                }
            }
        }
        c += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sw <= c && c <= STRIP_WIDTH && 0 < sw && sw < STRIP_WIDTH && sw == src.len(),
            FACTOR == K_LOW || FACTOR == K_HIGH,
            forall|col: int| 0 <= col < sw ==> {
                let v = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT) | oob) == oob
                    && dst@[col] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
            },
            forall|col: int| sw <= col < c ==> dst@[col] == 0i32,
        decreases STRIP_WIDTH - c,
    ))]
    while c < STRIP_WIDTH {
        dst[c] = 0;
        c += 1;
    }
    oob
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride > 0,
        0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride,
        (y_off as nat + strip.len() as nat) * (stride as nat) <= plane.len(),
        FACTOR == K_LOW || FACTOR == K_HIGH,
    ensures
        final(strip).len() == old(strip).len(),
        result ==> strip16_gathered(
            plane@, stride as nat, y_off as nat, x0 as nat, old(strip).len() as nat, sw as nat,
            true, FACTOR, final(strip)@,
        ),
))]
#[inline]
fn gather_strip16_9_7<const FACTOR: i32>(
    plane: &[i32],
    stride: usize,
    y_off: usize,
    x0: usize,
    sw: usize,
    strip: &mut [[i32; STRIP_WIDTH]],
) -> bool {
    let rows = strip.len();
    let mut oob = 0_u32;
    if sw == STRIP_WIDTH {
        let mut r = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                r <= rows,
                sw == STRIP_WIDTH && x0 + STRIP_WIDTH <= stride,
                (y_off as nat + rows as nat) * (stride as nat) <= plane.len(),
                strip.len() == rows && old(strip).len() == rows,
                FACTOR == K_LOW || FACTOR == K_HIGH,
                forall|row: int, c: int|
                    #![trigger strip@[row][c]]
                    #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)]]
                    0 <= row < r && 0 <= c < STRIP_WIDTH ==> {
                        let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                        (crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT) | oob) == oob
                            && strip@[row][c] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
                    },
            decreases rows - r,
        ))]
        while r < rows {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y_off + r < y_off + rows && y_off + rows <= plane.len()
                    && (y_off + r) * stride + x0 + STRIP_WIDTH <= (y_off + r + 1) * stride
                    && (y_off + r + 1) * stride <= (y_off + rows) * stride) by(nonlinear_arith)
                    requires r < rows, stride > 0, x0 + STRIP_WIDTH <= stride,
                        (y_off as nat + rows as nat) * (stride as nat) <= plane.len();
            }
            let src_off = (y_off + r) * stride + x0;
            let src = &plane[src_off..src_off + STRIP_WIDTH];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost oob_before = oob;
                let ghost strip_before = strip@;
            }
            let row_oob = gather_row16_9_7::<FACTOR>(src, &mut strip[r]);
            oob |= row_oob;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|row: int, col: int|
                    #![trigger strip@[row][col]]
                    #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)]]
                    0 <= row < r + 1 && 0 <= col < STRIP_WIDTH implies {
                        let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)];
                        (crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT) | oob) == oob
                            && strip@[row][col] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
                    } by {
                    if row < r {
                        assert(strip@[row] == strip_before[row]);
                        let _ = strip_before[row][col];
                        let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)];
                        let uk = crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT);
                        crate::specs::fast_dwt_oob_or_monotone(uk, oob_before, row_oob);
                    } else {
                        assert((y_off as int + row) * (stride as int) + (x0 as int + col) == src_off as int + col);
                        assert(src@[col] == plane@[src_off as int + col]);
                        let uk = crate::specs::fast_dwt_oob_code(src@[col], MAX_9_7_1D_INPUT);
                        crate::specs::fast_dwt_oob_or_monotone(row_oob, oob_before, row_oob);
                        crate::specs::fast_dwt_oob_or_trans(uk, row_oob, oob);
                    }
                }
            }
            r += 1;
        }
    } else {
        let mut r = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                r <= rows,
                0 < sw && sw < STRIP_WIDTH && x0 + sw <= stride,
                (y_off as nat + rows as nat) * (stride as nat) <= plane.len(),
                strip.len() == rows && old(strip).len() == rows,
                FACTOR == K_LOW || FACTOR == K_HIGH,
                forall|row: int, c: int|
                    #![trigger strip@[row][c]]
                    #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)]]
                    0 <= row < r && 0 <= c < STRIP_WIDTH ==> {
                        if c < sw {
                            let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                            (crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT) | oob) == oob
                                && strip@[row][c] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
                        } else {
                            strip@[row][c] == 0i32
                        }
                    },
            decreases rows - r,
        ))]
        while r < rows {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y_off + r < y_off + rows && y_off + rows <= plane.len()
                    && (y_off + r) * stride + x0 + sw <= (y_off + r + 1) * stride
                    && (y_off + r + 1) * stride <= (y_off + rows) * stride) by(nonlinear_arith)
                    requires r < rows, stride > 0, x0 + sw <= stride,
                        (y_off as nat + rows as nat) * (stride as nat) <= plane.len();
            }
            let src_off = (y_off + r) * stride + x0;
            let src = &plane[src_off..src_off + sw];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost oob_before = oob;
                let ghost strip_before = strip@;
            }
            let row_oob = gather_row_partial_9_7::<FACTOR>(src, &mut strip[r]);
            oob |= row_oob;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|row: int, col: int|
                    #![trigger strip@[row][col]]
                    #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)]]
                    0 <= row < r + 1 && 0 <= col < STRIP_WIDTH implies {
                        if col < sw {
                            let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)];
                            (crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT) | oob) == oob
                                && strip@[row][col] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
                        } else {
                            strip@[row][col] == 0i32
                        }
                    } by {
                    if row < r {
                        assert(strip@[row] == strip_before[row]);
                        let _ = strip_before[row][col];
                        if col < sw {
                            let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)];
                            let uk = crate::specs::fast_dwt_oob_code(v, MAX_9_7_1D_INPUT);
                            crate::specs::fast_dwt_oob_or_monotone(uk, oob_before, row_oob);
                        }
                    } else if col < sw {
                        assert((y_off as int + row) * (stride as int) + (x0 as int + col) == src_off as int + col);
                        assert(src@[col] == plane@[src_off as int + col]);
                        let uk = crate::specs::fast_dwt_oob_code(src@[col], MAX_9_7_1D_INPUT);
                        crate::specs::fast_dwt_oob_or_monotone(row_oob, oob_before, row_oob);
                        crate::specs::fast_dwt_oob_or_trans(uk, row_oob, oob);
                    }
                }
            }
            r += 1;
        }
    }
    if oob >= 134_217_728 {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|row: int, c: int|
            #![trigger strip@[row][c]]
            #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)]]
            0 <= row < rows && 0 <= c < STRIP_WIDTH implies {
                if c < sw {
                    let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                    -MAX_9_7_1D_INPUT <= v <= MAX_9_7_1D_INPUT
                        && strip@[row][c] == (((((v as i64) * (FACTOR as i64) + 32768i64) as i64) >> 16i64) as i32)
                } else {
                    strip@[row][c] == 0i32
                }
            } by {
            let _ = strip@[row][c];
            if c < sw {
                let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                crate::specs::fast_dwt_oob_check_implies_range(v, oob, MAX_9_7_1D_INPUT, 134_217_728u32);
            }
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        src.len() == STRIP_WIDTH,
    ensures
        forall|col: int| 0 <= col < STRIP_WIDTH ==> {
            let v = #[trigger] src@[col];
            (crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT) | result) == result
                && final(dst)@[col] == v
        },
))]
#[inline(always)]
fn gather_row16_5_3(src: &[i32], dst: &mut [i32; STRIP_WIDTH]) -> u32 {
    let s = &src[..STRIP_WIDTH];
    let mut oob = 0_u32;
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= STRIP_WIDTH,
            s.len() == STRIP_WIDTH && s@ == src@,
            forall|col: int| 0 <= col < c ==> {
                let v = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT) | oob) == oob
                    && dst@[col] == v
            },
        decreases STRIP_WIDTH - c,
    ))]
    while c < STRIP_WIDTH {
        let v = s[c];
        let u = v.wrapping_add(MAX_5_3_1D_INPUT) as u32;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost old_oob = oob; }
        oob |= u;
        dst[c] = v;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|col: int| 0 <= col < c + 1 implies {
                let v2 = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v2, MAX_5_3_1D_INPUT) | oob) == oob
                    && dst@[col] == v2
            } by {
                if col < c {
                    let uk = crate::specs::fast_dwt_oob_code(src@[col], MAX_5_3_1D_INPUT);
                    crate::specs::fast_dwt_oob_or_monotone(uk, old_oob, u);
                } else {
                    crate::specs::fast_dwt_oob_or_monotone(u, old_oob, u);
                }
            }
        }
        c += 1;
    }
    oob
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        0 < src.len() && src.len() < STRIP_WIDTH,
    ensures
        forall|col: int| 0 <= col < STRIP_WIDTH ==> {
            if col < src.len() {
                let v = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT) | result) == result
                    && final(dst)@[col] == v
            } else {
                final(dst)@[col] == 0i32
            }
        },
))]
#[inline(always)]
fn gather_row_partial_5_3(src: &[i32], dst: &mut [i32; STRIP_WIDTH]) -> u32 {
    let sw = src.len();
    let mut oob = 0_u32;
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= sw && 0 < sw && sw < STRIP_WIDTH && sw == src.len(),
            forall|col: int| 0 <= col < c ==> {
                let v = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT) | oob) == oob
                    && dst@[col] == v
            },
        decreases sw - c,
    ))]
    while c < sw {
        let v = src[c];
        let u = v.wrapping_add(MAX_5_3_1D_INPUT) as u32;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost old_oob = oob; }
        oob |= u;
        dst[c] = v;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|col: int| 0 <= col < c + 1 implies {
                let v2 = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v2, MAX_5_3_1D_INPUT) | oob) == oob
                    && dst@[col] == v2
            } by {
                if col < c {
                    let uk = crate::specs::fast_dwt_oob_code(src@[col], MAX_5_3_1D_INPUT);
                    crate::specs::fast_dwt_oob_or_monotone(uk, old_oob, u);
                } else {
                    crate::specs::fast_dwt_oob_or_monotone(u, old_oob, u);
                }
            }
        }
        c += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sw <= c && c <= STRIP_WIDTH && 0 < sw && sw < STRIP_WIDTH && sw == src.len(),
            forall|col: int| 0 <= col < sw ==> {
                let v = #[trigger] src@[col];
                (crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT) | oob) == oob
                    && dst@[col] == v
            },
            forall|col: int| sw <= col < c ==> dst@[col] == 0i32,
        decreases STRIP_WIDTH - c,
    ))]
    while c < STRIP_WIDTH {
        dst[c] = 0;
        c += 1;
    }
    oob
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride > 0,
        0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride,
        (y_off as nat + strip.len() as nat) * (stride as nat) <= plane.len(),
    ensures
        final(strip).len() == old(strip).len(),
        result ==> strip16_gathered(
            plane@, stride as nat, y_off as nat, x0 as nat, old(strip).len() as nat, sw as nat,
            false, K_LOW, final(strip)@,
        ),
))]
#[inline]
fn gather_strip16_5_3(
    plane: &[i32],
    stride: usize,
    y_off: usize,
    x0: usize,
    sw: usize,
    strip: &mut [[i32; STRIP_WIDTH]],
) -> bool {
    let rows = strip.len();
    let mut oob = 0_u32;
    if sw == STRIP_WIDTH {
        let mut r = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                r <= rows,
                sw == STRIP_WIDTH && x0 + STRIP_WIDTH <= stride,
                (y_off as nat + rows as nat) * (stride as nat) <= plane.len(),
                strip.len() == rows && old(strip).len() == rows,
                forall|row: int, c: int|
                    #![trigger strip@[row][c]]
                    #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)]]
                    0 <= row < r && 0 <= c < STRIP_WIDTH ==> {
                        let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                        (crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT) | oob) == oob
                            && strip@[row][c] == v
                    },
            decreases rows - r,
        ))]
        while r < rows {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y_off + r < y_off + rows && y_off + rows <= plane.len()
                    && (y_off + r) * stride + x0 + STRIP_WIDTH <= (y_off + r + 1) * stride
                    && (y_off + r + 1) * stride <= (y_off + rows) * stride) by(nonlinear_arith)
                    requires r < rows, stride > 0, x0 + STRIP_WIDTH <= stride,
                        (y_off as nat + rows as nat) * (stride as nat) <= plane.len();
            }
            let src_off = (y_off + r) * stride + x0;
            let src = &plane[src_off..src_off + STRIP_WIDTH];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost oob_before = oob;
                let ghost strip_before = strip@;
            }
            let row_oob = gather_row16_5_3(src, &mut strip[r]);
            oob |= row_oob;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|row: int, col: int|
                    #![trigger strip@[row][col]]
                    #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)]]
                    0 <= row < r + 1 && 0 <= col < STRIP_WIDTH implies {
                        let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)];
                        (crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT) | oob) == oob
                            && strip@[row][col] == v
                    } by {
                    if row < r {
                        assert(strip@[row] == strip_before[row]);
                        let _ = strip_before[row][col];
                        let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)];
                        let uk = crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT);
                        crate::specs::fast_dwt_oob_or_monotone(uk, oob_before, row_oob);
                    } else {
                        assert((y_off as int + row) * (stride as int) + (x0 as int + col) == src_off as int + col);
                        assert(src@[col] == plane@[src_off as int + col]);
                        let uk = crate::specs::fast_dwt_oob_code(src@[col], MAX_5_3_1D_INPUT);
                        crate::specs::fast_dwt_oob_or_monotone(row_oob, oob_before, row_oob);
                        crate::specs::fast_dwt_oob_or_trans(uk, row_oob, oob);
                    }
                }
            }
            r += 1;
        }
    } else {
        let mut r = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                r <= rows,
                0 < sw && sw < STRIP_WIDTH && x0 + sw <= stride,
                (y_off as nat + rows as nat) * (stride as nat) <= plane.len(),
                strip.len() == rows && old(strip).len() == rows,
                forall|row: int, c: int|
                    #![trigger strip@[row][c]]
                    #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)]]
                    0 <= row < r && 0 <= c < STRIP_WIDTH ==> {
                        if c < sw {
                            let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                            (crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT) | oob) == oob
                                && strip@[row][c] == v
                        } else {
                            strip@[row][c] == 0i32
                        }
                    },
            decreases rows - r,
        ))]
        while r < rows {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y_off + r < y_off + rows && y_off + rows <= plane.len()
                    && (y_off + r) * stride + x0 + sw <= (y_off + r + 1) * stride
                    && (y_off + r + 1) * stride <= (y_off + rows) * stride) by(nonlinear_arith)
                    requires r < rows, stride > 0, x0 + sw <= stride,
                        (y_off as nat + rows as nat) * (stride as nat) <= plane.len();
            }
            let src_off = (y_off + r) * stride + x0;
            let src = &plane[src_off..src_off + sw];
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost oob_before = oob;
                let ghost strip_before = strip@;
            }
            let row_oob = gather_row_partial_5_3(src, &mut strip[r]);
            oob |= row_oob;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|row: int, col: int|
                    #![trigger strip@[row][col]]
                    #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)]]
                    0 <= row < r + 1 && 0 <= col < STRIP_WIDTH implies {
                        if col < sw {
                            let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)];
                            (crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT) | oob) == oob
                                && strip@[row][col] == v
                        } else {
                            strip@[row][col] == 0i32
                        }
                    } by {
                    if row < r {
                        assert(strip@[row] == strip_before[row]);
                        let _ = strip_before[row][col];
                        if col < sw {
                            let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + col)];
                            let uk = crate::specs::fast_dwt_oob_code(v, MAX_5_3_1D_INPUT);
                            crate::specs::fast_dwt_oob_or_monotone(uk, oob_before, row_oob);
                        }
                    } else if col < sw {
                        assert((y_off as int + row) * (stride as int) + (x0 as int + col) == src_off as int + col);
                        assert(src@[col] == plane@[src_off as int + col]);
                        let uk = crate::specs::fast_dwt_oob_code(src@[col], MAX_5_3_1D_INPUT);
                        crate::specs::fast_dwt_oob_or_monotone(row_oob, oob_before, row_oob);
                        crate::specs::fast_dwt_oob_or_trans(uk, row_oob, oob);
                    }
                }
            }
            r += 1;
        }
    }
    if oob >= 268_435_456 {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|row: int, c: int|
            #![trigger strip@[row][c]]
            #![trigger plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)]]
            0 <= row < rows && 0 <= c < STRIP_WIDTH implies {
                if c < sw {
                    let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                    -MAX_5_3_1D_INPUT <= v <= MAX_5_3_1D_INPUT && strip@[row][c] == v
                } else {
                    strip@[row][c] == 0i32
                }
            } by {
            let _ = strip@[row][c];
            if c < sw {
                let v = plane@[(y_off as int + row) * (stride as int) + (x0 as int + c)];
                crate::specs::fast_dwt_oob_check_implies_range(v, oob, MAX_5_3_1D_INPUT, 268_435_456u32);
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride,
        FULL ==> sw == STRIP_WIDTH,
        (row_y as nat + 1) * (stride as nat) <= old(plane).len(),
    ensures
        final(plane).len() == old(plane).len(),
        forall|r: int, c: int|
            0 <= r && 0 <= c < stride && (r * (stride as int) + c) < old(plane).len()
                && (r != row_y || c < x0 || c >= x0 + sw) ==>
                #[trigger] final(plane)[r * (stride as int) + c] == old(plane)[r * (stride as int) + c],
        forall|c: int| 0 <= c < sw ==>
            #[trigger] final(plane)[row_y * (stride as int) + (x0 as int + c)] == src_row@[c],
))]
#[inline(always)]
fn scatter_strip16_row<const FULL: bool>(
    plane: &mut [i32],
    stride: usize,
    row_y: usize,
    x0: usize,
    sw: usize,
    src_row: &[i32; STRIP_WIDTH],
) {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(row_y * stride + x0 + sw <= (row_y + 1) * stride) by(nonlinear_arith)
            requires x0 + sw <= stride;
    }
    let dst_off = row_y * stride + x0;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = plane@; }
    if FULL {
        plane[dst_off..dst_off + STRIP_WIDTH].copy_from_slice(&src_row[0..STRIP_WIDTH]);
    } else {
        plane[dst_off..dst_off + sw].copy_from_slice(&src_row[0..sw]);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(plane@.subrange(0, dst_off as int) =~= before.subrange(0, dst_off as int));
        assert(plane@.subrange(dst_off as int, (dst_off + sw) as int) =~= src_row@.subrange(0, sw as int));
        assert(plane@.subrange((dst_off + sw) as int, plane.len() as int)
            =~= before.subrange((dst_off + sw) as int, before.len() as int));
        assert forall|r: int, col: int|
            0 <= r && 0 <= col < stride && (r * (stride as int) + col) < plane.len()
                && (r != row_y || col < x0 || col >= x0 + sw) implies
            #[trigger] plane@[r * (stride as int) + col] == before[r * (stride as int) + col] by {
            let idx = r * (stride as int) + col;
            if r < row_y as int {
                assert(idx < dst_off as int) by(nonlinear_arith)
                    requires idx == r * (stride as int) + col, 0 <= r < row_y, 0 <= col < stride, dst_off == row_y * stride + x0;
                assert(plane@[idx] == plane@.subrange(0, dst_off as int)[idx]);
            } else if r > row_y as int {
                assert(idx >= (dst_off + sw) as int) by(nonlinear_arith)
                    requires idx == r * (stride as int) + col, r > row_y, col >= 0, x0 + sw <= stride, dst_off == row_y * stride + x0;
                assert(plane@[idx] == plane@.subrange((dst_off + sw) as int, plane.len() as int)[idx - (dst_off + sw) as int]);
            } else if col < x0 as int {
                assert(idx < dst_off as int);
                assert(plane@[idx] == plane@.subrange(0, dst_off as int)[idx]);
            } else {
                assert(idx >= (dst_off + sw) as int);
                assert(plane@[idx] == plane@.subrange((dst_off + sw) as int, plane.len() as int)[idx - (dst_off + sw) as int]);
            }
        }
        assert forall|col: int| 0 <= col < sw implies
            #[trigger] plane@[row_y * (stride as int) + (x0 as int + col)] == src_row@[col] by {
            let idx = row_y * (stride as int) + (x0 as int + col);
            assert(idx == dst_off as int + col);
            assert(plane@[idx] == plane@.subrange(dst_off as int, (dst_off + sw) as int)[col]);
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride,
        FULL ==> sw == STRIP_WIDTH,
        first.len() == second.len() || first.len() == second.len() + 1,
        first.len() + second.len() <= u32::MAX,
        ((first.len() + second.len()) as nat) * (stride as nat) <= old(plane).len(),
    ensures
        final(plane).len() == old(plane).len(),
        forall|r: int, c: int|
            0 <= r && 0 <= c < stride && (r * (stride as int) + c) < old(plane).len()
                && (r >= first.len() + second.len() || c < x0 || c >= x0 + sw) ==>
                #[trigger] final(plane)[r * (stride as int) + c] == old(plane)[r * (stride as int) + c],
        forall|r: int, c: int| 0 <= r < first.len() + second.len() && 0 <= c < sw ==>
            #[trigger] final(plane)[r * (stride as int) + (x0 as int + c)]
                == if r % 2 == 0 { first@[r / 2][c] } else { second@[r / 2][c] },
))]
#[inline(always)]
fn scatter_strip16_pairs<const FULL: bool>(
    plane: &mut [i32],
    stride: usize,
    x0: usize,
    sw: usize,
    first: &[[i32; STRIP_WIDTH]],
    second: &[[i32; STRIP_WIDTH]],
) {
    let pairs = second.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost out_h = first.len() + pairs; }
    let mut p = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p <= pairs,
            pairs == second.len() && out_h == first.len() + pairs && out_h <= u32::MAX,
            first.len() == pairs || first.len() == pairs + 1,
            stride > 0 && 0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride,
            FULL ==> sw == STRIP_WIDTH,
            (out_h as nat) * (stride as nat) <= plane.len() && plane.len() == old(plane).len(),
            forall|row: int, c: int|
                0 <= row && 0 <= c < stride && (row * (stride as int) + c) < plane.len()
                    && (row >= 2 * p || c < x0 || c >= x0 + sw) ==>
                    plane@[row * (stride as int) + c] == #[trigger] old(plane)[row * (stride as int) + c],
            forall|row: int, c: int| 0 <= row < 2 * p && 0 <= c < sw ==>
                #[trigger] plane@[row * (stride as int) + (x0 as int + c)]
                    == if row % 2 == 0 { first@[row / 2][c] } else { second@[row / 2][c] },
        decreases pairs - p,
    ))]
    while p < pairs {
        let y0 = 2 * p;
        let y1 = y0 + 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y0 as nat + 1) * (stride as nat) <= (out_h as nat) * (stride as nat)
                && (y1 as nat + 1) * (stride as nat) <= (out_h as nat) * (stride as nat)) by(nonlinear_arith)
                requires y0 == 2 * p, y1 == y0 + 1, p < pairs, 2 * pairs <= out_h, stride > 0;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before0 = plane@; }
        scatter_strip16_row::<FULL>(plane, stride, y0, x0, sw, &first[p]);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before1 = plane@; }
        scatter_strip16_row::<FULL>(plane, stride, y1, x0, sw, &second[p]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|row: int, col: int| 0 <= row < 2 * (p + 1) && 0 <= col < sw implies
                #[trigger] plane@[row * (stride as int) + (x0 as int + col)]
                    == if row % 2 == 0 { first@[row / 2][col] } else { second@[row / 2][col] } by {
                assert(0 <= x0 as int + col < stride as int);
                assert(row * (stride as int) + (x0 as int + col) < plane.len()) by(nonlinear_arith)
                    requires 0 <= row < 2 * (p + 1), 2 * (p + 1) <= out_h, 0 <= x0 as int + col < stride as int,
                        (out_h as nat) * (stride as nat) <= plane.len();
                if row < 2 * p as int {
                    assert(plane@[row * (stride as int) + (x0 as int + col)] == before1[row * (stride as int) + (x0 as int + col)]);
                    assert(before1[row * (stride as int) + (x0 as int + col)] == before0[row * (stride as int) + (x0 as int + col)]);
                } else if row == y0 as int {
                    assert(plane@[row * (stride as int) + (x0 as int + col)] == before1[row * (stride as int) + (x0 as int + col)]);
                }
            }
        }
        p += 1;
    }
    if first.len() > pairs {
        let y_last = 2 * pairs;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y_last as nat + 1) * (stride as nat) <= (out_h as nat) * (stride as nat)) by(nonlinear_arith)
                requires y_last == 2 * pairs, first.len() == pairs + 1, out_h == first.len() + pairs, stride > 0;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before_last = plane@; }
        scatter_strip16_row::<FULL>(plane, stride, y_last, x0, sw, &first[pairs]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|row: int, col: int| 0 <= row < first.len() + second.len() && 0 <= col < sw implies
                #[trigger] plane@[row * (stride as int) + (x0 as int + col)]
                    == if row % 2 == 0 { first@[row / 2][col] } else { second@[row / 2][col] } by {
                assert(0 <= x0 as int + col < stride as int);
                assert(row * (stride as int) + (x0 as int + col) < plane.len()) by(nonlinear_arith)
                    requires 0 <= row < out_h, 0 <= x0 as int + col < stride as int,
                        (out_h as nat) * (stride as nat) <= plane.len();
                if row < y_last as int {
                    assert(plane@[row * (stride as int) + (x0 as int + col)] == before_last[row * (stride as int) + (x0 as int + col)]);
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride,
        strip_l.len() + strip_h.len() >= 2 && strip_l.len() + strip_h.len() <= u32::MAX,
        strip_l.len() == if low_first {
            ((strip_l.len() + strip_h.len()) / 2 + (strip_l.len() + strip_h.len()) % 2) as int
        } else {
            ((strip_l.len() + strip_h.len()) / 2) as int
        },
        ((strip_l.len() + strip_h.len()) as nat) * (stride as nat) <= old(plane).len(),
    ensures
        final(plane).len() == old(plane).len(),
        forall|r: int, c: int|
            0 <= r && 0 <= c < stride && (r * (stride as int) + c) < old(plane).len()
                && (r >= strip_l.len() + strip_h.len() || c < x0 || c >= x0 + sw) ==>
                #[trigger] final(plane)[r * (stride as int) + c] == old(plane)[r * (stride as int) + c],
        forall|r: int, c: int| 0 <= r < strip_l.len() + strip_h.len() && 0 <= c < sw ==>
            #[trigger] final(plane)[r * (stride as int) + (x0 as int + c)]
                == if (r % 2 == 0) == low_first {
                    strip_l@[r / 2][c]
                } else {
                    strip_h@[r / 2][c]
                },
))]
#[inline]
fn scatter_strip16_rows(
    plane: &mut [i32],
    stride: usize,
    x0: usize,
    sw: usize,
    low_first: bool,
    strip_l: &[[i32; STRIP_WIDTH]],
    strip_h: &[[i32; STRIP_WIDTH]],
) {
    let (first, second) = if low_first {
        (strip_l, strip_h)
    } else {
        (strip_h, strip_l)
    };
    if sw == STRIP_WIDTH {
        scatter_strip16_pairs::<true>(plane, stride, x0, sw, first, second);
    } else {
        scatter_strip16_pairs::<false>(plane, stride, x0, sw, first, second);
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride,
        strip_l.len() + strip_h.len() >= 2 && strip_l.len() + strip_h.len() <= u32::MAX,
        strip_l.len() == crate::specs::part1_low_count((strip_l.len() + strip_h.len()) as u32, low_first) as nat,
        ((strip_l.len() + strip_h.len()) as nat) * (stride as nat) <= plane_orig.len(),
        strip16_gathered(plane_orig@, stride as nat, 0, x0 as nat, strip_l.len() as nat, sw as nat, true, K_LOW, strip_l@),
        high_nz ==> strip16_gathered(plane_orig@, stride as nat, strip_l.len() as nat, x0 as nat, strip_h.len() as nat, sw as nat, true, K_HIGH, strip_h@),
        !high_nz ==> (forall|row: int, c: int| 0 <= row < strip_h.len() && 0 <= c < sw ==>
            #[trigger] plane_orig@[(strip_l.len() as int + row) * (stride as int) + (x0 as int + c)] == 0i32),
    ensures
        final(strip_l).len() == old(strip_l).len(),
        final(strip_h).len() == old(strip_h).len(),
        forall|c: int| 0 <= c < sw ==> {
            crate::specs::part1_inverse_nine_seven(
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, 0, old(strip_l).len() as nat, x0 as int + c),
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, old(strip_l).len() as nat, old(strip_h).len() as nat, x0 as int + c),
                low_first,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_interleave_i32(
                    #[trigger] strip16_col(final(strip_l)@, c),
                    strip16_col(final(strip_h)@, c),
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
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] sw: usize,
    low_first: bool,
    high_nz: bool,
    strip_l: &mut [[i32; STRIP_WIDTH]],
    strip_h: &mut [[i32; STRIP_WIDTH]],
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost lh = strip_l.len();
        let ghost hh = strip_h.len();
        let ghost sl_0 = strip_l@;
        let ghost sh_0: Seq<[i32; STRIP_WIDTH]>;
        let ghost sl_1: Seq<[i32; STRIP_WIDTH]>;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|row: int, c: int| 0 <= row < lh && 0 <= c < STRIP_WIDTH implies
            -83_000_000i32 <= #[trigger] strip_l@[row][c] <= 83_000_000i32 by {
            let _ = strip_l@[row][c];
            if c < sw {
                let v = plane_orig@[row * (stride as int) + (x0 as int + c)];
                crate::specs::fast_dwt_q16_mul_bound(v as i64, K_LOW as i64, MAX_9_7_1D_INPUT as i64, 83_000_000i64);
            }
        }
    }
    if high_nz {
        #[cfg(verus_keep_ghost)]
        proof! {
            sh_0 = strip_h@;
            assert forall|row: int, c: int| 0 <= row < hh && 0 <= c < STRIP_WIDTH implies
                -55_000_000i32 <= #[trigger] strip_h@[row][c] <= 55_000_000i32 by {
                let _ = strip_h@[row][c];
                if c < sw {
                    let v = plane_orig@[(lh as int + row) * (stride as int) + (x0 as int + c)];
                    crate::specs::fast_dwt_q16_mul_bound(v as i64, K_HIGH as i64, MAX_9_7_1D_INPUT as i64, 55_000_000i64);
                }
            }
        }
        strip16_lift_9_7::<0>(
            strip_l,
            strip_h,
            low_first,
            83_000_000,
            55_000_000,
            49_000_000,
            132_000_000,
        );
        #[cfg(verus_keep_ghost)]
        proof! { sl_1 = strip_l@; }
        strip16_lift_9_7::<1>(
            strip_h,
            strip_l,
            !low_first,
            55_000_000,
            132_000_000,
            234_000_000,
            289_000_000,
        );
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            sh_0 = Seq::new(hh as nat, |_r: int| [0_i32; STRIP_WIDTH]);
            sl_1 = sl_0;
            crate::specs::fast_dwt_q16_mul_zero(K_HIGH);
            crate::specs::fast_dwt_q16_mul_zero(LIFT_0);
        }
        strip16_lift_9_7_from_zero::<LIFT_1>(
            strip_h,
            strip_l,
            !low_first,
            132_000_000,
            234_000_000,
            289_000_000,
        );
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sh_1 = strip_h@; }
    strip16_lift_9_7::<2>(
        strip_l,
        strip_h,
        low_first,
        132_000_000,
        289_000_000,
        31_000_000,
        163_000_000,
    );
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost sl_2 = strip_l@; }
    strip16_lift_9_7::<3>(
        strip_h,
        strip_l,
        !low_first,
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
            plane_orig@, stride, x0, sw, low_first, sl_0, sh_0, sl_1, sh_1, sl_2, sh_2,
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
    low_first: bool,
    sl_0: Seq<[i32; STRIP_WIDTH]>,
    sh_0: Seq<[i32; STRIP_WIDTH]>,
    sl_1: Seq<[i32; STRIP_WIDTH]>,
    sh_1: Seq<[i32; STRIP_WIDTH]>,
    sl_2: Seq<[i32; STRIP_WIDTH]>,
    sh_2: Seq<[i32; STRIP_WIDTH]>,
    c: int,
)
    requires
        stride > 0 && 0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride && 0 <= c < sw,
        sl_0.len() + sh_0.len() >= 2 && sl_0.len() + sh_0.len() <= u32::MAX,
        sl_0.len() == crate::specs::part1_low_count((sl_0.len() + sh_0.len()) as u32, low_first) as nat,
        ((sl_0.len() + sh_0.len()) as nat) * (stride as nat) <= plane_orig.len(),
        sl_1.len() == sl_0.len() && sh_1.len() == sh_0.len(),
        sl_2.len() == sl_0.len() && sh_2.len() == sh_0.len(),
        strip16_gathered(plane_orig, stride as nat, 0, x0 as nat, sl_0.len(), sw as nat, true, K_LOW, sl_0),
        strip16_gathered(plane_orig, stride as nat, sl_0.len(), x0 as nat, sh_0.len(), sw as nat, true, K_HIGH, sh_0),
        forall|r: int, col: int| 0 <= r < sl_0.len() && 0 <= col < STRIP_WIDTH ==> -83_000_000i32 <= #[trigger] sl_0[r][col] <= 83_000_000i32,
        forall|r: int, col: int| 0 <= r < sh_0.len() && 0 <= col < STRIP_WIDTH ==> -55_000_000i32 <= #[trigger] sh_0[r][col] <= 55_000_000i32,
        forall|r: int, col: int| 0 <= r < sl_1.len() && 0 <= col < STRIP_WIDTH ==> -132_000_000i32 <= #[trigger] sl_1[r][col] <= 132_000_000i32,
        forall|r: int, col: int| 0 <= r < sh_1.len() && 0 <= col < STRIP_WIDTH ==> -289_000_000i32 <= #[trigger] sh_1[r][col] <= 289_000_000i32,
        forall|r: int, col: int| 0 <= r < sl_2.len() && 0 <= col < STRIP_WIDTH ==> -163_000_000i32 <= #[trigger] sl_2[r][col] <= 163_000_000i32,
        forall|r: int, col: int| 0 <= r < sh_2.len() && 0 <= col < STRIP_WIDTH ==> -807_000_000i32 <= #[trigger] sh_2[r][col] <= 807_000_000i32,
        forall|r: int, col: int| 0 <= r < sl_0.len() && 0 <= col < STRIP_WIDTH ==> {
            let hh = sh_0.len();
            let rl = if low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if low_first { if r < hh { r } else { hh as int - 1 } } else { if r + 1 < hh { r + 1 } else { hh as int - 1 } };
            #[trigger] sl_1[r][col]
                == (sl_0[r][col] as int
                    - (((((sh_0[rl][col] as int + sh_0[rr][col] as int) as i64 * (LIFT_0 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, col: int| 0 <= r < sh_0.len() && 0 <= col < STRIP_WIDTH ==> {
            let lh = sl_0.len();
            let rl = if !low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if !low_first { if r < lh { r } else { lh as int - 1 } } else { if r + 1 < lh { r + 1 } else { lh as int - 1 } };
            #[trigger] sh_1[r][col]
                == (sh_0[r][col] as int
                    - (((((sl_1[rl][col] as int + sl_1[rr][col] as int) as i64 * (LIFT_1 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, col: int| 0 <= r < sl_0.len() && 0 <= col < STRIP_WIDTH ==> {
            let hh = sh_0.len();
            let rl = if low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if low_first { if r < hh { r } else { hh as int - 1 } } else { if r + 1 < hh { r + 1 } else { hh as int - 1 } };
            #[trigger] sl_2[r][col]
                == (sl_1[r][col] as int
                    - (((((sh_1[rl][col] as int + sh_1[rr][col] as int) as i64 * (LIFT_2 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, col: int| 0 <= r < sh_0.len() && 0 <= col < STRIP_WIDTH ==> {
            let lh = sl_0.len();
            let rl = if !low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if !low_first { if r < lh { r } else { lh as int - 1 } } else { if r + 1 < lh { r + 1 } else { lh as int - 1 } };
            #[trigger] sh_2[r][col]
                == (sh_1[r][col] as int
                    - (((((sl_2[rl][col] as int + sl_2[rr][col] as int) as i64 * (LIFT_3 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
    ensures
        crate::specs::part1_inverse_nine_seven(
            crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, 0, sl_0.len(), x0 as int + c),
            crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, sl_0.len(), sh_0.len(), x0 as int + c),
            low_first,
        ) == Ok::<Seq<i64>, crate::DecodeError>(
            crate::specs::fast_dwt_interleave_i32(
                strip16_col(sl_2, c),
                strip16_col(sh_2, c),
                low_first,
            )
        ),
{
    let lh = sl_0.len();
    let hh = sh_0.len();
    let x = x0 as int + c;
    let l_orig = Seq::new(lh, |row: int| plane_orig[row * (stride as int) + x]);
    let h_orig = Seq::new(hh, |row: int| plane_orig[(lh as int + row) * (stride as int) + x]);
    assert(crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, 0, lh, x) =~= l_orig.map_values(|v: i32| v as i64));
    assert(crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, lh, hh, x) =~= h_orig.map_values(|v: i32| v as i64));
    let lc0 = strip16_col(sl_0, c);
    let hc0 = strip16_col(sh_0, c);
    let lc1 = strip16_col(sl_1, c);
    let hc1 = strip16_col(sh_1, c);
    let lc2 = strip16_col(sl_2, c);
    let hc2 = strip16_col(sh_2, c);
    assert forall|i: int| 0 <= i < lh implies
        -MAX_9_7_1D_INPUT <= #[trigger] l_orig[i] <= MAX_9_7_1D_INPUT
            && lc0[i] == (((((l_orig[i] as i64) * (K_LOW as i64) + 32768i64) as i64) >> 16i64) as i32) by {
        let _ = sl_0[i][c];
    }
    assert forall|i: int| 0 <= i < hh implies
        -MAX_9_7_1D_INPUT <= #[trigger] h_orig[i] <= MAX_9_7_1D_INPUT
            && hc0[i] == (((((h_orig[i] as i64) * (K_HIGH as i64) + 32768i64) as i64) >> 16i64) as i32) by {
        let _ = sh_0[i][c];
    }
    assert forall|i: int| 0 <= i < lh implies -83_000_000i32 <= #[trigger] lc0[i] <= 83_000_000i32 by {
        let _ = sl_0[i][c];
    }
    assert forall|i: int| 0 <= i < hh implies -55_000_000i32 <= #[trigger] hc0[i] <= 55_000_000i32 by {
        let _ = sh_0[i][c];
    }
    assert forall|i: int| 0 <= i < lh implies -132_000_000i32 <= #[trigger] lc1[i] <= 132_000_000i32 by {
        let _ = sl_1[i][c];
    }
    assert forall|i: int| 0 <= i < hh implies -289_000_000i32 <= #[trigger] hc1[i] <= 289_000_000i32 by {
        let _ = sh_1[i][c];
    }
    assert forall|i: int| 0 <= i < lh implies -163_000_000i32 <= #[trigger] lc2[i] <= 163_000_000i32 by {
        let _ = sl_2[i][c];
    }
    assert forall|i: int| 0 <= i < hh implies -807_000_000i32 <= #[trigger] hc2[i] <= 807_000_000i32 by {
        let _ = sh_2[i][c];
    }
    assert forall|i: int| 0 <= i < lh implies {
        let nl = if low_first { if i == 0 { 0int } else { i - 1 } } else { i };
        let nr = if low_first { if i < hh { i } else { hh as int - 1 } } else { if i + 1 < hh { i + 1 } else { hh as int - 1 } };
        #[trigger] lc1[i] == (lc0[i] as int - (((((hc0[nl] as int + hc0[nr] as int) as i64 * (LIFT_0 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
    } by {
        let _ = sl_1[i][c];
    }
    assert forall|i: int| 0 <= i < hh implies {
        let nl = if !low_first { if i == 0 { 0int } else { i - 1 } } else { i };
        let nr = if !low_first { if i < lh { i } else { lh as int - 1 } } else { if i + 1 < lh { i + 1 } else { lh as int - 1 } };
        #[trigger] hc1[i] == (hc0[i] as int - (((((lc1[nl] as int + lc1[nr] as int) as i64 * (LIFT_1 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
    } by {
        let _ = sh_1[i][c];
    }
    assert forall|i: int| 0 <= i < lh implies {
        let nl = if low_first { if i == 0 { 0int } else { i - 1 } } else { i };
        let nr = if low_first { if i < hh { i } else { hh as int - 1 } } else { if i + 1 < hh { i + 1 } else { hh as int - 1 } };
        #[trigger] lc2[i] == (lc1[i] as int - (((((hc1[nl] as int + hc1[nr] as int) as i64 * (LIFT_2 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
    } by {
        let _ = sl_2[i][c];
    }
    assert forall|i: int| 0 <= i < hh implies {
        let nl = if !low_first { if i == 0 { 0int } else { i - 1 } } else { i };
        let nr = if !low_first { if i < lh { i } else { lh as int - 1 } } else { if i + 1 < lh { i + 1 } else { lh as int - 1 } };
        #[trigger] hc2[i] == (hc1[i] as int - (((((lc2[nl] as int + lc2[nr] as int) as i64 * (LIFT_3 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
    } by {
        let _ = sh_2[i][c];
    }
    dwt_row_9_7_proof(l_orig, h_orig, lc0, hc0, lc1, hc1, lc2, hc2, low_first);
}

#[verifier::spinoff_prover]
proof fn dwt_vertical_strip_lift_9_7_proof(
    plane_orig: Seq<i32>,
    stride: usize,
    x0: usize,
    sw: usize,
    low_first: bool,
    sl_0: Seq<[i32; STRIP_WIDTH]>,
    sh_0: Seq<[i32; STRIP_WIDTH]>,
    sl_1: Seq<[i32; STRIP_WIDTH]>,
    sh_1: Seq<[i32; STRIP_WIDTH]>,
    sl_2: Seq<[i32; STRIP_WIDTH]>,
    sh_2: Seq<[i32; STRIP_WIDTH]>,
)
    requires
        stride > 0 && 0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride,
        sl_0.len() + sh_0.len() >= 2 && sl_0.len() + sh_0.len() <= u32::MAX,
        sl_0.len() == crate::specs::part1_low_count((sl_0.len() + sh_0.len()) as u32, low_first) as nat,
        ((sl_0.len() + sh_0.len()) as nat) * (stride as nat) <= plane_orig.len(),
        sl_1.len() == sl_0.len() && sh_1.len() == sh_0.len(),
        sl_2.len() == sl_0.len() && sh_2.len() == sh_0.len(),
        strip16_gathered(plane_orig, stride as nat, 0, x0 as nat, sl_0.len(), sw as nat, true, K_LOW, sl_0),
        strip16_gathered(plane_orig, stride as nat, sl_0.len(), x0 as nat, sh_0.len(), sw as nat, true, K_HIGH, sh_0),
        forall|r: int, col: int| 0 <= r < sl_0.len() && 0 <= col < STRIP_WIDTH ==> -83_000_000i32 <= #[trigger] sl_0[r][col] <= 83_000_000i32,
        forall|r: int, col: int| 0 <= r < sh_0.len() && 0 <= col < STRIP_WIDTH ==> -55_000_000i32 <= #[trigger] sh_0[r][col] <= 55_000_000i32,
        forall|r: int, col: int| 0 <= r < sl_1.len() && 0 <= col < STRIP_WIDTH ==> -132_000_000i32 <= #[trigger] sl_1[r][col] <= 132_000_000i32,
        forall|r: int, col: int| 0 <= r < sh_1.len() && 0 <= col < STRIP_WIDTH ==> -289_000_000i32 <= #[trigger] sh_1[r][col] <= 289_000_000i32,
        forall|r: int, col: int| 0 <= r < sl_2.len() && 0 <= col < STRIP_WIDTH ==> -163_000_000i32 <= #[trigger] sl_2[r][col] <= 163_000_000i32,
        forall|r: int, col: int| 0 <= r < sh_2.len() && 0 <= col < STRIP_WIDTH ==> -807_000_000i32 <= #[trigger] sh_2[r][col] <= 807_000_000i32,
        forall|r: int, col: int| 0 <= r < sl_0.len() && 0 <= col < STRIP_WIDTH ==> {
            let hh = sh_0.len();
            let rl = if low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if low_first { if r < hh { r } else { hh as int - 1 } } else { if r + 1 < hh { r + 1 } else { hh as int - 1 } };
            #[trigger] sl_1[r][col]
                == (sl_0[r][col] as int
                    - (((((sh_0[rl][col] as int + sh_0[rr][col] as int) as i64 * (LIFT_0 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, col: int| 0 <= r < sh_0.len() && 0 <= col < STRIP_WIDTH ==> {
            let lh = sl_0.len();
            let rl = if !low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if !low_first { if r < lh { r } else { lh as int - 1 } } else { if r + 1 < lh { r + 1 } else { lh as int - 1 } };
            #[trigger] sh_1[r][col]
                == (sh_0[r][col] as int
                    - (((((sl_1[rl][col] as int + sl_1[rr][col] as int) as i64 * (LIFT_1 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, col: int| 0 <= r < sl_0.len() && 0 <= col < STRIP_WIDTH ==> {
            let hh = sh_0.len();
            let rl = if low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if low_first { if r < hh { r } else { hh as int - 1 } } else { if r + 1 < hh { r + 1 } else { hh as int - 1 } };
            #[trigger] sl_2[r][col]
                == (sl_1[r][col] as int
                    - (((((sh_1[rl][col] as int + sh_1[rr][col] as int) as i64 * (LIFT_2 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
        forall|r: int, col: int| 0 <= r < sh_0.len() && 0 <= col < STRIP_WIDTH ==> {
            let lh = sl_0.len();
            let rl = if !low_first { if r == 0 { 0int } else { r - 1 } } else { r };
            let rr = if !low_first { if r < lh { r } else { lh as int - 1 } } else { if r + 1 < lh { r + 1 } else { lh as int - 1 } };
            #[trigger] sh_2[r][col]
                == (sh_1[r][col] as int
                    - (((((sl_2[rl][col] as int + sl_2[rr][col] as int) as i64 * (LIFT_3 as i64) + 32768i64) as i64) >> 16i64) as int)) as i32
        },
    ensures
        forall|c: int| 0 <= c < sw ==> {
            crate::specs::part1_inverse_nine_seven(
                crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, 0, sl_0.len(), x0 as int + c),
                crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, sl_0.len(), sh_0.len(), x0 as int + c),
                low_first,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_interleave_i32(
                    #[trigger] strip16_col(sl_2, c),
                    strip16_col(sh_2, c),
                    low_first,
                )
            )
        },
{
    assert forall|c: int| 0 <= c < sw implies {
        crate::specs::part1_inverse_nine_seven(
            crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, 0, sl_0.len(), x0 as int + c),
            crate::specs::fast_dwt_i32_col(plane_orig, stride as nat, sl_0.len(), sh_0.len(), x0 as int + c),
            low_first,
        ) == Ok::<Seq<i64>, crate::DecodeError>(
            crate::specs::fast_dwt_interleave_i32(#[trigger] strip16_col(sl_2, c), strip16_col(sh_2, c), low_first)
        )
    } by {
        dwt_vertical_strip_lift_9_7_col_proof(
            plane_orig, stride, x0, sw, low_first, sl_0, sh_0, sl_1, sh_1, sl_2, sh_2, c,
        );
    }
}
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        stride > 0,
        0 < sw && sw <= STRIP_WIDTH && x0 + sw <= stride,
        strip_l.len() + strip_h.len() >= 2 && strip_l.len() + strip_h.len() <= u32::MAX,
        strip_l.len() == crate::specs::part1_low_count((strip_l.len() + strip_h.len()) as u32, low_first) as nat,
        ((strip_l.len() + strip_h.len()) as nat) * (stride as nat) <= plane_orig.len(),
        strip16_gathered(plane_orig@, stride as nat, 0, x0 as nat, strip_l.len() as nat, sw as nat, false, K_LOW, strip_l@),
        high_nz ==> strip16_gathered(plane_orig@, stride as nat, strip_l.len() as nat, x0 as nat, strip_h.len() as nat, sw as nat, false, K_LOW, strip_h@),
        !high_nz ==> (forall|row: int, c: int| 0 <= row < strip_h.len() && 0 <= c < sw ==>
            #[trigger] plane_orig@[(strip_l.len() as int + row) * (stride as int) + (x0 as int + c)] == 0i32),
    ensures
        final(strip_l).len() == old(strip_l).len(),
        final(strip_h).len() == old(strip_h).len(),
        forall|c: int| 0 <= c < sw ==> {
            crate::specs::part1_inverse_five_three(
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, 0, old(strip_l).len() as nat, x0 as int + c),
                crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, old(strip_l).len() as nat, old(strip_h).len() as nat, x0 as int + c),
                low_first,
            ) == Ok::<Seq<i64>, crate::DecodeError>(
                crate::specs::fast_dwt_interleave_i32(
                    #[trigger] strip16_col(final(strip_l)@, c),
                    strip16_col(final(strip_h)@, c),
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
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] sw: usize,
    low_first: bool,
    high_nz: bool,
    strip_l: &mut [[i32; STRIP_WIDTH]],
    strip_h: &mut [[i32; STRIP_WIDTH]],
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost lh = strip_l.len();
        let ghost hh = strip_h.len();
        let ghost sl_0 = strip_l@;
        let ghost sh_0: Seq<[i32; STRIP_WIDTH]>;
        let ghost sl_1: Seq<[i32; STRIP_WIDTH]>;
    }
    if high_nz {
        #[cfg(verus_keep_ghost)]
        proof! { sh_0 = strip_h@; }
        strip16_lift_5_3_update(strip_l, strip_h, low_first);
        #[cfg(verus_keep_ghost)]
        proof! { sl_1 = strip_l@; }
        strip16_lift_5_3_predict(strip_h, strip_l, low_first);
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            sh_0 = Seq::new(hh as nat, |_r: int| [0_i32; STRIP_WIDTH]);
            sl_1 = sl_0;
            assert((2i32 >> 2i32) == 0i32) by(bit_vector);
        }
        strip16_lift_5_3_predict_from_zero(strip_h, strip_l, low_first);
    }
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
                crate::specs::fast_dwt_interleave_i32(#[trigger] strip16_col(sl_1, c), strip16_col(sh_1, c), low_first)
            )
        } by {
            let x = x0 as int + c;
            let l_orig = Seq::new(lh as nat, |row: int| plane_orig@[row * (stride as int) + x]);
            let h_orig = Seq::new(hh as nat, |row: int| plane_orig@[(lh as int + row) * (stride as int) + x]);
            assert(crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, 0, lh as nat, x) =~= l_orig.map_values(|v: i32| v as i64));
            assert(crate::specs::fast_dwt_i32_col(plane_orig@, stride as nat, lh as nat, hh as nat, x) =~= h_orig.map_values(|v: i32| v as i64));
            let lc1 = strip16_col(sl_1, c);
            let hc1 = strip16_col(sh_1, c);
            assert(strip16_col(sl_0, c) =~= l_orig);
            assert(strip16_col(sh_0, c) =~= h_orig);
            assert forall|i: int| 0 <= i < lh implies -210_000_000i32 <= #[trigger] lc1[i] <= 210_000_000i32 by {
                let _ = sl_1[i][c];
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
        0 < sw && sw <= STRIP_WIDTH,
        strip_l.len() + strip_h.len() >= 2,
        strip_l.len() + strip_h.len() <= u32::MAX,
        strip_l.len() == crate::specs::part1_low_count((strip_l.len() + strip_h.len()) as u32, low_first) as nat,
        ((strip_l.len() + strip_h.len()) as nat) * (stride as nat) <= old(plane).len(),
        !high_nz ==> crate::specs::fast_dwt_region_zero(
            old(plane)@, stride as nat, x0 as nat, strip_l.len() as nat, sw as nat, strip_h.len() as nat,
        ),
    ensures
        final(plane).len() == old(plane).len(),
        final(strip_l).len() == old(strip_l).len(),
        final(strip_h).len() == old(strip_h).len(),
        result ==> (
            (forall|r: int, c: int|
                0 <= r && 0 <= c < stride && (r * (stride as int) + c) < old(plane).len()
                    && (r >= old(strip_l).len() + old(strip_h).len() || c < x0 || c >= x0 + sw) ==>
                    #[trigger] final(plane)[r * (stride as int) + c] == old(plane)[r * (stride as int) + c])
            && (forall|c: int| 0 <= c < sw ==> {
                crate::specs::part1_inverse_sequence(
                    crate::specs::fast_dwt_i32_col(old(plane)@, stride as nat, 0, old(strip_l).len() as nat, x0 as int + c),
                    crate::specs::fast_dwt_i32_col(old(plane)@, stride as nat, old(strip_l).len() as nat, old(strip_h).len() as nat, x0 as int + c),
                    low_first,
                    irreversible,
                ) == Ok::<Seq<i64>, crate::DecodeError>(
                    #[trigger] crate::specs::fast_dwt_i32_col(final(plane)@, stride as nat, 0, (old(strip_l).len() + old(strip_h).len()) as nat, x0 as int + c)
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
    low_first: bool,
    irreversible: bool,
    high_nz: bool,
    strip_l: &mut [[i32; STRIP_WIDTH]],
    strip_h: &mut [[i32; STRIP_WIDTH]],
) -> bool {
    let lh = strip_l.len();
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    let hh = strip_h.len();
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    let out_h = lh + hh;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((lh as nat) * (stride as nat) <= (out_h as nat) * (stride as nat)) by(nonlinear_arith)
            requires lh + hh == out_h;
        if !high_nz {
            assert forall|row: int, c: int| 0 <= row < hh && 0 <= c < sw implies
                #[trigger] plane@[(lh as int + row) * (stride as int) + (x0 as int + c)] == 0i32 by {
                assert(plane@[(lh as int + row) * (stride as int) + (x0 as int + c)] == 0i32);
            }
        }
    }
    if irreversible {
        if !gather_strip16_9_7::<K_LOW>(plane, stride, 0, x0, sw, strip_l) {
            return false;
        }
        if high_nz && !gather_strip16_9_7::<K_HIGH>(plane, stride, lh, x0, sw, strip_h) {
            return false;
        }
        dwt_vertical_strip_lift_9_7(plane, stride, x0, sw, low_first, high_nz, strip_l, strip_h);
    } else {
        if !gather_strip16_5_3(plane, stride, 0, x0, sw, strip_l) {
            return false;
        }
        if high_nz && !gather_strip16_5_3(plane, stride, lh, x0, sw, strip_h) {
            return false;
        }
        dwt_vertical_strip_lift_5_3(plane, stride, x0, sw, low_first, high_nz, strip_l, strip_h);
    }

    // Scatter strip_l and strip_h back into interleaved rows of plane[0..out_h, x0..x0+sw].
    scatter_strip16_rows(plane, stride, x0, sw, low_first, strip_l, strip_h);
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
                strip16_col(strip_l@, c),
                strip16_col(strip_h@, c),
                low_first,
            ));
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    ensures
        forall|k: int| 0 <= k < row.len() ==>
            (crate::specs::fast_dwt_oob_code(#[trigger] row@[k], MAX_5_3_1D_INPUT) | result) == result,
))]
#[inline(always)]
fn row_oob_5_3(row: &[i32]) -> u32 {
    let n = row.len();
    let mut oob = 0_u32;
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= n && n == row.len(),
            forall|k: int| 0 <= k < c ==>
                (crate::specs::fast_dwt_oob_code(#[trigger] row@[k], MAX_5_3_1D_INPUT) | oob) == oob,
        decreases n - c,
    ))]
    while c < n {
        let u = row[c].wrapping_add(MAX_5_3_1D_INPUT) as u32;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost old_oob = oob; }
        oob |= u;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: int| 0 <= k < c + 1 implies
                (crate::specs::fast_dwt_oob_code(#[trigger] row@[k], MAX_5_3_1D_INPUT) | oob) == oob by {
                if k < c {
                    let uk = crate::specs::fast_dwt_oob_code(row@[k], MAX_5_3_1D_INPUT);
                    crate::specs::fast_dwt_oob_or_monotone(uk, old_oob, u);
                } else {
                    crate::specs::fast_dwt_oob_or_monotone(u, old_oob, u);
                }
            }
        }
        c += 1;
    }
    oob
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        src.len() >= 2,
        old(dst).len() == 2 * src.len() || old(dst).len() == 2 * src.len() - 1,
        forall|i: int| 0 <= i < src.len() ==> -MAX_5_3_1D_INPUT <= #[trigger] src@[i] <= MAX_5_3_1D_INPUT,
    ensures
        final(dst).len() == old(dst).len(),
        forall|c: int| 0 <= c < final(dst).len() ==> {
            let i = c / 2;
            let a = src@[i];
            let b = if i + 1 < src.len() { src@[i + 1] } else { a };
            #[trigger] final(dst)@[c]
                == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                && -MAX_5_3_1D_INPUT <= final(dst)@[c] <= MAX_5_3_1D_INPUT
        },
))]
#[inline(always)]
fn upsample_row_5_3_disjoint(src: &[i32], dst: &mut [i32]) {
    let pairs = src.len() - 1;
    let s0 = &src[..pairs];
    let s1 = &src[1..pairs + 1];
    {
        let d = &mut dst[..2 * pairs];
        let mut i = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= pairs,
                pairs == src.len() - 1,
                s0.len() == pairs && s1.len() == pairs && d.len() == 2 * pairs,
                s0@ == src@.subrange(0, pairs as int),
                s1@ == src@.subrange(1, (pairs + 1) as int),
                forall|k: int| 0 <= k < src.len() ==> -MAX_5_3_1D_INPUT <= #[trigger] src@[k] <= MAX_5_3_1D_INPUT,
                forall|c: int| 0 <= c < 2 * i ==> {
                    let idx = c / 2;
                    let a = src@[idx];
                    let b = src@[idx + 1];
                    #[trigger] d@[c] == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                        && -MAX_5_3_1D_INPUT <= d@[c] <= MAX_5_3_1D_INPUT
                },
            decreases pairs - i,
        ))]
        while i < pairs {
            let a = s0[i];
            let b = s1[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                let sum = (a as int + b as int) as i32;
                assert(-MAX_5_3_1D_INPUT <= (sum >> 1i32) <= MAX_5_3_1D_INPUT) by(bit_vector)
                    requires -268_435_456i32 <= sum <= 268_435_456i32;
            }
            d[2 * i] = a;
            d[2 * i + 1] = (a + b) >> 1;
            i += 1;
        }
    }
    let last = src[pairs];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((((last as int) + (last as int)) as i32) >> 1i32 == last) by(bit_vector)
            requires -134_217_728i32 <= last <= 134_217_728i32;
    }
    dst[2 * pairs] = last;
    if dst.len() > 2 * pairs + 1 {
        dst[2 * pairs + 1] = last;
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        lw >= 2,
        old(row).len() == 2 * lw || old(row).len() == 2 * lw - 1,
        forall|i: int| 0 <= i < lw ==> -MAX_5_3_1D_INPUT <= #[trigger] old(row)@[i] <= MAX_5_3_1D_INPUT,
    ensures
        final(row).len() == old(row).len(),
        forall|c: int| 0 <= c < final(row).len() ==> {
            let i = c / 2;
            let a = old(row)@[i];
            let b = if i + 1 < lw { old(row)@[i + 1] } else { a };
            #[trigger] final(row)@[c]
                == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                && -MAX_5_3_1D_INPUT <= final(row)@[c] <= MAX_5_3_1D_INPUT
        },
))]
#[inline(always)]
fn upsample_row0_5_3_in_place(row: &mut [i32], lw: usize) {
    let out_w = row.len();
    let mut right = row[lw - 1];
    let mut ci = lw;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ci <= lw && lw >= 2,
            out_w == row.len() && out_w == old(row).len(),
            out_w == 2 * lw || out_w == 2 * lw - 1,
            ci < lw ==> right == old(row)@[ci as int],
            ci == lw ==> right == old(row)@[lw - 1],
            forall|k: int| 0 <= k < lw ==> -MAX_5_3_1D_INPUT <= #[trigger] old(row)@[k] <= MAX_5_3_1D_INPUT,
            forall|c: int| 0 <= c < ci ==> row@[c] == #[trigger] old(row)@[c],
            forall|c: int| 2 * ci <= c < out_w ==> {
                let i = c / 2;
                let a = old(row)@[i];
                let b = if i + 1 < lw { old(row)@[i + 1] } else { a };
                #[trigger] row@[c]
                    == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                    && -MAX_5_3_1D_INPUT <= row@[c] <= MAX_5_3_1D_INPUT
            },
        decreases ci,
    ))]
    while ci > 0 {
        let idx = ci - 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(row@[idx as int] == old(row)@[idx as int]);
            assert(-MAX_5_3_1D_INPUT <= row@[idx as int] <= MAX_5_3_1D_INPUT);
            assert(-MAX_5_3_1D_INPUT <= right <= MAX_5_3_1D_INPUT);
        }
        let a = row[idx];
        let avg = (a + right) >> 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            let sum = (a as int + right as int) as i32;
            assert(-MAX_5_3_1D_INPUT <= (sum >> 1i32) <= MAX_5_3_1D_INPUT) by(bit_vector)
                requires -268_435_456i32 <= sum <= 268_435_456i32;
        }
        if 2 * idx + 1 < out_w {
            row[2 * idx + 1] = avg;
        }
        row[2 * idx] = a;
        right = a;
        ci = idx;
    }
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
            1 <= rem && rem <= lh,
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
    while rem > 1 {
        let row = rem - 1;
        let dst_row = 2 * row;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(row * stride + lw <= (row + 1) * stride
                && (row + 1) * stride <= dst_row * stride
                && dst_row * stride + out_w <= (dst_row + 1) * stride
                && (dst_row + 1) * stride <= out_h * stride) by(nonlinear_arith)
                requires row >= 1, row < lh, dst_row == 2 * row, dst_row < out_h,
                    lw <= out_w, out_w <= stride;
        }
        let src_off = row * stride;
        let dst_off = dst_row * stride;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = plane@;
            let ghost src_seq: Seq<i32>;
        }
        {
            let (src_part, dst_part) = plane.split_at_mut(dst_off);
            let src = &src_part[src_off..src_off + lw];
            #[cfg(verus_keep_ghost)]
            proof! {
                src_seq = src@;
                assert forall|k: int| 0 <= k < lw implies
                    src@[k] == old(plane)[row * (stride as int) + k]
                        && -MAX_5_3_1D_INPUT <= #[trigger] src@[k] <= MAX_5_3_1D_INPUT by {
                    assert(src@[k] == before[src_off as int + k]);
                    assert(before[row * (stride as int) + k] == old(plane)[row * (stride as int) + k]);
                }
            }
            upsample_row_5_3_disjoint(src, &mut dst_part[..out_w]);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|idx: int| 0 <= idx < plane.len() && (idx < dst_off || idx >= dst_off + out_w) implies
                plane@[idx] == before[idx] by {};
            assert forall|r2: int, c: int| 0 <= r2 < row && 0 <= c < lw implies
                plane@[r2 * (stride as int) + c] == #[trigger] old(plane)[r2 * (stride as int) + c] by {
                let idx = r2 * (stride as int) + c;
                assert(idx < dst_off as int) by(nonlinear_arith)
                    requires idx == r2 * (stride as int) + c, 0 <= r2 < row, 0 <= c < lw, lw <= stride, dst_off == dst_row * stride, dst_row == 2 * row;
                assert(plane@[idx] == before[idx]);
            }
            assert forall|r2: int, c: int|
                0 <= r2 && 0 <= c < stride && (r2 * (stride as int) + c) < plane.len()
                    && (r2 >= out_h || c >= out_w) implies
                plane@[r2 * (stride as int) + c] == #[trigger] old(plane)[r2 * (stride as int) + c] by {
                let idx = r2 * (stride as int) + c;
                if r2 < dst_row as int {
                    assert(idx < dst_off as int) by(nonlinear_arith)
                        requires idx == r2 * (stride as int) + c, 0 <= r2 < dst_row, 0 <= c < stride, dst_off == dst_row * stride;
                } else if r2 > dst_row as int {
                    assert(idx >= (dst_off + out_w) as int) by(nonlinear_arith)
                        requires idx == r2 * (stride as int) + c, r2 > dst_row, c >= 0, out_w <= stride, dst_off == dst_row * stride;
                } else {
                    assert(c >= out_w as int);
                    assert(idx >= (dst_off + out_w) as int);
                }
                assert(plane@[idx] == before[idx]);
            }
            assert forall|r2: int, c: int| row <= r2 < lh && 0 <= c < out_w implies {
                let i = c / 2;
                let a = old(plane)[r2 * (stride as int) + i];
                let b = if i + 1 < lw { old(plane)[r2 * (stride as int) + i + 1] } else { a };
                #[trigger] plane@[(2 * r2) * (stride as int) + c]
                    == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                    && -MAX_5_3_1D_INPUT <= plane@[(2 * r2) * (stride as int) + c] <= MAX_5_3_1D_INPUT
            } by {
                if r2 > row as int {
                    let idx = (2 * r2) * (stride as int) + c;
                    assert(idx >= (dst_off + out_w) as int && idx < plane.len()) by(nonlinear_arith)
                        requires idx == (2 * r2) * (stride as int) + c, r2 > row, r2 < lh, 2 * r2 < out_h,
                            dst_row == 2 * row, dst_off == dst_row * stride, 0 <= c < out_w, out_w <= stride,
                            (out_h as nat) * (stride as nat) <= plane.len();
                    assert(plane@[idx] == before[idx]);
                } else {
                    let i = c / 2;
                    assert(src_seq[i] == old(plane)[row * (stride as int) + i]);
                    if i + 1 < lw {
                        assert(src_seq[i + 1] == old(plane)[row * (stride as int) + i + 1]);
                    }
                    assert(plane@[(2 * r2) * (stride as int) + c] == plane@[dst_off as int + c]);
                }
            }
        }
        rem = row;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before0 = plane@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(out_w <= plane.len()) by(nonlinear_arith)
            requires out_w <= stride, out_h >= 4, (out_h as nat) * (stride as nat) <= plane.len();
        assert forall|c: int| 0 <= c < lw implies
            plane@[c] == old(plane)[c]
                && -MAX_5_3_1D_INPUT <= #[trigger] plane@[c] <= MAX_5_3_1D_INPUT by {
            assert(0int * (stride as int) + c == c);
            let _ = old(plane)[0int * (stride as int) + c];
        }
    }
    upsample_row0_5_3_in_place(&mut plane[..out_w], lw);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|r2: int, c: int|
            0 <= r2 && 0 <= c < stride && (r2 * (stride as int) + c) < plane.len()
                && (r2 >= out_h || c >= out_w) implies
            #[trigger] plane@[r2 * (stride as int) + c] == old(plane)[r2 * (stride as int) + c] by {
            let idx = r2 * (stride as int) + c;
            assert(idx >= out_w as int) by(nonlinear_arith)
                requires idx == r2 * (stride as int) + c, 0 <= r2, 0 <= c < stride, out_w <= stride, r2 >= out_h || c >= out_w, out_h >= 4;
            assert(plane@[idx] == before0[idx]);
        }
        assert forall|r2: int, c: int| 0 <= r2 < lh && 0 <= c < out_w implies {
            let i = c / 2;
            let a = old(plane)[r2 * (stride as int) + i];
            let b = if i + 1 < lw { old(plane)[r2 * (stride as int) + i + 1] } else { a };
            #[trigger] plane@[(2 * r2) * (stride as int) + c]
                == if c % 2 == 0 { a } else { (((a as int) + (b as int)) as i32) >> 1i32 }
                && -MAX_5_3_1D_INPUT <= plane@[(2 * r2) * (stride as int) + c] <= MAX_5_3_1D_INPUT
        } by {
            if r2 > 0 {
                let idx = (2 * r2) * (stride as int) + c;
                assert(idx >= out_w as int && idx < plane.len()) by(nonlinear_arith)
                    requires idx == (2 * r2) * (stride as int) + c, 1 <= r2 < lh, 2 * r2 < out_h,
                        0 <= c < out_w, out_w <= stride, (out_h as nat) * (stride as nat) <= plane.len();
                assert(plane@[idx] == before0[idx]);
            } else {
                let i = c / 2;
                assert(0int * (stride as int) + i == i);
                assert(before0[i] == old(plane)[0int * (stride as int) + i]);
                if i + 1 < lw {
                    assert(0int * (stride as int) + i + 1 == i + 1);
                    assert(before0[i + 1] == old(plane)[0int * (stride as int) + i + 1]);
                }
                assert((2 * r2) * (stride as int) + c == c);
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(
    requires
        top.len() == old(mid).len() && bot.len() == old(mid).len(),
        forall|c: int| 0 <= c < top.len() ==> -MAX_5_3_1D_INPUT <= #[trigger] top@[c] <= MAX_5_3_1D_INPUT,
        forall|c: int| 0 <= c < bot.len() ==> -MAX_5_3_1D_INPUT <= #[trigger] bot@[c] <= MAX_5_3_1D_INPUT,
    ensures
        final(mid).len() == old(mid).len(),
        forall|c: int| 0 <= c < final(mid).len() ==>
            #[trigger] final(mid)@[c] == (((top@[c] as int) + (bot@[c] as int)) as i32) >> 1i32,
))]
#[inline(always)]
fn avg_row_5_3(top: &[i32], bot: &[i32], mid: &mut [i32]) {
    let n = mid.len();
    let top = &top[..n];
    let bot = &bot[..n];
    let mut c = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= n && n == mid.len() && n == old(mid).len() && n == top.len() && n == bot.len(),
            forall|k: int| 0 <= k < n ==> -MAX_5_3_1D_INPUT <= #[trigger] top@[k] <= MAX_5_3_1D_INPUT,
            forall|k: int| 0 <= k < n ==> -MAX_5_3_1D_INPUT <= #[trigger] bot@[k] <= MAX_5_3_1D_INPUT,
            forall|k: int| 0 <= k < c ==>
                #[trigger] mid@[k] == (((top@[k] as int) + (bot@[k] as int)) as i32) >> 1i32,
        decreases n - c,
    ))]
    while c < n {
        mid[c] = (top[c] + bot[c]) >> 1;
        c += 1;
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
    let mid_rows = lh - 1;
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= mid_rows,
            out_w >= 4 && out_h >= 4 && out_w <= stride,
            lh == out_h / 2 + out_h % 2 && hh == out_h - lh && mid_rows == lh - 1,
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
                let b = old(plane)[(2 * row + 2) * (stride as int) + c];
                #[trigger] plane@[(2 * row + 1) * (stride as int) + c] == (((a as int) + (b as int)) as i32) >> 1i32
            },
        decreases mid_rows - r,
    ))]
    while r < mid_rows {
        let top_row = 2 * r;
        let dst_row = 2 * r + 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(top_row * stride + out_w <= dst_row * stride
                && dst_row * stride + stride + out_w <= (dst_row + 2) * stride
                && (dst_row + 2) * stride <= out_h * stride) by(nonlinear_arith)
                requires r < mid_rows, mid_rows == lh - 1, 2 * lh - 1 <= out_h,
                    top_row == 2 * r, dst_row == 2 * r + 1, out_w <= stride;
        }
        let top_off = top_row * stride;
        let mid_off = dst_row * stride;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = plane@;
            let ghost top_seq: Seq<i32>;
            let ghost bot_seq: Seq<i32>;
        }
        {
            let (above, rest) = plane.split_at_mut(mid_off);
            let (mid_row, below) = rest.split_at_mut(stride);
            let top = &above[top_off..top_off + out_w];
            let bot = &below[..out_w];
            #[cfg(verus_keep_ghost)]
            proof! {
                top_seq = top@;
                bot_seq = bot@;
                assert forall|col: int| 0 <= col < out_w implies
                    top@[col] == old(plane)[(2 * r) * (stride as int) + col]
                        && -MAX_5_3_1D_INPUT <= #[trigger] top@[col] <= MAX_5_3_1D_INPUT by {
                    assert(top@[col] == before[(2 * r) * (stride as int) + col]);
                }
                assert forall|col: int| 0 <= col < out_w implies
                    bot@[col] == old(plane)[(2 * (r + 1)) * (stride as int) + col]
                        && -MAX_5_3_1D_INPUT <= #[trigger] bot@[col] <= MAX_5_3_1D_INPUT by {
                    assert(mid_off as int + stride as int + col == (2 * (r + 1)) * (stride as int) + col) by(nonlinear_arith)
                        requires mid_off == (2 * r + 1) * stride;
                    assert(bot@[col] == before[(2 * (r + 1)) * (stride as int) + col]);
                }
            }
            avg_row_5_3(top, bot, &mut mid_row[..out_w]);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|idx: int| 0 <= idx < plane.len() && (idx < mid_off || idx >= mid_off + out_w) implies
                plane@[idx] == before[idx] by {};
            assert forall|row: int, col: int|
                0 <= row && 0 <= col < stride && (row * (stride as int) + col) < plane.len()
                    && (row >= out_h || col >= out_w) implies
                plane@[row * (stride as int) + col] == #[trigger] old(plane)[row * (stride as int) + col] by {
                let idx = row * (stride as int) + col;
                if row < dst_row as int {
                    assert(idx < mid_off as int) by(nonlinear_arith)
                        requires idx == row * (stride as int) + col, 0 <= row < dst_row, 0 <= col < stride, mid_off == dst_row * stride;
                } else if row > dst_row as int {
                    assert(idx >= (mid_off + out_w) as int) by(nonlinear_arith)
                        requires idx == row * (stride as int) + col, row > dst_row, col >= 0, out_w <= stride, mid_off == dst_row * stride;
                } else {
                    assert(col >= out_w as int);
                    assert(idx >= (mid_off + out_w) as int);
                }
                assert(plane@[idx] == before[idx]);
            }
            assert forall|row: int, col: int| 0 <= row < lh && 0 <= col < out_w implies
                plane@[(2 * row) * (stride as int) + col] == #[trigger] old(plane)[(2 * row) * (stride as int) + col] by {
                let idx = (2 * row) * (stride as int) + col;
                if 2 * row < dst_row as int {
                    assert(idx < mid_off as int && idx < plane.len()) by(nonlinear_arith)
                        requires idx == (2 * row) * (stride as int) + col, 0 <= 2 * row < dst_row, 2 * row < out_h,
                            0 <= col < out_w, out_w <= stride, mid_off == dst_row * stride,
                            (out_h as nat) * (stride as nat) <= plane.len();
                } else {
                    assert(2 * row > dst_row as int);
                    assert(idx >= (mid_off + out_w) as int && idx < plane.len()) by(nonlinear_arith)
                        requires idx == (2 * row) * (stride as int) + col, 2 * row > dst_row, 2 * row < out_h,
                            0 <= col < out_w, out_w <= stride, mid_off == dst_row * stride,
                            (out_h as nat) * (stride as nat) <= plane.len();
                }
                assert(plane@[idx] == before[idx]);
            }
            assert forall|row: int, col: int| 0 <= row < r + 1 && 0 <= col < out_w implies {
                let a = old(plane)[(2 * row) * (stride as int) + col];
                let b = old(plane)[(2 * row + 2) * (stride as int) + col];
                #[trigger] plane@[(2 * row + 1) * (stride as int) + col] == (((a as int) + (b as int)) as i32) >> 1i32
            } by {
                if row < r as int {
                    let idx = (2 * row + 1) * (stride as int) + col;
                    assert(idx < mid_off as int) by(nonlinear_arith)
                        requires idx == (2 * row + 1) * (stride as int) + col, 0 <= row < r, dst_row == 2 * r + 1, mid_off == dst_row * stride, 0 <= col < out_w, out_w <= stride;
                    assert(plane@[idx] == before[idx]);
                } else {
                    assert(row == r as int);
                    assert(top_seq[col] == old(plane)[(2 * row) * (stride as int) + col]);
                    assert(bot_seq[col] == old(plane)[(2 * row + 2) * (stride as int) + col]);
                    assert(plane@[(2 * row + 1) * (stride as int) + col] == plane@[mid_off as int + col]);
                }
            }
        }
        r += 1;
    }
    if hh > mid_rows {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((2 * mid_rows) * stride + out_w <= (2 * mid_rows + 1) * stride
                && (2 * mid_rows + 1) * stride + out_w <= out_h * stride) by(nonlinear_arith)
                requires hh > mid_rows, hh == out_h - lh, mid_rows == lh - 1, lh == out_h / 2 + out_h % 2,
                    out_w <= stride;
        }
        let top_off = (2 * mid_rows) * stride;
        let last_mid_off = (2 * mid_rows + 1) * stride;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = plane@; }
        {
            let (above, rest) = plane.split_at_mut(last_mid_off);
            rest[..out_w].copy_from_slice(&above[top_off..top_off + out_w]);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|idx: int| 0 <= idx < plane.len() && (idx < last_mid_off || idx >= last_mid_off + out_w) implies
                plane@[idx] == before[idx] by {};
            assert forall|row: int, col: int|
                0 <= row && 0 <= col < stride && (row * (stride as int) + col) < plane.len()
                    && (row >= out_h || col >= out_w) implies
                #[trigger] plane@[row * (stride as int) + col] == old(plane)[row * (stride as int) + col] by {
                let idx = row * (stride as int) + col;
                let dst_row = (2 * mid_rows + 1) as int;
                if row < dst_row {
                    assert(idx < last_mid_off as int) by(nonlinear_arith)
                        requires idx == row * (stride as int) + col, 0 <= row < dst_row, 0 <= col < stride, last_mid_off == dst_row * stride;
                } else if row > dst_row {
                    assert(idx >= (last_mid_off + out_w) as int) by(nonlinear_arith)
                        requires idx == row * (stride as int) + col, row > dst_row, col >= 0, out_w <= stride, last_mid_off == dst_row * stride;
                } else {
                    assert(col >= out_w as int);
                    assert(idx >= (last_mid_off + out_w) as int);
                }
                assert(plane@[idx] == before[idx]);
            }
            assert forall|row: int, col: int| 0 <= row < lh && 0 <= col < out_w implies
                #[trigger] plane@[(2 * row) * (stride as int) + col] == old(plane)[(2 * row) * (stride as int) + col] by {
                let idx = (2 * row) * (stride as int) + col;
                assert(idx < last_mid_off as int) by(nonlinear_arith)
                    requires idx == (2 * row) * (stride as int) + col, 0 <= row < lh, mid_rows == lh - 1,
                        last_mid_off == (2 * mid_rows + 1) * stride, 0 <= col < out_w, out_w <= stride;
                assert(plane@[idx] == before[idx]);
            }
            assert forall|row: int, col: int| 0 <= row < out_h - lh && 0 <= col < out_w implies {
                let a = old(plane)[(2 * row) * (stride as int) + col];
                let b = if 2 * row + 2 < out_h { old(plane)[(2 * row + 2) * (stride as int) + col] } else { a };
                #[trigger] plane@[(2 * row + 1) * (stride as int) + col] == (((a as int) + (b as int)) as i32) >> 1i32
            } by {
                if row < mid_rows as int {
                    let idx = (2 * row + 1) * (stride as int) + col;
                    assert(idx < last_mid_off as int) by(nonlinear_arith)
                        requires idx == (2 * row + 1) * (stride as int) + col, 0 <= row < mid_rows,
                            last_mid_off == (2 * mid_rows + 1) * stride, 0 <= col < out_w, out_w <= stride;
                    assert(plane@[idx] == before[idx]);
                } else {
                    assert(row == mid_rows as int && 2 * row + 2 == out_h as int);
                    let a = old(plane)[(2 * row) * (stride as int) + col];
                    assert(before[top_off as int + col] == a);
                    assert(plane@[last_mid_off as int + col] == a);
                    assert((((a as int) + (a as int)) as i32) >> 1i32 == a) by(bit_vector)
                        requires -134_217_728i32 <= a <= 134_217_728i32;
                }
            }
        }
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
    let mut oob = 0_u32;
    let mut r = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r <= lh,
            lw <= out_w && out_w <= stride,
            (out_h as nat) * (stride as nat) <= plane.len(),
            lh <= out_h,
            plane@ == old(plane)@,
            forall|row: int, c: int| 0 <= row < r && 0 <= c < lw ==>
                (crate::specs::fast_dwt_oob_code(#[trigger] plane@[row * (stride as int) + c], MAX_5_3_1D_INPUT) | oob) == oob,
        decreases lh - r,
    ))]
    while r < lh {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r * stride + lw <= (r + 1) * stride && (r + 1) * stride <= out_h * stride) by(nonlinear_arith)
                requires r < lh, lh <= out_h, lw <= stride;
        }
        let row_off = r * stride;
        let row_slice = &plane[row_off..row_off + lw];
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost oob_before = oob; }
        let row_oob = row_oob_5_3(row_slice);
        oob |= row_oob;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|row: int, col: int| 0 <= row < r + 1 && 0 <= col < lw implies
                (crate::specs::fast_dwt_oob_code(#[trigger] plane@[row * (stride as int) + col], MAX_5_3_1D_INPUT) | oob) == oob by {
                if row < r as int {
                    let uk = crate::specs::fast_dwt_oob_code(plane@[row * (stride as int) + col], MAX_5_3_1D_INPUT);
                    crate::specs::fast_dwt_oob_or_monotone(uk, oob_before, row_oob);
                } else {
                    assert(row_slice@[col] == plane@[row * (stride as int) + col]);
                    let uk = crate::specs::fast_dwt_oob_code(row_slice@[col], MAX_5_3_1D_INPUT);
                    crate::specs::fast_dwt_oob_or_monotone(row_oob, oob_before, row_oob);
                    crate::specs::fast_dwt_oob_or_trans(uk, row_oob, oob);
                }
            }
        }
        r += 1;
    }
    if oob >= 268_435_456 {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|row: int, c: int| 0 <= row < lh && 0 <= c < lw implies
            -MAX_5_3_1D_INPUT <= #[trigger] plane@[row * (stride as int) + c] <= MAX_5_3_1D_INPUT by {
            crate::specs::fast_dwt_oob_check_implies_range(
                plane@[row * (stride as int) + c],
                oob,
                MAX_5_3_1D_INPUT,
                268_435_456u32,
            );
        }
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
        old(l_buf).len() == lw && old(h_buf).len() == hw,
        !ll_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, 0, lw as nat, lh as nat),
        !hl_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, 0, hw as nat, lh as nat),
        !lh_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, lh as nat, lw as nat, hh as nat),
        !hh_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat),
    ensures
        final(plane).len() == old(plane).len(),
        result ==> (
            (forall|row: int, c: int|
                0 <= row && 0 <= c < stride && (row * (stride as int) + c) < old(plane).len()
                    && (row >= out_h || c >= out_w) ==>
                    #[trigger] final(plane)[row * (stride as int) + c] == old(plane)[row * (stride as int) + c])
            && (!lh_nz && !hh_nz ==>
                crate::specs::fast_dwt_region_zero(final(plane)@, stride as nat, 0, lh as nat, out_w as nat, hh as nat))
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
fn dwt_horizontal_rows_with_bufs_i32(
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
    ll_nz: bool,
    hl_nz: bool,
    lh_nz: bool,
    hh_nz: bool,
    l_buf: &mut [i32],
    h_buf: &mut [i32],
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost orig = plane@;
    }
    let top_nz = ll_nz || hl_nz;
    let bot_nz = lh_nz || hh_nz;
    #[cfg(verus_keep_ghost)]
    proof! {
        if !bot_nz {
            assert forall|row: int, c: int| 0 <= row < hh && 0 <= c < out_w implies
                #[trigger] plane@[(lh as int + row) * (stride as int) + c] == 0i32 by {
                if c < lw {
                    assert(orig[(lh as int + row) * (stride as int) + (0int + c)] == 0i32);
                } else {
                    assert(orig[(lh as int + row) * (stride as int) + (lw as int + (c - lw as int))] == 0i32);
                }
            }
        }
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
            l_buf.len() == lw && h_buf.len() == hw,
            top_nz == (ll_nz || hl_nz) && bot_nz == (lh_nz || hh_nz),
            !ll_nz ==> crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, 0, lw as nat, lh as nat),
            !hl_nz ==> crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, 0, hw as nat, lh as nat),
            !lh_nz ==> crate::specs::fast_dwt_region_zero(orig, stride as nat, 0, lh as nat, lw as nat, hh as nat),
            !hh_nz ==> crate::specs::fast_dwt_region_zero(orig, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat),
            !bot_nz ==> (forall|row: int, c: int|
                0 <= row < hh && 0 <= c < out_w ==>
                    #[trigger] plane@[(lh as int + row) * (stride as int) + c] == 0i32),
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
            let high_nz = if y < lh { hl_nz } else { hh_nz };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before_y = plane@;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if !high_nz {
                    assert forall|k: int| 0 <= k < hw implies
                        #[trigger] plane@[(y * stride + lw) as int + k] == 0i32 by {
                        assert((y * stride + lw) as int + k < (out_h * stride) as int) by(nonlinear_arith)
                            requires y < out_h, 0 <= k < hw, lw + hw == out_w, out_w <= stride;
                        let _ = orig[(y as int) * (stride as int) + (lw as int + k)];
                        if y < lh {
                            assert(orig[(0int + y as int) * (stride as int) + (lw as int + k)] == 0i32);
                        } else {
                            assert(orig[(lh as int + (y as int - lh as int)) * (stride as int) + (lw as int + k)] == 0i32);
                        }
                    }
                }
            }
            if !dwt_row_i32(
                plane,
                y * stride,
                lw,
                hw,
                low_pass_first_x,
                irreversible,
                high_nz,
                l_buf,
                h_buf,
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
                if !bot_nz {
                    assert(y < lh);
                    assert forall|row: int, c: int| 0 <= row < hh && 0 <= c < out_w implies
                        #[trigger] plane@[(lh as int + row) * (stride as int) + c] == 0i32 by {
                        let k = (lh as int + row) * (stride as int) + c;
                        assert(k >= (y * stride + out_w) as int && k < (out_h * stride) as int) by(nonlinear_arith)
                            requires k == (lh as int + row) * (stride as int) + c,
                                y < lh, 0 <= row < hh, 0 <= c < out_w, out_w <= stride, lh + hh == out_h;
                        assert(plane@[k] == before_y[k]);
                    }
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
    #[cfg(verus_keep_ghost)]
    proof! {
        if !lh_nz && !hh_nz {
            assert forall|row: int, c: int| 0 <= row < hh && 0 <= c < out_w implies
                #[trigger] plane@[(lh as int + row) * (stride as int) + (0int + c)] == 0i32 by {
                assert(plane@[(lh as int + row) * (stride as int) + c] == 0i32);
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride > 0,
        out_w > 0 && out_h > 0 && out_w <= stride,
        out_w <= u32::MAX && out_h <= u32::MAX,
        lw + hw == out_w && lh + hh == out_h,
        lw == crate::specs::part1_low_count(out_w as u32, low_pass_first_x) as nat,
        (out_h as nat) * (stride as nat) <= old(plane).len(),
        !ll_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, 0, lw as nat, lh as nat),
        !hl_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, 0, hw as nat, lh as nat),
        !lh_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, lh as nat, lw as nat, hh as nat),
        !hh_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, lw as nat, lh as nat, hw as nat, hh as nat),
    ensures
        final(plane).len() == old(plane).len(),
        result ==> (
            (forall|row: int, c: int|
                0 <= row && 0 <= c < stride && (row * (stride as int) + c) < old(plane).len()
                    && (row >= out_h || c >= out_w) ==>
                    #[trigger] final(plane)[row * (stride as int) + c] == old(plane)[row * (stride as int) + c])
            && (!lh_nz && !hh_nz ==>
                crate::specs::fast_dwt_region_zero(final(plane)@, stride as nat, 0, lh as nat, out_w as nat, hh as nat))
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
    hh: usize,
    out_w: usize,
    out_h: usize,
    low_pass_first_x: bool,
    irreversible: bool,
    ll_nz: bool,
    hl_nz: bool,
    lh_nz: bool,
    hh_nz: bool,
    scratch: &mut FastDwtScratch,
) -> bool {
    if lw <= INLINE_LINE_CAP && hw <= INLINE_LINE_CAP {
        dwt_horizontal_rows_with_bufs_i32(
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
            ll_nz,
            hl_nz,
            lh_nz,
            hh_nz,
            &mut scratch.l_inline[..lw],
            &mut scratch.h_inline[..hw],
        )
    } else {
        if !ensure_i32_len(&mut scratch.l_buf, lw) || !ensure_i32_len(&mut scratch.h_buf, hw) {
            return false;
        }
        dwt_horizontal_rows_with_bufs_i32(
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
            ll_nz,
            hl_nz,
            lh_nz,
            hh_nz,
            &mut scratch.l_buf,
            &mut scratch.h_buf,
        )
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride > 0,
        out_w > 0 && out_h >= 2 && out_w <= stride && out_h <= u32::MAX,
        lh + hh == out_h,
        lh == crate::specs::part1_low_count(out_h as u32, low_pass_first_y) as nat,
        (out_h as nat) * (stride as nat) <= old(plane).len(),
        old(strip_l).len() == lh && old(strip_h).len() == hh,
        !high_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, lh as nat, out_w as nat, hh as nat),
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
fn dwt_vertical_strips_with_bufs_i32(
    plane: &mut [i32],
    stride: usize,
    out_w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] out_h: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] lh: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] hh: usize,
    low_pass_first_y: bool,
    irreversible: bool,
    high_nz: bool,
    strip_l: &mut [[i32; STRIP_WIDTH]],
    strip_h: &mut [[i32; STRIP_WIDTH]],
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost after_h = plane@;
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
            strip_l.len() == lh && strip_h.len() == hh,
            !high_nz ==> crate::specs::fast_dwt_region_zero(after_h, stride as nat, 0, lh as nat, out_w as nat, hh as nat),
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
        let sw = if rem < STRIP_WIDTH { rem } else { STRIP_WIDTH };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before_strip = plane@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if !high_nz {
                assert forall|row: int, c: int| 0 <= row < hh && 0 <= c < sw implies
                    #[trigger] plane@[(lh as int + row) * (stride as int) + (x0 as int + c)] == 0i32 by {
                    assert((lh as int + row) * (stride as int) + (x0 as int + c) < (out_h as int) * (stride as int)) by(nonlinear_arith)
                        requires 0 <= row < hh, lh + hh == out_h, 0 <= c < sw, x0 + sw <= out_w, out_w <= stride;
                    let _ = after_h[(lh as int + row) * (stride as int) + (x0 as int + c)];
                    assert(after_h[(lh as int + row) * (stride as int) + (0int + (x0 as int + c))] == 0i32);
                }
            }
        }
        if !dwt_vertical_strip_i32(
            plane,
            stride,
            x0,
            sw,
            out_w,
            low_pass_first_y,
            irreversible,
            high_nz,
            strip_l,
            strip_h,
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
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verus_spec(result =>
    requires
        stride > 0,
        out_w > 0 && out_h >= 2 && out_w <= stride && out_h <= u32::MAX,
        lh + hh == out_h,
        lh == crate::specs::part1_low_count(out_h as u32, low_pass_first_y) as nat,
        (out_h as nat) * (stride as nat) <= old(plane).len(),
        !high_nz ==> crate::specs::fast_dwt_region_zero(old(plane)@, stride as nat, 0, lh as nat, out_w as nat, hh as nat),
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
    out_h: usize,
    lh: usize,
    hh: usize,
    low_pass_first_y: bool,
    irreversible: bool,
    high_nz: bool,
    scratch: &mut FastDwtScratch,
) -> bool {
    if lh <= INLINE_STRIP_CAP && hh <= INLINE_STRIP_CAP {
        dwt_vertical_strips_with_bufs_i32(
            plane,
            stride,
            out_w,
            out_h,
            lh,
            hh,
            low_pass_first_y,
            irreversible,
            high_nz,
            &mut scratch.strip_l_inline[..lh],
            &mut scratch.strip_h_inline[..hh],
        )
    } else {
        if !ensure_strip_len(&mut scratch.strip_l, lh)
            || !ensure_strip_len(&mut scratch.strip_h, hh)
        {
            return false;
        }
        dwt_vertical_strips_with_bufs_i32(
            plane,
            stride,
            out_w,
            out_h,
            lh,
            hh,
            low_pass_first_y,
            irreversible,
            high_nz,
            &mut scratch.strip_l,
            &mut scratch.strip_h,
        )
    }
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
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    if crate::deadline::checkpoint().is_err() {
        return false;
    }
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

    // General path: horizontal rows in place, then 16-column L1-resident vertical strips.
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
        ll_nz,
        hl_nz,
        lh_nz,
        hh_nz,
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
        bot_nz,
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
#[verifier::rlimit(40)]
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
    fn verify_level_bit_exact_with_scratch(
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
        scratch: &mut FastDwtScratch,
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
            scratch,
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
        let mut scratch = FastDwtScratch::new();
        verify_level_bit_exact_with_scratch(
            out_w,
            out_h,
            stride,
            low_pass_first_x,
            low_pass_first_y,
            reversible,
            ll_nz,
            hl_nz,
            lh_nz,
            hh_nz,
            scale,
            &mut scratch,
        );
    }

    #[test]
    fn fast_dwt_5_3_and_9_7_match_reference_across_geometries_and_parity() {
        let dims = [
            (1, 1),
            (1, 7),
            (7, 1),
            (2, 3),
            (5, 4),
            (13, 17),
            (15, 16),
            (16, 15),
            (17, 17),
            (31, 33),
            (32, 32),
            (129, 131),
        ];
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
    fn fast_dwt_zero_detail_and_partial_zero_high_paths_match_reference() {
        for &(w, h) in &[(4, 4), (5, 7), (15, 17), (16, 16), (33, 31), (64, 65)] {
            // 5/3 zero-detail fast path
            verify_level_bit_exact(w, h, w + 7, true, true, true, true, false, false, false, 9);
            // Partial zero-high combinations exercising horizontal & vertical zero-high skip
            for &(ll_nz, hl_nz, lh_nz, hh_nz) in &[
                (true, false, false, false),
                (true, true, false, false),
                (true, false, true, false),
                (true, false, true, true),
                (true, true, true, false),
                (false, true, false, false),
                (false, false, true, false),
            ] {
                for &(lpx, lpy) in &[(true, true), (false, false)] {
                    verify_level_bit_exact(
                        w,
                        h,
                        w + 5,
                        lpx,
                        lpy,
                        true,
                        ll_nz,
                        hl_nz,
                        lh_nz,
                        hh_nz,
                        13,
                    );
                    verify_level_bit_exact(
                        w,
                        h,
                        w + 5,
                        lpx,
                        lpy,
                        false,
                        ll_nz,
                        hl_nz,
                        lh_nz,
                        hh_nz,
                        65_536,
                    );
                }
            }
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
        for &bad_5_3 in &[
            MAX_5_3_1D_INPUT + 1,
            -MAX_5_3_1D_INPUT - 1,
            i32::MIN,
            i32::MAX,
        ] {
            let mut plane = vec![bad_5_3; 16];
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
            let mut plane_full = vec![bad_5_3; 16 * 4];
            assert!(!inverse_level_in_place_i32(
                &mut plane_full,
                16,
                8,
                2,
                16,
                4,
                true,
                true,
                true,
                true,
                true,
                true,
                true,
                1_000_000,
                &mut scratch,
            ));
        }
        for &bad_9_7 in &[
            MAX_9_7_1D_INPUT + 1,
            -MAX_9_7_1D_INPUT - 1,
            i32::MIN,
            i32::MAX,
        ] {
            let mut plane97 = vec![bad_9_7; 16 * 4];
            assert!(!inverse_level_in_place_i32(
                &mut plane97,
                16,
                8,
                2,
                16,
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

    #[test]
    fn fast_dwt_scratch_inline_zero_heap_and_heap_fallback_bit_exact() {
        assert!(std::mem::size_of::<FastDwtScratch>() <= 20_480);

        // 1. All <= 256x256 levels (including exact 255/256 inline boundary, both 5/3 and 9/7,
        // both low-pass parities) perform zero heap allocations across all four scratch Vecs.
        let mut inline_scratch = FastDwtScratch::new();
        for &(w, h) in &[(64, 64), (128, 256), (255, 255), (256, 256)] {
            for &(lpx, lpy) in &[(true, true), (false, false)] {
                verify_level_bit_exact_with_scratch(
                    w,
                    h,
                    w + 3,
                    lpx,
                    lpy,
                    true,
                    true,
                    true,
                    true,
                    true,
                    17,
                    &mut inline_scratch,
                );
                verify_level_bit_exact_with_scratch(
                    w,
                    h,
                    w + 5,
                    lpx,
                    lpy,
                    false,
                    true,
                    true,
                    true,
                    true,
                    65_536,
                    &mut inline_scratch,
                );
            }
            assert_eq!(
                inline_scratch.l_buf.capacity(),
                0,
                "unexpected l_buf heap alloc for {w}x{h}"
            );
            assert_eq!(
                inline_scratch.h_buf.capacity(),
                0,
                "unexpected h_buf heap alloc for {w}x{h}"
            );
            assert_eq!(
                inline_scratch.strip_l.capacity(),
                0,
                "unexpected strip_l heap alloc for {w}x{h}"
            );
            assert_eq!(
                inline_scratch.strip_h.capacity(),
                0,
                "unexpected strip_h heap alloc for {w}x{h}"
            );
        }

        // 2. Width > 256 (lw = 129 > 128) with height <= 256 allocates only horizontal Vecs.
        let mut h_fallback = FastDwtScratch::new();
        verify_level_bit_exact_with_scratch(
            257,
            256,
            260,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            13,
            &mut h_fallback,
        );
        verify_level_bit_exact_with_scratch(
            257,
            256,
            260,
            false,
            false,
            false,
            true,
            true,
            true,
            true,
            65_536,
            &mut h_fallback,
        );
        assert!(h_fallback.l_buf.capacity() >= 129);
        assert!(h_fallback.h_buf.capacity() >= 129);
        assert_eq!(h_fallback.strip_l.capacity(), 0);
        assert_eq!(h_fallback.strip_h.capacity(), 0);

        // 3. Height > 256 (lh = 129 > 128) with width <= 256 allocates only vertical strip Vecs.
        let mut v_fallback = FastDwtScratch::new();
        verify_level_bit_exact_with_scratch(
            256,
            257,
            260,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            13,
            &mut v_fallback,
        );
        verify_level_bit_exact_with_scratch(
            256,
            257,
            260,
            false,
            false,
            false,
            true,
            true,
            true,
            true,
            65_536,
            &mut v_fallback,
        );
        assert_eq!(v_fallback.l_buf.capacity(), 0);
        assert_eq!(v_fallback.h_buf.capacity(), 0);
        assert!(v_fallback.strip_l.capacity() >= 129);
        assert!(v_fallback.strip_h.capacity() >= 129);

        // 4. Both > 256 allocates both pairs, and reusing the same scratch back on <= 256 stays bit-exact.
        let mut full_fallback = FastDwtScratch::new();
        for &(w, h) in &[(257, 257), (300, 280)] {
            verify_level_bit_exact_with_scratch(
                w,
                h,
                w + 4,
                true,
                false,
                true,
                true,
                true,
                true,
                true,
                19,
                &mut full_fallback,
            );
            verify_level_bit_exact_with_scratch(
                w,
                h,
                w + 4,
                false,
                true,
                false,
                true,
                true,
                true,
                true,
                65_536,
                &mut full_fallback,
            );
        }
        assert!(full_fallback.l_buf.capacity() >= 150);
        assert!(full_fallback.h_buf.capacity() >= 150);
        assert!(full_fallback.strip_l.capacity() >= 140);
        assert!(full_fallback.strip_h.capacity() >= 140);
        verify_level_bit_exact_with_scratch(
            256,
            256,
            260,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            11,
            &mut full_fallback,
        );
    }
}
