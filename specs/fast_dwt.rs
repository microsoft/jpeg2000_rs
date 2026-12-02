//! Verified equivalence lemmas for the single-buffer i32 Mallat pyramid and
//! deinterleaved 5/3 and exact-Q16 9/7 inverse DWT.
use super::*;

verus! {

pub(crate) open spec fn fast_dwt_region(
    plane: Seq<i32>,
    stride: nat,
    x0: nat,
    y0: nat,
    w: nat,
    h: nat,
) -> Seq<i64> {
    Seq::new(w * h, |idx: int| {
        let r = idx / (w as int);
        let c = idx % (w as int);
        plane[(y0 as int + r) * (stride as int) + (x0 as int + c)] as i64
    })
}

pub(crate) open spec fn fast_dwt_region_zero(
    plane: Seq<i32>,
    stride: nat,
    x0: nat,
    y0: nat,
    w: nat,
    h: nat,
) -> bool {
    forall|r: int, c: int|
        0 <= r < h && 0 <= c < w ==>
            #[trigger] plane[(y0 as int + r) * (stride as int) + (x0 as int + c)] == 0i32
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_region_frame_outside(
    before: Seq<i32>,
    after: Seq<i32>,
    stride: nat,
    mod_w: nat,
    mod_h: nat,
    x0: nat,
    y0: nat,
    w: nat,
    h: nat,
)
    requires
        before.len() == after.len(),
        x0 + w <= stride,
        (y0 + h) * stride <= before.len(),
        x0 >= mod_w || y0 >= mod_h,
        forall|r: int, c: int|
            0 <= r && 0 <= c < stride && (r * (stride as int) + c) < before.len()
                && (r >= mod_h || c >= mod_w) ==>
                #[trigger] after[r * (stride as int) + c] == before[r * (stride as int) + c],
    ensures
        fast_dwt_region(after, stride, x0, y0, w, h) == fast_dwt_region(before, stride, x0, y0, w, h),
        fast_dwt_region_zero(before, stride, x0, y0, w, h) ==> fast_dwt_region_zero(after, stride, x0, y0, w, h),
{
    assert(fast_dwt_region(after, stride, x0, y0, w, h) =~= fast_dwt_region(before, stride, x0, y0, w, h)) by {
        assert forall|idx: int| 0 <= idx < (w * h) as int implies
            fast_dwt_region(after, stride, x0, y0, w, h)[idx]
                == fast_dwt_region(before, stride, x0, y0, w, h)[idx] by {
            assert(w > 0) by(nonlinear_arith) requires idx < (w * h) as int, idx >= 0;
            rowwise_coordinates(idx, w as int, h as int);
            let r = idx / (w as int);
            let c = idx % (w as int);
            let pr = y0 as int + r;
            let pc = x0 as int + c;
            assert(pr * (stride as int) + pc < ((y0 + h) * stride) as int) by(nonlinear_arith)
                requires 0 <= pr < (y0 + h) as int, 0 <= pc < stride as int;
        }
    }
    if fast_dwt_region_zero(before, stride, x0, y0, w, h) {
        assert forall|r: int, c: int| 0 <= r < h && 0 <= c < w implies
            #[trigger] after[(y0 as int + r) * (stride as int) + (x0 as int + c)] == 0i32 by {
            let pr = y0 as int + r;
            let pc = x0 as int + c;
            assert(pr * (stride as int) + pc < ((y0 + h) * stride) as int) by(nonlinear_arith)
                requires 0 <= pr < (y0 + h) as int, 0 <= pc < stride as int;
            assert(before[pr * (stride as int) + pc] == 0i32);
        }
    }
}

pub(crate) open spec fn fast_dwt_oob_code(v: i32, bound: i32) -> u32 {
    vstd::wrapping::i32_specs::wrapping_add(v, bound) as u32
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_oob_or_monotone(uk: u32, oob: u32, u: u32)
    ensures
        (uk | oob) == oob ==> (uk | (oob | u)) == (oob | u),
        (u | (oob | u)) == (oob | u),
{
    assert((uk | oob) == oob ==> (uk | (oob | u)) == (oob | u)) by(bit_vector);
    assert((u | (oob | u)) == (oob | u)) by(bit_vector);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_oob_or_trans(uk: u32, mid: u32, hi: u32)
    requires
        (uk | mid) == mid,
        (mid | hi) == hi,
    ensures
        (uk | hi) == hi,
{
    assert((uk | hi) == hi) by(bit_vector)
        requires (uk | mid) == mid, (mid | hi) == hi;
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_oob_check_implies_range(v: i32, oob: u32, bound: i32, limit: u32)
    requires
        (bound == 67_108_864i32 && limit == 134_217_728u32)
            || (bound == 134_217_728i32 && limit == 268_435_456u32),
        oob < limit,
        (fast_dwt_oob_code(v, bound) | oob) == oob,
    ensures
        -bound <= v && v <= bound,
{
    let w = vstd::wrapping::i32_specs::wrapping_add(v, bound);
    let s64: i64 = ((v as i64) + (bound as i64)) as i64;
    let w64: i64 = if s64 > 2_147_483_647i64 { (s64 - 4_294_967_296i64) as i64 } else { s64 };
    assert(w == w64 as i32);
    let u = w as u32;
    let u64 = s64 as u32;
    assert(u == u64) by(bit_vector)
        requires
            (bound == 67_108_864i32 || bound == 134_217_728i32),
            s64 == add(v as i64, bound as i64),
            w64 == if s64 > 2_147_483_647i64 { sub(s64, 4_294_967_296i64) } else { s64 },
            w == w64 as i32,
            u == w as u32,
            u64 == s64 as u32;
    assert(u64 < limit) by(bit_vector)
        requires
            (limit == 134_217_728u32 || limit == 268_435_456u32),
            oob < limit,
            (u64 | oob) == oob;
    assert(-bound <= v && v <= bound) by(bit_vector)
        requires
            (bound == 67_108_864i32 && limit == 134_217_728u32)
                || (bound == 134_217_728i32 && limit == 268_435_456u32),
            u64 == ((v as i64) + (bound as i64)) as u32,
            u64 < limit;
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_q16_mul_zero(factor: i32)
    ensures
        (((0i64 * (factor as i64) + 32768i64) as i64) >> 16i64) == 0i64,
{
    assert((((0i64 * (factor as i64) + 32768i64) as i64) >> 16i64) == 0i64) by(bit_vector);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_q16_mul_bound(value: i64, factor: i64, in_bound: i64, out_bound: i64)
    requires
        0 <= in_bound <= 600_000_000i64,
        -in_bound <= value <= in_bound,
        -110_000i64 <= factor <= 110_000i64,
        0 <= out_bound <= 1_000_000_000i64,
        (in_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
            <= (out_bound as int) * 65536 + 65535,
    ensures
        part1_fixed_product(value, factor).is_ok(),
        ({
            let p = part1_fixed_product(value, factor).get_Ok_0();
            -out_bound <= p && p <= out_bound
                && p == (((value * factor + 32768i64) as i64) >> 16i64)
        }),
{
    let prod = (value as int) * (factor as int);
    let abs_f = if factor >= 0 { factor as int } else { -(factor as int) };
    assert(-(in_bound as int) * abs_f <= prod && prod <= (in_bound as int) * abs_f) by(nonlinear_arith)
        requires prod == (value as int) * (factor as int), -in_bound <= value <= in_bound,
            abs_f == if factor >= 0 { factor as int } else { -(factor as int) };
    assert(i64::MIN <= prod && prod <= i64::MAX
        && i64::MIN <= prod + 32768 && prod + 32768 <= i64::MAX) by(nonlinear_arith)
        requires 0 <= in_bound <= 600_000_000i64, 0 <= abs_f <= 110_000,
            -(in_bound as int) * abs_f <= prod <= (in_bound as int) * abs_f;
    let adj = (prod + 32768) as i64;
    let lo = (-(out_bound as int) * 65536) as i64;
    let hi = ((out_bound as int) * 65536 + 65535) as i64;
    assert(lo as int == -(out_bound as int) * 65536
        && hi as int == (out_bound as int) * 65536 + 65535
        && adj as int == prod + 32768
        && lo <= adj && adj <= hi) by(nonlinear_arith)
        requires 0 <= out_bound <= 1_000_000_000i64,
            0 <= in_bound <= 600_000_000i64,
            0 <= abs_f <= 110_000,
            -(in_bound as int) * abs_f <= prod <= (in_bound as int) * abs_f,
            (in_bound as int) * abs_f + 32768 <= (out_bound as int) * 65536 + 65535,
            adj == (prod + 32768) as i64,
            lo == (-(out_bound as int) * 65536) as i64,
            hi == ((out_bound as int) * 65536 + 65535) as i64;
    assert((lo >> 16i64) <= (adj >> 16i64) && (adj >> 16i64) <= (hi >> 16i64)) by(bit_vector)
        requires lo <= adj <= hi;
    assert((lo >> 16i64) == -out_bound && (hi >> 16i64) == out_bound) by(bit_vector)
        requires 0 <= out_bound <= 1_000_000_000i64,
            lo == (-(out_bound as int) * 65536) as i64,
            hi == ((out_bound as int) * 65536 + 65535) as i64;
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_5_3_update_bound(a: i32, b: i32)
    requires
        -134_217_728i32 <= a <= 134_217_728i32,
        -134_217_728i32 <= b <= 134_217_728i32,
    ensures
        i32::MIN <= (a as int) + (b as int) <= i32::MAX,
        i32::MIN <= (a as int) + (b as int) + 2 <= i32::MAX,
        -75_000_000i32 <= ((((a as int) + (b as int) + 2) as i32) >> 2i32) <= 75_000_000i32,
{
    let sum = ((a as int) + (b as int) + 2) as i32;
    assert(-75_000_000i32 <= (sum >> 2i32) <= 75_000_000i32) by(bit_vector)
        requires -268_435_456i32 <= sum <= 268_435_458i32;
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_5_3_predict_bound(a: i32, b: i32)
    requires
        -210_000_000i32 <= a <= 210_000_000i32,
        -210_000_000i32 <= b <= 210_000_000i32,
    ensures
        i32::MIN <= (a as int) + (b as int) <= i32::MAX,
        -210_000_000i32 <= ((((a as int) + (b as int)) as i32) >> 1i32) <= 210_000_000i32,
{
    let sum = ((a as int) + (b as int)) as i32;
    assert(-210_000_000i32 <= (sum >> 1i32) <= 210_000_000i32) by(bit_vector)
        requires -420_000_000i32 <= sum <= 420_000_000i32;
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_lifting_prefix_spec(
    samples: Seq<i64>,
    expected: Seq<i64>,
    target_even: bool,
    kind: u8,
    factor: i64,
    count: nat,
)
    requires
        expected.len() == samples.len(),
        count <= samples.len(),
        forall|k: int| 0 <= k < count ==>
            part1_lifting_sample(samples, k as nat, target_even, kind, factor) == Ok::<i64, crate::DecodeError>(expected[k]),
    ensures
        part1_lifting_prefix(samples, target_even, kind, factor, count)
            == (Ok::<(), crate::DecodeError>(()), Seq::new(samples.len(), |i: int| if i < count { expected[i] } else { samples[i] })),
    decreases count,
{
    if count == 0 {
        assert(samples =~= Seq::new(samples.len(), |i: int| if i < 0 { expected[i] } else { samples[i] }));
    } else {
        fast_dwt_lifting_prefix_spec(samples, expected, target_even, kind, factor, (count - 1) as nat);
        let prev = Seq::new(samples.len(), |i: int| if i < count - 1 { expected[i] } else { samples[i] });
        assert(prev.update((count - 1) as int, expected[(count - 1) as int])
            =~= Seq::new(samples.len(), |i: int| if i < count { expected[i] } else { samples[i] }));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_scaling_prefix_spec(
    samples: Seq<i64>,
    expected: Seq<i64>,
    target_even: bool,
    factor: i64,
    count: nat,
)
    requires
        expected.len() == samples.len(),
        count <= samples.len(),
        forall|k: int| 0 <= k < count ==> if (k % 2 == 0) == target_even {
            part1_fixed_product(samples[k], factor) == Ok::<i64, crate::DecodeError>(expected[k])
        } else {
            expected[k] == samples[k]
        },
    ensures
        part1_scaling_prefix(samples, target_even, factor, count)
            == (Ok::<(), crate::DecodeError>(()), Seq::new(samples.len(), |i: int| if i < count { expected[i] } else { samples[i] })),
    decreases count,
{
    if count == 0 {
        assert(samples =~= Seq::new(samples.len(), |i: int| if i < 0 { expected[i] } else { samples[i] }));
    } else {
        fast_dwt_scaling_prefix_spec(samples, expected, target_even, factor, (count - 1) as nat);
        let prev = Seq::new(samples.len(), |i: int| if i < count - 1 { expected[i] } else { samples[i] });
        let idx = (count - 1) as int;
        if (idx % 2 == 0) == target_even {
            assert(prev.update(idx, expected[idx])
                =~= Seq::new(samples.len(), |i: int| if i < count { expected[i] } else { samples[i] }));
        } else {
            assert(prev =~= Seq::new(samples.len(), |i: int| if i < count { expected[i] } else { samples[i] }));
        }
    }
}

pub(crate) open spec fn fast_dwt_interleave_i32(low: Seq<i32>, high: Seq<i32>, low_first: bool) -> Seq<i64> {
    Seq::new(low.len() + high.len(), |k: int|
        if (k % 2 == 0) == low_first { low[k / 2] as i64 } else { high[k / 2] as i64 })
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_interleave_matches(low: Seq<i32>, high: Seq<i32>, low_first: bool)
    requires
        low.len() + high.len() <= usize::MAX,
        low.len() == if low_first { (low.len() + high.len()) / 2 + (low.len() + high.len()) % 2 } else { (low.len() + high.len()) / 2 },
    ensures
        part1_interleaved(
            low.map_values(|v: i32| v as i64),
            high.map_values(|v: i32| v as i64),
            low_first,
        ) == Ok::<Seq<i64>, crate::DecodeError>(fast_dwt_interleave_i32(low, high, low_first)),
{
    let l64 = low.map_values(|v: i32| v as i64);
    let h64 = high.map_values(|v: i32| v as i64);
    let res = part1_interleaved(l64, h64, low_first);
    assert(res.is_ok());
    assert(res.get_Ok_0() =~= fast_dwt_interleave_i32(low, high, low_first));
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_5_3_update_step(
    l0: Seq<i32>,
    h0: Seq<i32>,
    l1: Seq<i32>,
    low_first: bool,
)
    requires
        l0.len() + h0.len() >= 2,
        l0.len() + h0.len() <= usize::MAX,
        l0.len() == if low_first { (l0.len() + h0.len()) / 2 + (l0.len() + h0.len()) % 2 } else { (l0.len() + h0.len()) / 2 },
        l1.len() == l0.len(),
        forall|i: int| 0 <= i < l0.len() ==> -134_217_728i32 <= #[trigger] l0[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < h0.len() ==> -134_217_728i32 <= #[trigger] h0[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < l0.len() ==> {
            let left = if low_first {
                if i == 0 { h0[0] } else { h0[i - 1] }
            } else {
                h0[i]
            };
            let right = if low_first {
                if i < h0.len() { h0[i] } else { h0[h0.len() - 1] }
            } else {
                if i + 1 < h0.len() { h0[i + 1] } else { h0[h0.len() - 1] }
            };
            #[trigger] l1[i] == (l0[i] as int - ((((left as int) + (right as int) + 2) as i32) >> 2i32) as int) as i32
        },
    ensures
        part1_lifting_prefix(
            fast_dwt_interleave_i32(l0, h0, low_first),
            low_first,
            0,
            0,
            l0.len() + h0.len(),
        ) == (Ok::<(), crate::DecodeError>(()), fast_dwt_interleave_i32(l1, h0, low_first)),
{
    let n = l0.len() + h0.len();
    let s0 = fast_dwt_interleave_i32(l0, h0, low_first);
    let s1 = fast_dwt_interleave_i32(l1, h0, low_first);
    assert forall|k: int| 0 <= k < n implies
        part1_lifting_sample(s0, k as nat, low_first, 0, 0) == Ok::<i64, crate::DecodeError>(s1[k]) by {
        if (k % 2 == 0) == low_first {
            let i = k / 2;
            let li = if k == 0 { 1int } else { k - 1 };
            let ri = if k + 1 < n { k + 1 } else { k - 1 };
            assert(0 <= i < l0.len() && 0 <= li / 2 < h0.len() && 0 <= ri / 2 < h0.len());
            assert(s0[k] == l0[i] as i64 && s0[li] == h0[li / 2] as i64 && s0[ri] == h0[ri / 2] as i64);
            let left = s0[li];
            let right = s0[ri];
            let sum32 = ((left as int) + (right as int) + 2) as i32;
            let sum64 = ((left as int) + (right as int) + 2) as i64;
            assert(((sum32 >> 2i32) as i64) == (sum64 >> 2i64)) by(bit_vector)
                requires -300_000_000i64 <= sum64 <= 300_000_000i64, sum32 == sum64 as i32;
            assert(-75_000_000i64 <= (sum64 >> 2i64) <= 75_000_000i64) by(bit_vector)
                requires -300_000_000i64 <= sum64 <= 300_000_000i64;
            assert(s1[k] == l1[i] as i64);
        }
    }
    fast_dwt_lifting_prefix_spec(s0, s1, low_first, 0, 0, n);
    assert(Seq::new(n, |i: int| if i < n { s1[i] } else { s0[i] }) =~= s1);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_5_3_predict_step(
    l1: Seq<i32>,
    h0: Seq<i32>,
    h1: Seq<i32>,
    low_first: bool,
)
    requires
        l1.len() + h0.len() >= 2,
        l1.len() + h0.len() <= usize::MAX,
        l1.len() == if low_first { (l1.len() + h0.len()) / 2 + (l1.len() + h0.len()) % 2 } else { (l1.len() + h0.len()) / 2 },
        h1.len() == h0.len(),
        forall|i: int| 0 <= i < l1.len() ==> -210_000_000i32 <= #[trigger] l1[i] <= 210_000_000i32,
        forall|i: int| 0 <= i < h0.len() ==> -134_217_728i32 <= #[trigger] h0[i] <= 134_217_728i32,
        forall|i: int| 0 <= i < h0.len() ==> {
            let left = if low_first {
                l1[i]
            } else {
                if i == 0 { l1[0] } else { l1[i - 1] }
            };
            let right = if low_first {
                if i + 1 < l1.len() { l1[i + 1] } else { l1[l1.len() - 1] }
            } else {
                if i < l1.len() { l1[i] } else { l1[l1.len() - 1] }
            };
            #[trigger] h1[i] == (h0[i] as int + ((((left as int) + (right as int)) as i32) >> 1i32) as int) as i32
        },
    ensures
        part1_lifting_prefix(
            fast_dwt_interleave_i32(l1, h0, low_first),
            !low_first,
            1,
            0,
            l1.len() + h0.len(),
        ) == (Ok::<(), crate::DecodeError>(()), fast_dwt_interleave_i32(l1, h1, low_first)),
{
    let n = l1.len() + h0.len();
    let s1 = fast_dwt_interleave_i32(l1, h0, low_first);
    let s2 = fast_dwt_interleave_i32(l1, h1, low_first);
    assert forall|k: int| 0 <= k < n implies
        part1_lifting_sample(s1, k as nat, !low_first, 1, 0) == Ok::<i64, crate::DecodeError>(s2[k]) by {
        if (k % 2 == 0) == !low_first {
            let i = k / 2;
            let li = if k == 0 { 1int } else { k - 1 };
            let ri = if k + 1 < n { k + 1 } else { k - 1 };
            assert(0 <= i < h0.len() && 0 <= li / 2 < l1.len() && 0 <= ri / 2 < l1.len());
            assert(s1[k] == h0[i] as i64 && s1[li] == l1[li / 2] as i64 && s1[ri] == l1[ri / 2] as i64);
            let left = s1[li];
            let right = s1[ri];
            let sum32 = ((left as int) + (right as int)) as i32;
            let sum64 = ((left as int) + (right as int)) as i64;
            assert(((sum32 >> 1i32) as i64) == (sum64 >> 1i64)) by(bit_vector)
                requires -420_000_000i64 <= sum64 <= 420_000_000i64, sum32 == sum64 as i32;
            assert(-210_000_000i64 <= (sum64 >> 1i64) <= 210_000_000i64) by(bit_vector)
                requires -420_000_000i64 <= sum64 <= 420_000_000i64;
            assert(s2[k] == h1[i] as i64);
        }
    }
    fast_dwt_lifting_prefix_spec(s1, s2, !low_first, 1, 0, n);
    assert(Seq::new(n, |i: int| if i < n { s2[i] } else { s1[i] }) =~= s2);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_9_7_scale_steps(
    l_in: Seq<i32>,
    h_in: Seq<i32>,
    l_sc: Seq<i32>,
    h_sc: Seq<i32>,
    low_first: bool,
)
    requires
        l_in.len() + h_in.len() >= 2,
        l_in.len() + h_in.len() <= usize::MAX,
        l_in.len() == if low_first { (l_in.len() + h_in.len()) / 2 + (l_in.len() + h_in.len()) % 2 } else { (l_in.len() + h_in.len()) / 2 },
        l_sc.len() == l_in.len(),
        h_sc.len() == h_in.len(),
        forall|i: int| 0 <= i < l_in.len() ==>
            -67_108_864i32 <= #[trigger] l_in[i] <= 67_108_864i32
                && l_sc[i] == (((((l_in[i] as i64) * 80621i64 + 32768i64) as i64) >> 16i64) as i32),
        forall|i: int| 0 <= i < h_in.len() ==>
            -67_108_864i32 <= #[trigger] h_in[i] <= 67_108_864i32
                && h_sc[i] == (((((h_in[i] as i64) * 53274i64 + 32768i64) as i64) >> 16i64) as i32),
    ensures
        part1_scaling_prefix(
            fast_dwt_interleave_i32(l_in, h_in, low_first),
            low_first,
            part1_nine_seven_scale(true),
            l_in.len() + h_in.len(),
        ) == (Ok::<(), crate::DecodeError>(()), fast_dwt_interleave_i32(l_sc, h_in, low_first)),
        part1_scaling_prefix(
            fast_dwt_interleave_i32(l_sc, h_in, low_first),
            !low_first,
            part1_nine_seven_scale(false),
            l_in.len() + h_in.len(),
        ) == (Ok::<(), crate::DecodeError>(()), fast_dwt_interleave_i32(l_sc, h_sc, low_first)),
        forall|i: int| 0 <= i < l_sc.len() ==> -83_000_000i32 <= #[trigger] l_sc[i] <= 83_000_000i32,
        forall|i: int| 0 <= i < h_sc.len() ==> -55_000_000i32 <= #[trigger] h_sc[i] <= 55_000_000i32,
{
    let n = l_in.len() + h_in.len();
    let s0 = fast_dwt_interleave_i32(l_in, h_in, low_first);
    let s1 = fast_dwt_interleave_i32(l_sc, h_in, low_first);
    let s2 = fast_dwt_interleave_i32(l_sc, h_sc, low_first);
    assert forall|i: int| 0 <= i < l_sc.len() implies -83_000_000i32 <= #[trigger] l_sc[i] <= 83_000_000i32 by {
        fast_dwt_q16_mul_bound(l_in[i] as i64, 80621i64, 67_108_864i64, 83_000_000i64);
    }
    assert forall|i: int| 0 <= i < h_sc.len() implies -55_000_000i32 <= #[trigger] h_sc[i] <= 55_000_000i32 by {
        fast_dwt_q16_mul_bound(h_in[i] as i64, 53274i64, 67_108_864i64, 55_000_000i64);
    }
    assert forall|k: int| 0 <= k < n implies if (k % 2 == 0) == low_first {
        part1_fixed_product(s0[k], part1_nine_seven_scale(true)) == Ok::<i64, crate::DecodeError>(s1[k])
    } else {
        s1[k] == s0[k]
    } by {
        if (k % 2 == 0) == low_first {
            assert(0 <= k / 2 < l_in.len());
            assert(s0[k] == l_in[k / 2] as i64 && s1[k] == l_sc[k / 2] as i64);
            fast_dwt_q16_mul_bound(l_in[k / 2] as i64, 80621i64, 67_108_864i64, 83_000_000i64);
        }
    }
    fast_dwt_scaling_prefix_spec(s0, s1, low_first, part1_nine_seven_scale(true), n);
    assert(Seq::new(n, |i: int| if i < n { s1[i] } else { s0[i] }) =~= s1);
    assert forall|k: int| 0 <= k < n implies if (k % 2 == 0) == !low_first {
        part1_fixed_product(s1[k], part1_nine_seven_scale(false)) == Ok::<i64, crate::DecodeError>(s2[k])
    } else {
        s2[k] == s1[k]
    } by {
        if (k % 2 == 0) == !low_first {
            assert(0 <= k / 2 < h_in.len());
            assert(s1[k] == h_in[k / 2] as i64 && s2[k] == h_sc[k / 2] as i64);
            fast_dwt_q16_mul_bound(h_in[k / 2] as i64, 53274i64, 67_108_864i64, 55_000_000i64);
        }
    }
    fast_dwt_scaling_prefix_spec(s1, s2, !low_first, part1_nine_seven_scale(false), n);
    assert(Seq::new(n, |i: int| if i < n { s2[i] } else { s1[i] }) =~= s2);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) proof fn fast_dwt_9_7_lift_step(
    l_cur: Seq<i32>,
    h_cur: Seq<i32>,
    l_next: Seq<i32>,
    h_next: Seq<i32>,
    low_first: bool,
    update_low: bool,
    factor: i64,
    target_bound: i64,
    src_bound: i64,
    delta_bound: i64,
    out_bound: i64,
)
    requires
        l_cur.len() + h_cur.len() >= 2,
        l_cur.len() + h_cur.len() <= usize::MAX,
        l_cur.len() == if low_first { (l_cur.len() + h_cur.len()) / 2 + (l_cur.len() + h_cur.len()) % 2 } else { (l_cur.len() + h_cur.len()) / 2 },
        l_next.len() == l_cur.len(),
        h_next.len() == h_cur.len(),
        0 <= target_bound <= 300_000_000i64,
        0 <= src_bound <= 300_000_000i64,
        0 <= delta_bound <= 600_000_000i64,
        0 <= out_bound <= 1_000_000_000i64,
        target_bound + delta_bound <= out_bound,
        -110_000i64 <= factor <= 110_000i64,
        (2 * src_bound as int) * (if factor >= 0 { factor as int } else { -(factor as int) }) + 32768
            <= (delta_bound as int) * 65536 + 65535,
        update_low ==> (
            h_next == h_cur
                && (forall|i: int| 0 <= i < l_cur.len() ==> -target_bound <= #[trigger] l_cur[i] <= target_bound)
                && (forall|i: int| 0 <= i < h_cur.len() ==> -src_bound <= #[trigger] h_cur[i] <= src_bound)
                && (forall|i: int| 0 <= i < l_cur.len() ==> {
                    let left = if low_first {
                        if i == 0 { h_cur[0] } else { h_cur[i - 1] }
                    } else {
                        h_cur[i]
                    };
                    let right = if low_first {
                        if i < h_cur.len() { h_cur[i] } else { h_cur[h_cur.len() - 1] }
                    } else {
                        if i + 1 < h_cur.len() { h_cur[i + 1] } else { h_cur[h_cur.len() - 1] }
                    };
                    #[trigger] l_next[i] == (l_cur[i] as int
                        - (((((left as int + right as int) as i64 * factor + 32768i64) as i64) >> 16i64) as int)) as i32
                })
        ),
        !update_low ==> (
            l_next == l_cur
                && (forall|i: int| 0 <= i < h_cur.len() ==> -target_bound <= #[trigger] h_cur[i] <= target_bound)
                && (forall|i: int| 0 <= i < l_cur.len() ==> -src_bound <= #[trigger] l_cur[i] <= src_bound)
                && (forall|i: int| 0 <= i < h_cur.len() ==> {
                    let left = if low_first {
                        l_cur[i]
                    } else {
                        if i == 0 { l_cur[0] } else { l_cur[i - 1] }
                    };
                    let right = if low_first {
                        if i + 1 < l_cur.len() { l_cur[i + 1] } else { l_cur[l_cur.len() - 1] }
                    } else {
                        if i < l_cur.len() { l_cur[i] } else { l_cur[l_cur.len() - 1] }
                    };
                    #[trigger] h_next[i] == (h_cur[i] as int
                        - (((((left as int + right as int) as i64 * factor + 32768i64) as i64) >> 16i64) as int)) as i32
                })
        ),
    ensures
        part1_lifting_prefix(
            fast_dwt_interleave_i32(l_cur, h_cur, low_first),
            if update_low { low_first } else { !low_first },
            2,
            factor,
            l_cur.len() + h_cur.len(),
        ) == (Ok::<(), crate::DecodeError>(()), fast_dwt_interleave_i32(l_next, h_next, low_first)),
        update_low ==> (forall|i: int| 0 <= i < l_next.len() ==> -out_bound <= #[trigger] l_next[i] <= out_bound),
        !update_low ==> (forall|i: int| 0 <= i < h_next.len() ==> -out_bound <= #[trigger] h_next[i] <= out_bound),
{
    let n = l_cur.len() + h_cur.len();
    let target_even = if update_low { low_first } else { !low_first };
    let s0 = fast_dwt_interleave_i32(l_cur, h_cur, low_first);
    let s1 = fast_dwt_interleave_i32(l_next, h_next, low_first);
    if update_low {
        assert forall|i: int| 0 <= i < l_next.len() implies -out_bound <= #[trigger] l_next[i] <= out_bound by {
            let left = if low_first { if i == 0 { h_cur[0] } else { h_cur[i - 1] } } else { h_cur[i] };
            let right = if low_first { if i < h_cur.len() { h_cur[i] } else { h_cur[h_cur.len() - 1] } }
                else { if i + 1 < h_cur.len() { h_cur[i + 1] } else { h_cur[h_cur.len() - 1] } };
            fast_dwt_q16_mul_bound((left as int + right as int) as i64, factor, (2 * src_bound) as i64, delta_bound);
        }
    } else {
        assert forall|i: int| 0 <= i < h_next.len() implies -out_bound <= #[trigger] h_next[i] <= out_bound by {
            let left = if low_first { l_cur[i] } else { if i == 0 { l_cur[0] } else { l_cur[i - 1] } };
            let right = if low_first { if i + 1 < l_cur.len() { l_cur[i + 1] } else { l_cur[l_cur.len() - 1] } }
                else { if i < l_cur.len() { l_cur[i] } else { l_cur[l_cur.len() - 1] } };
            fast_dwt_q16_mul_bound((left as int + right as int) as i64, factor, (2 * src_bound) as i64, delta_bound);
        }
    }
    if update_low {
        assert forall|k: int| 0 <= k < n implies
            part1_lifting_sample(s0, k as nat, target_even, 2, factor) == Ok::<i64, crate::DecodeError>(s1[k]) by {
            if (k % 2 == 0) == target_even {
                let i = k / 2;
                let li = if k == 0 { 1int } else { k - 1 };
                let ri = if k + 1 < n { k + 1 } else { k - 1 };
                assert(0 <= i < l_cur.len() && 0 <= li / 2 < h_cur.len() && 0 <= ri / 2 < h_cur.len());
                assert(s0[k] == l_cur[i] as i64 && s0[li] == h_cur[li / 2] as i64 && s0[ri] == h_cur[ri / 2] as i64);
                assert(s1[k] == l_next[i] as i64);
                let sum = (s0[li] as int + s0[ri] as int) as i64;
                fast_dwt_q16_mul_bound(sum, factor, (2 * src_bound) as i64, delta_bound);
            }
        }
    } else {
        assert forall|k: int| 0 <= k < n implies
            part1_lifting_sample(s0, k as nat, target_even, 2, factor) == Ok::<i64, crate::DecodeError>(s1[k]) by {
            if (k % 2 == 0) == target_even {
                let i = k / 2;
                let li = if k == 0 { 1int } else { k - 1 };
                let ri = if k + 1 < n { k + 1 } else { k - 1 };
                assert(0 <= i < h_cur.len() && 0 <= li / 2 < l_cur.len() && 0 <= ri / 2 < l_cur.len());
                assert(s0[k] == h_cur[i] as i64 && s0[li] == l_cur[li / 2] as i64 && s0[ri] == l_cur[ri / 2] as i64);
                assert(s1[k] == h_next[i] as i64);
                let sum = (s0[li] as int + s0[ri] as int) as i64;
                fast_dwt_q16_mul_bound(sum, factor, (2 * src_bound) as i64, delta_bound);
            }
        }
    }
    fast_dwt_lifting_prefix_spec(s0, s1, target_even, 2, factor, n);
    assert(Seq::new(n, |i: int| if i < n { s1[i] } else { s0[i] }) =~= s1);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_horizontal_prefix_from_rows(
    low: Part1WaveletBand,
    high: Part1WaveletBand,
    low_first: bool,
    irreversible: bool,
    out: Seq<i64>,
    y: nat,
)
    requires
        y <= low.1,
        low.1 == high.1,
        low.1 <= usize::MAX,
        low.0 as nat + high.0 as nat <= usize::MAX,
        low.0 as nat == part1_low_count((low.0 as nat + high.0 as nat) as u32, low_first) as nat,
        low.2.len() == (low.0 as nat) * (low.1 as nat),
        high.2.len() == (high.0 as nat) * (high.1 as nat),
        (low.0 as nat + high.0 as nat) * (low.1 as nat) <= usize::MAX,
        out.len() == (low.0 as nat + high.0 as nat) * (low.1 as nat),
        forall|r: int| 0 <= r < y ==> {
            let lw = low.0 as int;
            let hw = high.0 as int;
            let lr = low.2.subrange(r * lw, (r + 1) * lw);
            let hr = high.2.subrange(r * hw, (r + 1) * hw);
            part1_inverse_sequence(lr, hr, low_first, irreversible)
                == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] out.subrange(r * (low.0 as int + high.0 as int), (r + 1) * (low.0 as int + high.0 as int)))
        },
    ensures
        part1_horizontal_prefix(low, high, low_first, irreversible, y)
            == Ok::<Seq<i64>, crate::DecodeError>(out.subrange(0, (y * (low.0 as nat + high.0 as nat)) as int)),
    decreases y,
{
    let w = low.0 as nat + high.0 as nat;
    if y == 0 {
        assert(out.subrange(0, 0) =~= Seq::<i64>::empty());
    } else {
        let prev = (y - 1) as nat;
        fast_dwt_horizontal_prefix_from_rows(low, high, low_first, irreversible, out, prev);
        let lw = low.0 as nat;
        let hw = high.0 as nat;
        assert(prev * lw + lw == y * lw && y * lw <= low.2.len() && low.2.len() <= out.len()
            && prev * hw + hw == y * hw && y * hw <= high.2.len() && high.2.len() <= out.len()
            && prev * w + w == y * w && y * w <= out.len()) by(nonlinear_arith)
            requires y == prev + 1, y <= low.1, w == lw + hw,
                low.2.len() == lw * (low.1 as nat), high.2.len() == hw * (low.1 as nat),
                out.len() == w * (low.1 as nat);
        assert((prev as u32) as int == prev as int && (prev as u32) < low.1 && (prev as u32) < high.1);
        let lr = low.2.subrange((prev * lw) as int, (y * lw) as int);
        let hr = high.2.subrange((prev * hw) as int, (y * hw) as int);
        assert(part1_band_row(low, prev as u32) == Ok::<Seq<i64>, crate::DecodeError>(lr));
        assert(part1_band_row(high, prev as u32) == Ok::<Seq<i64>, crate::DecodeError>(hr));
        assert(out.subrange((prev * w) as int, (y * w) as int) == out.subrange((prev as int) * (w as int), (prev as int + 1) * (w as int)));
        assert(out.subrange(0, (prev * w) as int) + out.subrange((prev * w) as int, (y * w) as int)
            =~= out.subrange(0, (y * w) as int));
    }
}

#[verifier::spinoff_prover]
proof fn fast_dwt_collect_column_eq(band: Part1WaveletBand, x: u32, y: nat)
    requires
        x < band.0,
        y <= band.1,
        (band.0 as nat) * (band.1 as nat) <= usize::MAX,
        band.2.len() == (band.0 as nat) * (band.1 as nat),
    ensures
        part1_column_prefix(band.2, band.0, x, y)
            == Ok::<Seq<i64>, crate::DecodeError>(Seq::new(y, |r: int| band.2[r * (band.0 as int) + (x as int)])),
    decreases y,
{
    if y == 0 {
        assert(Seq::<i64>::empty() =~= Seq::new(0nat, |r: int| band.2[r * (band.0 as int) + (x as int)]));
    } else {
        let prev = (y - 1) as nat;
        fast_dwt_collect_column_eq(band, x, prev);
        assert(prev * (band.0 as nat) + (x as nat) < band.2.len()) by(nonlinear_arith)
            requires prev < band.1, x < band.0, band.2.len() == (band.0 as nat) * (band.1 as nat);
        assert(Seq::new(prev, |r: int| band.2[r * (band.0 as int) + (x as int)]).push(band.2[(prev as int) * (band.0 as int) + (x as int)])
            =~= Seq::new(y, |r: int| band.2[r * (band.0 as int) + (x as int)]));
    }
}

#[verifier::spinoff_prover]
proof fn fast_dwt_store_column_eq(
    buf: Seq<i64>,
    width: u32,
    height: u32,
    x: u32,
    col: Seq<i64>,
    y: nat,
)
    requires
        x < width,
        y <= height,
        col.len() == height as nat,
        (width as nat) * (height as nat) <= usize::MAX,
        buf.len() == (width as nat) * (height as nat),
    ensures
        part1_store_column_prefix(buf, width, x, col, y)
            == (Ok::<(), crate::DecodeError>(()), Seq::new(buf.len(), |idx: int| {
                let r = idx / (width as int);
                let c = idx % (width as int);
                if c == x as int && r < y { col[r] } else { buf[idx] }
            })),
    decreases y,
{
    if y == 0 {
        assert(buf =~= Seq::new(buf.len(), |idx: int| {
            let r = idx / (width as int);
            let c = idx % (width as int);
            if c == x as int && r < 0 { col[r] } else { buf[idx] }
        }));
    } else {
        let prev = (y - 1) as nat;
        fast_dwt_store_column_eq(buf, width, height, x, col, prev);
        assert(prev * (width as nat) + (x as nat) < buf.len()) by(nonlinear_arith)
            requires prev < height, x < width, buf.len() == (width as nat) * (height as nat);
        let prev_seq = Seq::new(buf.len(), |idx: int| {
            let r = idx / (width as int);
            let c = idx % (width as int);
            if c == x as int && r < prev { col[r] } else { buf[idx] }
        });
        let target = Seq::new(buf.len(), |idx: int| {
            let r = idx / (width as int);
            let c = idx % (width as int);
            if c == x as int && r < y { col[r] } else { buf[idx] }
        });
        let upd = prev_seq.update((prev as int) * (width as int) + (x as int), col[prev as int]);
        assert(upd =~= target) by {
            assert forall|idx: int| 0 <= idx < buf.len() implies upd[idx] == target[idx] by {
                rowwise_coordinates(idx, width as int, height as int);
                rowwise_index(prev as int, x as int, width as int);
            }
        }
    }
}

pub open spec fn fast_dwt_col_seq(samples: Seq<i64>, stride: nat, height: nat, x: int) -> Seq<i64> {
    Seq::new(height, |r: int| samples[r * (stride as int) + x])
}

pub open spec fn fast_dwt_i32_col(plane: Seq<i32>, stride: nat, y0: nat, height: nat, x: int) -> Seq<i64> {
    Seq::new(height, |r: int| plane[(y0 as int + r) * (stride as int) + x] as i64)
}

pub open spec fn fast_dwt_i32_row(plane: Seq<i32>, stride: nat, x0: nat, len: nat, row: int) -> Seq<i64> {
    plane.subrange(row * (stride as int) + x0 as int, row * (stride as int) + x0 as int + len as int).map_values(|v: i32| v as i64)
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_vertical_prefix_from_columns(
    low: Part1WaveletBand,
    high: Part1WaveletBand,
    height: u32,
    low_first: bool,
    irreversible: bool,
    out: Seq<i64>,
    count: nat,
)
    requires
        count <= low.0,
        low.0 == high.0 && low.0 > 0,
        low.1 as nat + high.1 as nat == height as nat,
        low.1 == part1_low_count(height, low_first),
        (low.0 as nat) * (height as nat) <= usize::MAX,
        low.2.len() == (low.0 as nat) * (low.1 as nat),
        high.2.len() == (high.0 as nat) * (high.1 as nat),
        out.len() == (low.0 as nat) * (height as nat),
        forall|x: int| 0 <= x < count ==> {
            part1_inverse_sequence(
                fast_dwt_col_seq(low.2, low.0 as nat, low.1 as nat, x),
                fast_dwt_col_seq(high.2, high.0 as nat, high.1 as nat, x),
                low_first,
                irreversible,
            ) == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] fast_dwt_col_seq(out, low.0 as nat, height as nat, x))
        },
    ensures
        part1_vertical_prefix(low, high, height, low_first, irreversible, out.len() as usize, count)
            == Ok::<Seq<i64>, crate::DecodeError>(Seq::new(out.len(), |idx: int| {
                let c = idx % (low.0 as int);
                if c < count { out[idx] } else { 0i64 }
            })),
    decreases count,
{
    let w = low.0 as int;
    if count == 0 {
        assert(Seq::new(out.len(), |_i: int| 0i64) =~= Seq::new(out.len(), |idx: int| {
            let c = idx % w;
            if c < 0 { out[idx] } else { 0i64 }
        }));
    } else {
        let prev = (count - 1) as nat;
        fast_dwt_vertical_prefix_from_columns(low, high, height, low_first, irreversible, out, prev);
        assert((low.0 as nat) * (low.1 as nat) <= (low.0 as nat) * (height as nat)
            && (high.0 as nat) * (high.1 as nat) <= (low.0 as nat) * (height as nat)) by(nonlinear_arith)
            requires low.0 == high.0, low.1 <= height, high.1 <= height;
        fast_dwt_collect_column_eq(low, prev as u32, low.1 as nat);
        fast_dwt_collect_column_eq(high, prev as u32, high.1 as nat);
        let lcol = fast_dwt_col_seq(low.2, low.0 as nat, low.1 as nat, prev as int);
        let hcol = fast_dwt_col_seq(high.2, high.0 as nat, high.1 as nat, prev as int);
        let ocol = fast_dwt_col_seq(out, low.0 as nat, height as nat, prev as int);
        assert(part1_inverse_sequence(lcol, hcol, low_first, irreversible) == Ok::<Seq<i64>, crate::DecodeError>(ocol));
        let prev_buf = Seq::new(out.len(), |idx: int| {
            let c = idx % w;
            if c < prev { out[idx] } else { 0i64 }
        });
        fast_dwt_store_column_eq(prev_buf, low.0, height, prev as u32, ocol, height as nat);
        let stored = Seq::new(out.len(), |idx: int| {
            let r = idx / w;
            let c = idx % w;
            if c == prev as int && r < height { ocol[r] } else { prev_buf[idx] }
        });
        let target = Seq::new(out.len(), |idx: int| {
            let c = idx % w;
            if c < count { out[idx] } else { 0i64 }
        });
        assert(stored =~= target) by {
            assert forall|idx: int| 0 <= idx < out.len() implies stored[idx] == target[idx] by {
                rowwise_coordinates(idx, w, height as int);
                let r = idx / w;
                let c = idx % w;
                if c == prev as int {
                    assert(r * w + c == idx);
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_5_3_zero_detail_1d(l: Seq<i32>, w: nat)
    requires
        w >= 4 && w <= usize::MAX,
        l.len() == w / 2 + w % 2,
        forall|i: int| 0 <= i < l.len() ==> -134_217_728i32 <= #[trigger] l[i] <= 134_217_728i32,
    ensures
        part1_inverse_five_three(
            l.map_values(|v: i32| v as i64),
            Seq::new((w - l.len()) as nat, |_i: int| 0i64),
            true,
        ) == Ok::<Seq<i64>, crate::DecodeError>(Seq::new(w, |c: int| {
            let i = c / 2;
            if c % 2 == 0 {
                l[i] as i64
            } else {
                let a = l[i];
                let b = if i + 1 < l.len() { l[i + 1] } else { a };
                ((((a as int) + (b as int)) as i32) >> 1i32) as i64
            }
        })),
{
    let hw = (w - l.len()) as nat;
    let h0 = Seq::new(hw, |_i: int| 0i32);
    let h1 = Seq::new(hw, |i: int| {
        let a = l[i];
        let b = if i + 1 < l.len() { l[i + 1] } else { a };
        (((a as int) + (b as int)) as i32) >> 1i32
    });
    assert((2i32 >> 2i32) == 0i32) by(bit_vector);
    fast_dwt_interleave_matches(l, h0, true);
    assert(h0.map_values(|v: i32| v as i64) =~= Seq::new(hw, |_i: int| 0i64));
    fast_dwt_5_3_update_step(l, h0, l, true);
    fast_dwt_5_3_predict_step(l, h0, h1, true);
    assert(fast_dwt_interleave_i32(l, h1, true) =~= Seq::new(w, |c: int| {
        let i = c / 2;
        if c % 2 == 0 {
            l[i] as i64
        } else {
            let a = l[i];
            let b = if i + 1 < l.len() { l[i + 1] } else { a };
            ((((a as int) + (b as int)) as i32) >> 1i32) as i64
        }
    }));
}

#[verifier::spinoff_prover]
proof fn fast_dwt_all_zero_horiz(
    low: Part1WaveletBand,
    high: Part1WaveletBand,
    w: nat,
    low_first: bool,
    irreversible: bool,
)
    requires
        low.1 == high.1,
        low.0 as nat + high.0 as nat == w,
        w <= u32::MAX && low.1 <= usize::MAX && w <= usize::MAX,
        low.0 as nat == part1_low_count(w as u32, low_first) as nat,
        low.2.len() == (low.0 as nat) * (low.1 as nat),
        high.2.len() == (high.0 as nat) * (high.1 as nat),
        w * (low.1 as nat) <= usize::MAX,
        forall|i: int| 0 <= i < low.2.len() ==> #[trigger] low.2[i] == 0i64,
        forall|i: int| 0 <= i < high.2.len() ==> #[trigger] high.2[i] == 0i64,
    ensures
        part1_horizontal_prefix(low, high, low_first, irreversible, low.1 as nat)
            == Ok::<Seq<i64>, crate::DecodeError>(Seq::new(w * (low.1 as nat), |_i: int| 0i64)),
{
    let h = low.1 as nat;
    let z = Seq::new(w * h, |_i: int| 0i64);
    assert forall|r: int| 0 <= r < h implies {
        let lr = low.2.subrange(r * (low.0 as int), (r + 1) * (low.0 as int));
        let hr = high.2.subrange(r * (high.0 as int), (r + 1) * (high.0 as int));
        part1_inverse_sequence(lr, hr, low_first, irreversible)
            == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] z.subrange(r * (w as int), (r + 1) * (w as int)))
    } by {
        let l32 = Seq::new(low.0 as nat, |_i: int| 0i32);
        let h32 = Seq::new(high.0 as nat, |_i: int| 0i32);
        let lr = low.2.subrange(r * (low.0 as int), (r + 1) * (low.0 as int));
        let hr = high.2.subrange(r * (high.0 as int), (r + 1) * (high.0 as int));
        assert(lr =~= l32.map_values(|v: i32| v as i64)) by {
            assert((r + 1) * (low.0 as int) == r * (low.0 as int) + low.0
                && (r + 1) * (low.0 as int) <= low.2.len()) by(nonlinear_arith)
                requires 0 <= r < h, low.2.len() == (low.0 as nat) * h;
            assert forall|c: int| 0 <= c < low.0 implies lr[c] == 0i64 by {
                assert(0 <= r * (low.0 as int) + c < low.2.len()) by(nonlinear_arith)
                    requires 0 <= r < h, 0 <= c < low.0, low.2.len() == (low.0 as nat) * h;
                assert(lr[c] == low.2[r * (low.0 as int) + c]);
            }
        }
        assert(hr =~= h32.map_values(|v: i32| v as i64)) by {
            assert((r + 1) * (high.0 as int) == r * (high.0 as int) + high.0
                && (r + 1) * (high.0 as int) <= high.2.len()) by(nonlinear_arith)
                requires 0 <= r < h, high.2.len() == (high.0 as nat) * h;
            assert forall|c: int| 0 <= c < high.0 implies hr[c] == 0i64 by {
                assert(0 <= r * (high.0 as int) + c < high.2.len()) by(nonlinear_arith)
                    requires 0 <= r < h, 0 <= c < high.0, high.2.len() == (high.0 as nat) * h;
                assert(hr[c] == high.2[r * (high.0 as int) + c]);
            }
        }
        fast_dwt_zero_1d(l32, h32, low_first, irreversible);
        assert((r + 1) * (w as int) == r * (w as int) + w
            && (r + 1) * (w as int) <= z.len()) by(nonlinear_arith)
            requires 0 <= r < h, z.len() == w * h;
        assert(z.subrange(r * (w as int), (r + 1) * (w as int)) =~= Seq::new(w, |_i: int| 0i64));
    }
    fast_dwt_horizontal_prefix_from_rows(low, high, low_first, irreversible, z, h);
    assert(h * w == w * h) by(nonlinear_arith);
    assert(z.subrange(0, (h * w) as int) =~= z);
}

#[verifier::spinoff_prover]
proof fn fast_dwt_all_zero_vert(
    w: u32,
    lh: u32,
    hh: u32,
    h: u32,
    out_len: usize,
    low_first: bool,
    irreversible: bool,
)
    requires
        w > 0,
        lh as nat + hh as nat == h as nat,
        lh == part1_low_count(h, low_first),
        (w as nat) * (h as nat) == out_len as nat,
    ensures
        part1_vertical_prefix(
            (w, lh, Seq::new((w as nat) * (lh as nat), |_i: int| 0i64)),
            (w, hh, Seq::new((w as nat) * (hh as nat), |_i: int| 0i64)),
            h,
            low_first,
            irreversible,
            out_len,
            w as nat,
        ) == Ok::<Seq<i64>, crate::DecodeError>(Seq::new(out_len as nat, |_i: int| 0i64)),
{
    let wn = w as nat;
    let lhn = lh as nat;
    let hhn = hh as nat;
    let hn = h as nat;
    let z_low = Seq::new(wn * lhn, |_i: int| 0i64);
    let z_high = Seq::new(wn * hhn, |_i: int| 0i64);
    let z_out = Seq::new(out_len as nat, |_i: int| 0i64);
    assert forall|x: int| 0 <= x < wn implies {
        part1_inverse_sequence(
            fast_dwt_col_seq(z_low, wn, lhn, x),
            fast_dwt_col_seq(z_high, wn, hhn, x),
            low_first,
            irreversible,
        ) == Ok::<Seq<i64>, crate::DecodeError>(#[trigger] fast_dwt_col_seq(z_out, wn, hn, x))
    } by {
        let l32 = Seq::new(lhn, |_i: int| 0i32);
        let h32 = Seq::new(hhn, |_i: int| 0i32);
        assert(fast_dwt_col_seq(z_low, wn, lhn, x) =~= l32.map_values(|v: i32| v as i64)) by {
            assert forall|r: int| 0 <= r < lhn implies fast_dwt_col_seq(z_low, wn, lhn, x)[r] == 0i64 by {
                assert(0 <= r * (wn as int) + x < (wn * lhn) as int) by(nonlinear_arith)
                    requires 0 <= r < lhn, 0 <= x < wn;
            }
        }
        assert(fast_dwt_col_seq(z_high, wn, hhn, x) =~= h32.map_values(|v: i32| v as i64)) by {
            assert forall|r: int| 0 <= r < hhn implies fast_dwt_col_seq(z_high, wn, hhn, x)[r] == 0i64 by {
                assert(0 <= r * (wn as int) + x < (wn * hhn) as int) by(nonlinear_arith)
                    requires 0 <= r < hhn, 0 <= x < wn;
            }
        }
        fast_dwt_zero_1d(l32, h32, low_first, irreversible);
        assert(fast_dwt_col_seq(z_out, wn, hn, x) =~= Seq::new(hn, |_i: int| 0i64)) by {
            assert forall|r: int| 0 <= r < hn implies fast_dwt_col_seq(z_out, wn, hn, x)[r] == 0i64 by {
                assert(0 <= r * (wn as int) + x < (wn * hn) as int) by(nonlinear_arith)
                    requires 0 <= r < hn, 0 <= x < wn;
            }
        }
    }
    fast_dwt_vertical_prefix_from_columns((w, lh, z_low), (w, hh, z_high), h, low_first, irreversible, z_out, wn);
    let res = part1_vertical_prefix((w, lh, z_low), (w, hh, z_high), h, low_first, irreversible, out_len, wn);
    assert(res.is_ok());
    assert(res.get_Ok_0() =~= z_out);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_all_zero_level(
    lv: Part1WaveletLevel,
    out_len: usize,
    irreversible: bool,
    maximum: u64,
)
    requires
        part1_validate_level(lv) == Ok(()),
        part1_transform_area(lv.4, lv.5) == Ok(out_len),
        part1_wavelet_sample_count(lv.4, lv.5, out_len),
        part1_quantization_budget(out_len as nat, maximum) == Ok(()),
        forall|i: int| 0 <= i < lv.0.2.len() ==> #[trigger] lv.0.2[i] == 0i64,
        forall|i: int| 0 <= i < lv.1.2.len() ==> #[trigger] lv.1.2[i] == 0i64,
        forall|i: int| 0 <= i < lv.2.2.len() ==> #[trigger] lv.2.2[i] == 0i64,
        forall|i: int| 0 <= i < lv.3.2.len() ==> #[trigger] lv.3.2[i] == 0i64,
    ensures
        part1_inverse_level(lv, irreversible, maximum)
            == Ok::<Part1ReconstructedPlane, crate::DecodeError>(
                (lv.4, lv.5, if irreversible { 16u8 } else { 0u8 }, Seq::new(out_len as nat, |_i: int| 0i64)),
            ),
{
    let w = lv.4 as nat;
    let h = lv.5 as nat;
    let lh = lv.0.1 as nat;
    let hh = lv.2.1 as nat;
    assert(lv.0.0 as nat + lv.1.0 as nat == w);
    assert(lv.2.0 as nat + lv.3.0 as nat == w);
    assert(lh + hh == h);
    assert(w * lh <= out_len && w * hh <= out_len) by(nonlinear_arith)
        requires lh <= h, hh <= h, w * h == out_len as nat;
    assert(part1_transform_area(lv.4, lv.0.1) == Ok((w * lh) as usize));
    assert(part1_transform_area(lv.4, lv.2.1) == Ok((w * hh) as usize));
    fast_dwt_all_zero_horiz(lv.0, lv.1, w, lv.6, irreversible);
    fast_dwt_all_zero_horiz(lv.2, lv.3, w, lv.6, irreversible);
    fast_dwt_all_zero_vert(lv.4, lv.0.1, lv.2.1, lv.5, out_len, lv.7, irreversible);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_zero_1d(l32: Seq<i32>, h32: Seq<i32>, low_first: bool, irreversible: bool)
    requires
        l32.len() + h32.len() <= usize::MAX,
        l32.len() == if low_first { (l32.len() + h32.len()) / 2 + (l32.len() + h32.len()) % 2 } else { (l32.len() + h32.len()) / 2 },
        forall|i: int| 0 <= i < l32.len() ==> #[trigger] l32[i] == 0i32,
        forall|i: int| 0 <= i < h32.len() ==> #[trigger] h32[i] == 0i32,
    ensures
        part1_inverse_sequence(
            l32.map_values(|v: i32| v as i64),
            h32.map_values(|v: i32| v as i64),
            low_first,
            irreversible,
        ) == Ok::<Seq<i64>, crate::DecodeError>(Seq::new(l32.len() + h32.len(), |_i: int| 0i64)),
{
    let n = l32.len() + h32.len();
    let zeros = Seq::new(n, |_i: int| 0i64);
    assert((0i32 >> 1i32) == 0i32 && (0i64 >> 1i64) == 0i64 && (2i32 >> 2i32) == 0i32
        && (32768i64 >> 16i64) == 0i64) by(bit_vector);
    fast_dwt_interleave_matches(l32, h32, low_first);
    assert(fast_dwt_interleave_i32(l32, h32, low_first) =~= zeros);
    if n == 0 {
    } else if n == 1 {
        if !low_first {
            assert(zeros.update(0, zeros[0] >> 1i64) =~= zeros);
        } else if !irreversible {
            reveal_with_fuel(part1_lifting_prefix, 2);
            assert(zeros.update(0, zeros[0]) =~= zeros);
        }
    } else if irreversible {
        fast_dwt_9_7_scale_steps(l32, h32, l32, h32, low_first);
        reveal_with_fuel(part1_nine_seven_lifting_prefix, 5);
        fast_dwt_9_7_lift_step(l32, h32, l32, h32, low_first, true, part1_nine_seven_lift(0), 83_000_000, 55_000_000, 49_000_000, 132_000_000);
        fast_dwt_9_7_lift_step(l32, h32, l32, h32, low_first, false, part1_nine_seven_lift(1), 55_000_000, 132_000_000, 234_000_000, 289_000_000);
        fast_dwt_9_7_lift_step(l32, h32, l32, h32, low_first, true, part1_nine_seven_lift(2), 132_000_000, 289_000_000, 31_000_000, 163_000_000);
        fast_dwt_9_7_lift_step(l32, h32, l32, h32, low_first, false, part1_nine_seven_lift(3), 289_000_000, 163_000_000, 518_000_000, 807_000_000);
    } else {
        fast_dwt_5_3_update_step(l32, h32, l32, low_first);
        fast_dwt_5_3_predict_step(l32, h32, h32, low_first);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_dwt_fused_rows_closed_form(
    band: Part1WorkingSubbandModel,
    source: Seq<i64>,
    width: u32,
    x: u32,
    y: u32,
    count: nat,
)
    requires
        band.0 > 0,
        width > 0,
        x as int + width as int <= band.0,
        y as int + count <= band.1,
        band.3.len() == (band.0 as int) * (band.1 as int),
        band.4.len() == (band.0 as int) * (band.1 as int),
        count * (width as int) <= source.len(),
    ensures
        part2_fused_rows(band, source, width, x, y, count).0 == band.0
            && part2_fused_rows(band, source, width, x, y, count).1 == band.1
            && part2_fused_rows(band, source, width, x, y, count).2 == band.2
            && part2_fused_rows(band, source, width, x, y, count).3.len() == band.3.len()
            && part2_fused_rows(band, source, width, x, y, count).4.len() == band.4.len()
            && (forall|r: int, c: int| 0 <= r < band.1 && 0 <= c < band.0 ==> {
                let inside = y as int <= r && r < y as int + count && x as int <= c && c < x as int + width as int;
                #[trigger] part2_fused_rows(band, source, width, x, y, count).3[r * (band.0 as int) + c]
                    == if inside { source[(r - y as int) * (width as int) + (c - x as int)] } else { band.3[r * (band.0 as int) + c] }
                    && part2_fused_rows(band, source, width, x, y, count).4[r * (band.0 as int) + c]
                    == if inside { true } else { band.4[r * (band.0 as int) + c] }
            }),
    decreases count,
{
    if count == 0 {
    } else {
        assert((count - 1) * (width as int) <= source.len()) by(nonlinear_arith)
            requires count > 0, width > 0, count * (width as int) <= source.len();
        fast_dwt_fused_rows_closed_form(band, source, width, x, y, (count - 1) as nat);
        let prev = part2_fused_rows(band, source, width, x, y, (count - 1) as nat);
        let out = part2_fused_rows(band, source, width, x, y, count);
        let row_y = y as int + count - 1;
        let start = row_y * (band.0 as int) + x as int;
        assert forall|r: int, c: int| 0 <= r < band.1 && 0 <= c < band.0 implies {
            let inside = y as int <= r && r < y as int + count && x as int <= c && c < x as int + width as int;
            #[trigger] out.3[r * (band.0 as int) + c] == if inside { source[(r - y as int) * (width as int) + (c - x as int)] } else { band.3[r * (band.0 as int) + c] }
                && out.4[r * (band.0 as int) + c] == if inside { true } else { band.4[r * (band.0 as int) + c] }
        } by {
            let idx = r * (band.0 as int) + c;
            assert(0 <= idx < band.3.len()) by(nonlinear_arith)
                requires idx == r * (band.0 as int) + c, 0 <= r < band.1, 0 <= c < band.0,
                    band.3.len() == (band.0 as int) * (band.1 as int);
            rowwise_index(r, c, band.0 as int);
            if r == row_y && x as int <= c && c < x as int + width as int {
                assert(start <= idx && idx < start + width as int);
                assert(idx - start == c - x as int);
                assert(((count - 1) as int) * (width as int) + (idx - start) == (r - y as int) * (width as int) + (c - x as int));
            } else {
                assert(idx < start || idx >= start + width as int) by(nonlinear_arith)
                    requires idx == r * (band.0 as int) + c, start == row_y * (band.0 as int) + x as int,
                        0 <= c < band.0, 0 <= x as int, x as int + width as int <= band.0,
                        !(r == row_y && x as int <= c && c < x as int + width as int);
                assert(out.3[idx] == prev.3[idx] && out.4[idx] == prev.4[idx]);
                let _ = prev.3[r * (band.0 as int) + c];
            }
        }
    }
}

}
