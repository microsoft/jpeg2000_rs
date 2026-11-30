//! Modular totality proofs for standard Part 1 MQ and legacy Tier-1 segments
//! when compressed input has no invalid `(0xff, 0x80..=0x8f)` pair and work budget covers the worst case.
use super::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_multiples_basic};
use vstd::arithmetic::power2::{lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_unfold, pow2};

verus! {

#[verifier::spinoff_prover]
proof fn mod_zero_add(a: nat, b: nat, d: nat)
    requires
        d > 0,
        a % d == 0,
        b % d == 0,
    ensures
        (a + b) % d == 0,
{
    lemma_fundamental_div_mod(a as int, d as int);
    lemma_fundamental_div_mod(b as int, d as int);
    let q = (a / d + b / d) as int;
    assert((a + b) as int == q * (d as int)) by(nonlinear_arith)
        requires a as int == (d as int) * (a / d) as int, b as int == (d as int) * (b / d) as int,
            q == (a / d) as int + (b / d) as int;
    lemma_mod_multiples_basic(q, d as int);
}

#[verifier::spinoff_prover]
proof fn mod_zero_double(a: nat, d: nat)
    requires
        d > 0,
        a % d == 0,
    ensures
        (a * 2) % (2 * d) == 0,
{
    lemma_fundamental_div_mod(a as int, d as int);
    let q = (a / d) as int;
    assert((a * 2) as int == q * ((2 * d) as int)) by(nonlinear_arith)
        requires a as int == (d as int) * q;
    lemma_mod_multiples_basic(q, (2 * d) as int);
}

#[verifier::spinoff_prover]
proof fn mod_zero_sub_mul(a: nat, k: nat, m: nat, d: nat)
    requires
        d > 0,
        a % d == 0,
        m % d == 0,
        k * m <= a,
    ensures
        ((a - k * m) as nat) % d == 0,
{
    lemma_fundamental_div_mod(a as int, d as int);
    lemma_fundamental_div_mod(m as int, d as int);
    let q = (a / d) as int - (k as int) * ((m / d) as int);
    assert((a - k * m) as int == q * (d as int)) by(nonlinear_arith)
        requires a as int == (d as int) * ((a / d) as int),
            m as int == (d as int) * ((m / d) as int),
            q == (a / d) as int - (k as int) * ((m / d) as int);
    lemma_mod_multiples_basic(q, d as int);
}

pub(crate) open spec fn private_legacy_no_invalid_ff_pair(input: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < input.len() - 1 ==> !(#[trigger] input[i] == 0xffu8 && 0x80u8 <= input[i + 1] && input[i + 1] <= 0x8fu8)
}

pub(crate) proof fn private_legacy_no_invalid_ff_pair_prefix(a: Seq<u8>, b: Seq<u8>)
    requires
        private_legacy_no_invalid_ff_pair(a + b),
    ensures
        private_legacy_no_invalid_ff_pair(a),
{
    let ab = a + b;
    assert forall|i: int| 0 <= i < a.len() - 1 implies
        !(#[trigger] a[i] == 0xffu8 && 0x80u8 <= a[i + 1] && a[i + 1] <= 0x8fu8) by {
        assert(ab[i] == a[i]);
        assert(ab[i + 1] == a[i + 1]);
    }
}

#[verifier::opaque]
pub(crate) open spec fn mq_sound(s: Part1MqState) -> bool {
    s.contexts.len() == 19
        && (forall|i: int| 0 <= i < 19 ==> s.contexts[i].0 < 47)
        && 0x8000 <= s.a && s.a <= 0xffff
        && s.ct <= 8
        && (s.c as nat) < (s.a as nat) * 65536
        && (s.c as nat) % pow2((16 - s.ct) as nat) == 0
        && s.byte_index <= s.input.len()
        && s.input.len() <= usize::MAX
        && private_legacy_no_invalid_ff_pair(s.input)
        && s.marker_padding_count <= s.work_units + 1
}

#[verifier::spinoff_prover]
proof fn pow2_small_values()
    ensures
        pow2(0) == 1,
        pow2(7) == 128,
        pow2(8) == 256,
        pow2(9) == 512,
        pow2(15) == 32768,
        pow2(16) == 65536,
{
    vstd::arithmetic::power2::lemma2_to64();
}

#[verifier::spinoff_prover]
proof fn mq_probs_valid(st: u8)
    requires
        st < 47,
    ensures
        ({
            let p = part1_mq_probabilities()[st as int];
            1 <= p.0 && p.0 <= 0x5601u16 && p.1 < 47 && p.2 < 47
        }),
{
    assert(part1_mq_probabilities().len() == 47);
}

#[verifier::spinoff_prover]
proof fn mq_byte_in_sound_core(s: Part1MqState)
    requires
        s.ct == 0,
        0 < s.a && s.a <= 0xffff,
        (s.c as nat) < (s.a as nat) * 65536,
        (s.c as nat) % 65536 == 0,
        s.byte_index <= s.input.len(),
        s.input.len() <= usize::MAX,
        private_legacy_no_invalid_ff_pair(s.input),
        s.marker_padding_count < u64::MAX,
    ensures
        ({
            let r = part1_mq_byte_in(s);
            let t = r.1;
            r.0.is_ok()
                && t.input == s.input
                && t.contexts == s.contexts
                && t.a == s.a
                && t.work_units == s.work_units
                && t.maximum_work_units == s.maximum_work_units
                && t.byte_index <= t.input.len()
                && (t.ct == 7 || t.ct == 8)
                && (t.c as nat) < (t.a as nat) * 65536
                && (t.c as nat) % pow2((16 - t.ct) as nat) == 0
                && t.marker_padding_count <= s.marker_padding_count + 1
        }),
{
    pow2_small_values();
    let current = part1_mq_current(s);
    let next = part1_mq_next(s);
    // Prove !(current == 0xff && 0x80 <= next <= 0x8f)
    assert(!(current == 0xffu8 && 0x80u8 <= next && next <= 0x8fu8)) by {
        if s.byte_index < s.input.len() && s.byte_index + 1 < s.input.len() {
            assert(current == s.input[s.byte_index as int]);
            assert(next == s.input[s.byte_index as int + 1]);
        } else {
            assert(next == 0xffu8);
        }
    }
    let addend = part1_mq_byte_addend(current, next);
    let new_ct = part1_mq_byte_ct(current, next);
    assert(new_ct == 7 || new_ct == 8);
    if current == 0xffu8 && next > 0x8fu8 {
        assert(addend == 0xff00u32 && new_ct == 8);
        assert((addend as nat) % 256 == 0);
        assert(addend <= 0xff00u32);
    } else if current == 0xffu8 {
        assert(next <= 0x7fu8);
        assert(new_ct == 7);
        assert(addend == ((next as u32) << 9));
        assert(((next as u32) << 9) == (next as u32) * 512) by(bit_vector)
            requires next <= 0x7fu8;
        assert(addend <= 0xfe00u32);
        assert((addend as nat) % 512 == 0) by(nonlinear_arith)
            requires addend == (next as u32) * 512;
    } else {
        assert(new_ct == 8);
        assert(addend == ((next as u32) << 8));
        assert(((next as u32) << 8) == (next as u32) * 256) by(bit_vector);
        assert(addend <= 0xff00u32);
        assert((addend as nat) % 256 == 0) by(nonlinear_arith)
            requires addend == (next as u32) * 256;
    }
    assert((s.c as nat) <= ((s.a as nat) - 1) * 65536) by(nonlinear_arith)
        requires (s.c as nat) < (s.a as nat) * 65536, (s.c as nat) % 65536 == 0, s.a >= 1;
    assert((s.c as nat) + (addend as nat) < (s.a as nat) * 65536) by(nonlinear_arith)
        requires (s.c as nat) <= ((s.a as nat) - 1) * 65536, addend <= 0xff00u32;
    assert((s.c as nat) + (addend as nat) <= u32::MAX) by(nonlinear_arith)
        requires (s.c as nat) + (addend as nat) < (s.a as nat) * 65536, s.a <= 0xffff;
    let d = pow2((16 - new_ct) as nat);
    assert(d == 256 || d == 512);
    assert((s.c as nat) % d == 0) by(nonlinear_arith)
        requires (s.c as nat) % 65536 == 0, d == 256 || d == 512;
    mod_zero_add(s.c as nat, addend as nat, d);
}

#[verifier::spinoff_prover]
pub(crate) proof fn mq_initial_sound(
    input: Seq<u8>,
    input_limit: u64,
    work_limit: u64,
)
    requires
        input.len() <= input_limit,
        input.len() <= usize::MAX,
        private_legacy_no_invalid_ff_pair(input),
    ensures
        part1_mq_initial(input, input_limit, work_limit).is_ok(),
        ({
            let mq = part1_mq_initial(input, input_limit, work_limit).get_Ok_0();
            mq_sound(mq) && mq.work_units == 0 && mq.maximum_work_units == work_limit
        }),
{
    reveal(part1_mq_initial);
    reveal(mq_sound);
    pow2_small_values();
    let b0: u32 = if input.len() == 0 { 0xff0000u32 } else { (input[0] as u32) << 16 };
    assert(b0 <= 0xff0000u32 && (b0 as nat) % 65536 == 0) by {
        if input.len() > 0 {
            let x = input[0];
            assert(((x as u32) << 16) == (x as u32) * 65536) by(bit_vector);
            assert((b0 as nat) % 65536 == 0) by(nonlinear_arith)
                requires b0 == (x as u32) * 65536;
        }
    }
    let before = Part1MqState {
        input,
        byte_index: 0,
        a: 0x8000,
        c: b0,
        ct: 0,
        contexts: Seq::new(19, |_i: int| (0u8, false)),
        work_units: 0,
        maximum_work_units: work_limit,
        marker_padding_count: 0,
    };
    assert((before.c as nat) < (0x0100u32 as nat) * 65536);
    // Run byte_in with synthetic a = 0x0100 to get c_loaded < 0x0100 * 65536 = 0x0100_0000!
    let before_tight = Part1MqState { a: 0x0100, ..before };
    mq_byte_in_sound_core(before_tight);
    let loaded = part1_mq_byte_in(before);
    let loaded_tight = part1_mq_byte_in(before_tight);
    assert(loaded.0.is_ok());
    assert(loaded.1.c == loaded_tight.1.c);
    assert(loaded.1.ct == loaded_tight.1.ct);
    assert(loaded.1.byte_index == loaded_tight.1.byte_index);
    assert(loaded.1.marker_padding_count == loaded_tight.1.marker_padding_count);
    let s = loaded.1;
    assert((s.c as nat) < 0x0100_0000nat);
    assert((s.c as nat) * 128 < 0x8000_0000nat) by(nonlinear_arith)
        requires (s.c as nat) < 0x0100_0000nat;
    let new_ct = (s.ct - 7) as u8;
    assert(new_ct == 0 || new_ct == 1);
    assert(((s.c as nat) * 128) % pow2((16 - new_ct) as nat) == 0) by {
        if s.ct == 7 {
            assert((s.c as nat) % 512 == 0);
            assert(pow2(16) == 65536);
            assert(((s.c as nat) * 128) % 65536 == 0) by(nonlinear_arith)
                requires (s.c as nat) % 512 == 0;
        } else {
            assert(s.ct == 8);
            assert((s.c as nat) % 256 == 0);
            assert(pow2(15) == 32768);
            assert(((s.c as nat) * 128) % 32768 == 0) by(nonlinear_arith)
                requires (s.c as nat) % 256 == 0;
        }
    }
}

#[verifier::spinoff_prover]
proof fn mq_renorm_step_sound(s: Part1MqState)
    requires
        s.contexts.len() == 19,
        forall|i: int| 0 <= i < 19 ==> s.contexts[i].0 < 47,
        0 < s.a && s.a < 0x8000,
        s.ct <= 8,
        (s.c as nat) < (s.a as nat) * 65536,
        (s.c as nat) % pow2((16 - s.ct) as nat) == 0,
        s.byte_index <= s.input.len(),
        s.input.len() <= usize::MAX,
        private_legacy_no_invalid_ff_pair(s.input),
        s.work_units < s.maximum_work_units,
        s.work_units < u64::MAX,
        s.marker_padding_count <= s.work_units + 1,
        s.marker_padding_count < u64::MAX,
    ensures
        ({
            let r = part1_mq_renorm_step(s);
            let t = r.1;
            r.0.is_ok()
                && t.input == s.input
                && t.contexts == s.contexts
                && t.a == (s.a * 2) as u32
                && t.ct <= 7
                && (t.c as nat) < (t.a as nat) * 65536
                && (t.c as nat) % pow2((16 - t.ct) as nat) == 0
                && t.byte_index <= t.input.len()
                && t.work_units == s.work_units + 1
                && t.maximum_work_units == s.maximum_work_units
                && t.marker_padding_count <= t.work_units + 1
        }),
{
    pow2_small_values();
    if s.ct == 0 {
        mq_byte_in_sound_core(s);
    }
    let loaded = if s.ct == 0 { part1_mq_byte_in(s) } else { (Ok(()), s) };
    let t = loaded.1;
    assert(loaded.0.is_ok());
    assert(1 <= t.ct && t.ct <= 8);
    assert(t.a == s.a && t.a < 0x8000);
    assert((t.c as nat) < (t.a as nat) * 65536);
    assert((t.c as nat) <= u32::MAX / 2) by(nonlinear_arith)
        requires (t.c as nat) < (t.a as nat) * 65536, t.a < 0x8000;
    let d1 = pow2((16 - t.ct) as nat);
    let d2 = pow2((16 - (t.ct - 1)) as nat);
    lemma_pow2_unfold((16 - (t.ct - 1)) as nat);
    lemma_pow2_pos((16 - t.ct) as nat);
    assert(d2 == 2 * d1);
    mod_zero_double(t.c as nat, d1);
}

#[verifier::spinoff_prover]
proof fn mq_renormalize_sound(s: Part1MqState, rem: nat)
    requires
        s.contexts.len() == 19,
        forall|i: int| 0 <= i < 19 ==> s.contexts[i].0 < 47,
        0 < s.a && s.a <= 0xffff,
        s.ct <= 8,
        (s.c as nat) < (s.a as nat) * 65536,
        (s.c as nat) % pow2((16 - s.ct) as nat) == 0,
        s.byte_index <= s.input.len(),
        s.input.len() <= usize::MAX,
        private_legacy_no_invalid_ff_pair(s.input),
        (s.a as nat) * pow2(rem) >= 0x8000,
        s.work_units + rem <= s.maximum_work_units,
        s.maximum_work_units <= u64::MAX / 2,
        s.marker_padding_count <= s.work_units + 1,
    ensures
        ({
            let r = part1_mq_renormalize(s, rem);
            let t = r.1;
            r.0.is_ok()
                && mq_sound(t)
                && t.input == s.input
                && t.maximum_work_units == s.maximum_work_units
                && t.work_units <= s.work_units + rem
        }),
    decreases rem,
{
    reveal(mq_sound);
    if s.a >= 0x8000 {
    } else {
        assert(rem > 0) by {
            if rem == 0 {
                vstd::arithmetic::power2::lemma2_to64();
            }
        }
        mq_renorm_step_sound(s);
        let step = part1_mq_renorm_step(s);
        let t = step.1;
        lemma_pow2_unfold(rem);
        assert(t.a as nat == 2 * (s.a as nat)) by {
            assert(s.a < 0x8000);
        }
        assert((t.a as nat) * pow2((rem - 1) as nat) == (s.a as nat) * pow2(rem)) by(nonlinear_arith)
            requires t.a as nat == 2 * (s.a as nat), pow2(rem) == 2 * pow2((rem - 1) as nat);
        mq_renormalize_sound(t, (rem - 1) as nat);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn mq_decode_sound(s: Part1MqState, index: usize)
    requires
        mq_sound(s),
        index < 19,
        s.work_units + 16 <= s.maximum_work_units,
        s.maximum_work_units <= u64::MAX / 2,
    ensures
        ({
            let r = part1_mq_decode(s, index);
            let t = r.1;
            r.0.is_ok()
                && mq_sound(t)
                && t.input == s.input
                && t.maximum_work_units == s.maximum_work_units
                && t.work_units <= s.work_units + 16
        }),
{
    reveal(mq_sound);
    pow2_small_values();
    let ctx = s.contexts[index as int];
    mq_probs_valid(ctx.0);
    let p = part1_mq_probabilities()[ctx.0 as int];
    let t = Part1MqState { work_units: (s.work_units + 1) as u64, ..s };
    let interval = Part1MqState { a: (t.a - p.0) as u32, ..t };
    assert(interval.a >= 0x8000 - 0x5601);
    assert(interval.a >= 1 && p.0 >= 1);
    let tc: u32 = t.c;
    assert((tc >> 16) == tc / 65536) by(bit_vector);
    if (t.c >> 16) < p.0 as u32 {
        assert((t.c as nat) < (p.0 as nat) * 65536) by(nonlinear_arith)
            requires (tc / 65536) < p.0, tc == t.c;
        let ex_in = Part1MqState { a: p.0 as u32, ..interval };
        let lps = interval.a >= p.0 as u32;
        let next_st = if lps { p.2 } else { p.1 };
        let after_tr = Part1MqState {
            contexts: ex_in.contexts.update(index as int, (next_st, ex_in.contexts[index as int].1 != (lps && p.3))),
            ..ex_in
        };
        assert(forall|i: int| 0 <= i < 19 ==> after_tr.contexts[i].0 < 47);
        assert((after_tr.a as nat) * pow2(15) >= 0x8000) by(nonlinear_arith)
            requires after_tr.a >= 1, pow2(15) == 32768;
        assert((after_tr.a as nat) * pow2(16) >= 0x8000) by {
            lemma_pow2_unfold(16);
        }
        mq_renormalize_sound(after_tr, 15);
        mq_renorm_extra_fuel(after_tr, 15, 16);
    } else {
        assert((p.0 as nat) * 65536 <= t.c as nat) by(nonlinear_arith)
            requires (tc / 65536) >= p.0, tc == t.c;
        let new_c = (t.c - (p.0 as int) * 65536) as u32;
        assert((new_c as nat) < (interval.a as nat) * 65536) by(nonlinear_arith)
            requires (t.c as nat) < (t.a as nat) * 65536, interval.a == t.a - p.0,
                (new_c as nat) == (t.c as nat) - (p.0 as nat) * 65536;
        let d = pow2((16 - t.ct) as nat);
        pow2_divides_65536((16 - t.ct) as nat);
        mod_zero_sub_mul(t.c as nat, p.0 as nat, 65536nat, d);
        let code = Part1MqState { c: new_c, ..interval };
        let ia: u32 = interval.a;
        assert((ia & 0x8000 == 0) == (ia < 0x8000)) by(bit_vector)
            requires ia <= 0xffff;
        if interval.a & 0x8000 == 0 {
            let lps = code.a < p.0 as u32;
            let next_st = if lps { p.2 } else { p.1 };
            let after_tr = Part1MqState {
                contexts: code.contexts.update(index as int, (next_st, code.contexts[index as int].1 != (lps && p.3))),
                ..code
            };
            assert(forall|i: int| 0 <= i < 19 ==> after_tr.contexts[i].0 < 47);
            assert((after_tr.a as nat) * pow2(15) >= 0x8000) by(nonlinear_arith)
                requires after_tr.a >= 1, pow2(15) == 32768;
            mq_renormalize_sound(after_tr, 15);
            mq_renorm_extra_fuel(after_tr, 15, 16);
        } else {
            assert(code.a >= 0x8000);
        }
    }
}

#[verifier::spinoff_prover]
proof fn pow2_divides_65536(e: nat)
    requires
        e <= 16,
    ensures
        pow2(e) > 0 && 65536nat % pow2(e) == 0,
{
    lemma_pow2_pos(e);
    vstd::arithmetic::power2::lemma2_to64();
    lemma_pow2_adds(e, (16 - e) as nat);
    let q = pow2((16 - e) as nat);
    assert(65536int == (q as int) * (pow2(e) as int)) by(nonlinear_arith)
        requires pow2(e) * q == 65536nat;
    lemma_mod_multiples_basic(q as int, pow2(e) as int);
}

#[verifier::spinoff_prover]
proof fn mq_renorm_extra_fuel(s: Part1MqState, r1: nat, r2: nat)
    requires
        r1 <= r2,
        part1_mq_renormalize(s, r1).0.is_ok(),
    ensures
        part1_mq_renormalize(s, r2) == part1_mq_renormalize(s, r1),
    decreases r1,
{
    if s.a >= 0x8000 {
    } else {
        assert(r1 > 0);
        let step = part1_mq_renorm_step(s);
        assert(step.0.is_ok());
        mq_renorm_extra_fuel(step.1, (r1 - 1) as nat, (r2 - 1) as nat);
    }
}

pub(crate) open spec fn legacy_coeff_small(c: Tier1RawCoefficient, cap: nat) -> bool {
    c.limbs.len() == 6
        && c.limbs[1] == 0
        && c.limbs[2] == 0
        && c.limbs[3] == 0
        && c.limbs[4] == 0
        && c.limbs[5] == 0
        && (c.limbs[0] as nat) <= cap
}

pub(crate) open spec fn legacy_plane_valid(plane: Tier1RawPlane, cap: nat) -> bool {
    plane.width > 0
        && plane.height > 0
        && (plane.width as nat) * (plane.height as nat) <= 4096
        && plane.coefficients.len() == (plane.width as nat) * (plane.height as nat)
        && cap <= 0x0100_0000_0000_0000nat
        && forall|i: int| 0 <= i < plane.coefficients.len() ==> legacy_coeff_small(#[trigger] plane.coefficients[i], cap)
}

pub(crate) open spec fn legacy_stats_bounded(st: crate::tier1::Tier1PassStatistics, bound: nat) -> bool {
    st.coefficients_scanned <= bound
        && st.coding_symbols <= bound
        && st.newly_significant <= bound
        && st.refined_coefficients <= bound
        && st.run_mode_columns <= bound
}

pub(crate) open spec fn legacy_frame_valid(f: Part1LegacyFrame, cap: nat, stat_bound: nat) -> bool {
    legacy_plane_valid(f.plane, cap)
        && f.state.width == f.plane.width
        && f.state.height == f.plane.height
        && f.state.bitplane < 31
        && f.state.significant_before.len() == f.plane.coefficients.len()
        && f.state.significance_visited.len() == f.plane.coefficients.len()
        && (forall|i: int| 0 <= i < f.plane.coefficients.len() ==>
            f.state.significant_before[i] ==> f.plane.coefficients[i].significant)
        && (f.symbols is Mq)
        && mq_sound(f.symbols->Mq_0)
        && f.symbols->Mq_0.maximum_work_units <= u64::MAX / 2
        && legacy_stats_bounded(f.statistics, stat_bound)
}

#[verifier::spinoff_prover]
proof fn small_limbs_value(limbs: Seq<u64>)
    requires
        limbs.len() == 6,
        limbs[1] == 0 && limbs[2] == 0 && limbs[3] == 0 && limbs[4] == 0 && limbs[5] == 0,
    ensures
        part1_magnitude_value(limbs) == limbs[0] as nat,
{
    vstd::arithmetic::power2::lemma2_to64();
    assert(pow2(0) == 1);
    reveal_with_fuel(part1_magnitude_prefix_value, 7);
    assert((limbs[0] as nat) * pow2(0) == limbs[0] as nat);
    assert((limbs[1] as nat) * pow2(64) == 0) by(nonlinear_arith) requires limbs[1] == 0;
    assert((limbs[2] as nat) * pow2(128) == 0) by(nonlinear_arith) requires limbs[2] == 0;
    assert((limbs[3] as nat) * pow2(192) == 0) by(nonlinear_arith) requires limbs[3] == 0;
    assert((limbs[4] as nat) * pow2(256) == 0) by(nonlinear_arith) requires limbs[4] == 0;
    assert((limbs[5] as nat) * pow2(320) == 0) by(nonlinear_arith) requires limbs[5] == 0;
    assert(part1_magnitude_prefix_value(limbs, 1) == limbs[0] as nat);
    assert(part1_magnitude_prefix_value(limbs, 2) == limbs[0] as nat);
    assert(part1_magnitude_prefix_value(limbs, 3) == limbs[0] as nat);
    assert(part1_magnitude_prefix_value(limbs, 4) == limbs[0] as nat);
    assert(part1_magnitude_prefix_value(limbs, 5) == limbs[0] as nat);
    assert(part1_magnitude_prefix_value(limbs, 6) == limbs[0] as nat);
}

#[verifier::spinoff_prover]
proof fn tier1_value_limbs_small(v: nat)
    requires
        v < 18446744073709551616nat,
    ensures
        ({
            let l = tier1_value_limbs(v);
            l.len() == 6 && l[0] == v as u64 && l[1] == 0 && l[2] == 0 && l[3] == 0 && l[4] == 0 && l[5] == 0
        }),
{
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    assert(pow2(0) == 1);
    assert(pow2(64) == 18446744073709551616nat);
    assert(pow2(128) >= pow2(64)) by { vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 128); }
    assert(pow2(192) >= pow2(64)) by { vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 192); }
    assert(pow2(256) >= pow2(64)) by { vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 256); }
    assert(pow2(320) >= pow2(64)) by { vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 320); }
    let l = tier1_value_limbs(v);
    assert(v / 1nat == v && v % 18446744073709551616nat == v);
    assert(l[0] == v as u64);
    assert(v / pow2(64) == 0) by(nonlinear_arith) requires v < pow2(64), pow2(64) > 0;
    assert(v / pow2(128) == 0) by(nonlinear_arith) requires v < pow2(128), pow2(128) > 0;
    assert(v / pow2(192) == 0) by(nonlinear_arith) requires v < pow2(192), pow2(192) > 0;
    assert(v / pow2(256) == 0) by(nonlinear_arith) requires v < pow2(256), pow2(256) > 0;
    assert(v / pow2(320) == 0) by(nonlinear_arith) requires v < pow2(320), pow2(320) > 0;
    assert(l[1] == 0 && l[2] == 0 && l[3] == 0 && l[4] == 0 && l[5] == 0);
}

#[verifier::spinoff_prover]
proof fn magnitude_bit_small(bp: u16)
    requires
        bp < 31,
    ensures
        ({
            let l = part1_magnitude_bit(bp);
            l.len() == 6 && (l[0] as nat) < 0x8000_0000nat
                && l[1] == 0 && l[2] == 0 && l[3] == 0 && l[4] == 0 && l[5] == 0
                && pow2(bp as nat) > 0 && pow2(bp as nat) < 0x8000_0000nat
        }),
{
    vstd::arithmetic::power2::lemma2_to64();
    assert((1u64 << (bp as u64)) < 0x8000_0000u64) by(bit_vector)
        requires bp < 31;
    lemma_pow2_pos(bp as nat);
    vstd::arithmetic::power2::lemma_pow2_strictly_increases(bp as nat, 31);
    assert(pow2(31) == 0x8000_0000nat);
}

#[verifier::spinoff_prover]
proof fn ht_neighbor_step_total(
    plane: Tier1RawPlane,
    x: u16,
    y: u16,
    dx: i8,
    dy: i8,
    kind: u8,
    summary: crate::tier1::NeighborSummary,
)
    requires
        plane.width > 0 && plane.height > 0,
        (plane.width as nat) * (plane.height as nat) <= 4096,
        plane.coefficients.len() == (plane.width as nat) * (plane.height as nat),
        x < plane.width && y < plane.height,
        -1 <= dx && dx <= 1 && -1 <= dy && dy <= 1,
        kind == 0 || kind == 1 || kind == 2,
        kind == 0 ==> summary.horizontal_significant < 2 && -1 <= summary.horizontal_sign_balance && summary.horizontal_sign_balance <= 1,
        kind == 1 ==> summary.vertical_significant < 2 && -1 <= summary.vertical_sign_balance && summary.vertical_sign_balance <= 1,
        kind == 2 ==> summary.diagonal_significant < 4,
    ensures
        ({
            let r = ht_accumulate_neighbor(plane, x, y, dx, dy, kind, summary);
            let s = r.1;
            r.0.is_ok()
                && s.horizontal_significant <= summary.horizontal_significant + (if kind == 0 { 1u8 } else { 0u8 })
                && s.vertical_significant <= summary.vertical_significant + (if kind == 1 { 1u8 } else { 0u8 })
                && s.diagonal_significant <= summary.diagonal_significant + (if kind == 2 { 1u8 } else { 0u8 })
                && (kind != 0 ==> s.horizontal_sign_balance == summary.horizontal_sign_balance)
                && (kind == 0 ==> summary.horizontal_sign_balance - 1 <= s.horizontal_sign_balance && s.horizontal_sign_balance <= summary.horizontal_sign_balance + 1)
                && (kind != 1 ==> s.vertical_sign_balance == summary.vertical_sign_balance)
                && (kind == 1 ==> summary.vertical_sign_balance - 1 <= s.vertical_sign_balance && s.vertical_sign_balance <= summary.vertical_sign_balance + 1)
        }),
{
    let nx = x as int + dx as int;
    let ny = y as int + dy as int;
    if 0 <= nx && 0 <= ny && nx < plane.width && ny < plane.height {
        assert((ny as nat) * (plane.width as nat) + (nx as nat) < (plane.width as nat) * (plane.height as nat)) by(nonlinear_arith)
            requires 0 <= nx < plane.width, 0 <= ny < plane.height;
    }
}

#[verifier::spinoff_prover]
proof fn ht_neighbors_total(plane: Tier1RawPlane, x: u16, y: u16, causal: bool)
    requires
        plane.width > 0 && plane.height > 0,
        (plane.width as nat) * (plane.height as nat) <= 4096,
        plane.coefficients.len() == (plane.width as nat) * (plane.height as nat),
        x < plane.width && y < plane.height,
    ensures
        ht_neighbors(plane, x, y, causal).is_ok(),
        ({
            let s = ht_neighbors(plane, x, y, causal).get_Ok_0();
            s.horizontal_significant <= 2
                && s.vertical_significant <= 2
                && s.diagonal_significant <= 4
                && -2 <= s.horizontal_sign_balance && s.horizontal_sign_balance <= 2
                && -2 <= s.vertical_sign_balance && s.vertical_sign_balance <= 2
        }),
{
    hide(ht_accumulate_neighbor);
    assert((y as nat) * (plane.width as nat) + (x as nat) < (plane.width as nat) * (plane.height as nat)) by(nonlinear_arith)
        requires x < plane.width, y < plane.height;
    let s0 = ht_neighbor_zero();
    ht_neighbor_step_total(plane, x, y, (-1int) as i8, 0, 0, s0);
    let r1 = ht_accumulate_neighbor(plane, x, y, (-1int) as i8, 0, 0, s0);
    ht_neighbor_step_total(plane, x, y, 1, 0, 0, r1.1);
    let r2 = ht_neighbor_then(r1, plane, x, y, 1, 0, 0);
    ht_neighbor_step_total(plane, x, y, 0, (-1int) as i8, 1, r2.1);
    let r3 = ht_neighbor_then(r2, plane, x, y, 0, (-1int) as i8, 1);
    ht_neighbor_step_total(plane, x, y, (-1int) as i8, (-1int) as i8, 2, r3.1);
    let r4 = ht_neighbor_then(r3, plane, x, y, (-1int) as i8, (-1int) as i8, 2);
    ht_neighbor_step_total(plane, x, y, 1, (-1int) as i8, 2, r4.1);
    let r5 = ht_neighbor_then(r4, plane, x, y, 1, (-1int) as i8, 2);
    if !(causal && y % 4 == 3) {
        ht_neighbor_step_total(plane, x, y, 0, 1, 1, r5.1);
        let r6 = ht_neighbor_then(r5, plane, x, y, 0, 1, 1);
        ht_neighbor_step_total(plane, x, y, (-1int) as i8, 1, 2, r6.1);
        let r7 = ht_neighbor_then(r6, plane, x, y, (-1int) as i8, 1, 2);
        ht_neighbor_step_total(plane, x, y, 1, 1, 2, r7.1);
    }
}

#[verifier::spinoff_prover]
proof fn contexts_in_range(s: crate::tier1::NeighborSummary, orientation: crate::tier1::SubbandOrientation, coeff: Tier1RawCoefficient)
    requires
        s.horizontal_significant <= 2 && s.vertical_significant <= 2 && s.diagonal_significant <= 4,
    ensures
        part1_legacy_zero_context(s, orientation) < 19,
        part1_legacy_sign_context(s).context < 19,
        part1_legacy_refinement_context(coeff, s) < 19,
{
}

#[verifier::spinoff_prover]
proof fn legacy_symbol_sound(s: Part1LegacySymbols, index: usize)
    requires
        s is Mq,
        mq_sound(s->Mq_0),
        index < 19,
        s->Mq_0.work_units + 16 <= s->Mq_0.maximum_work_units,
        s->Mq_0.maximum_work_units <= u64::MAX / 2,
    ensures
        ({
            let r = part1_legacy_symbol(s, index);
            r.0.is_ok()
                && (r.1 is Mq)
                && mq_sound(r.1->Mq_0)
                && r.1->Mq_0.input == s->Mq_0.input
                && r.1->Mq_0.maximum_work_units == s->Mq_0.maximum_work_units
                && r.1->Mq_0.work_units <= s->Mq_0.work_units + 16
        }),
{
    reveal(part1_legacy_symbol);
    mq_decode_sound(s->Mq_0, index);
}

#[verifier::spinoff_prover]
proof fn legacy_sign_mark_stat_total(
    f: Part1LegacyFrame,
    x: u16,
    y: u16,
    summary: crate::tier1::NeighborSummary,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(f, cap, stat_bound),
        x < f.plane.width && y < f.plane.height,
        !f.plane.coefficients[(y as nat * f.plane.width as nat + x as nat) as int].significant,
        summary.horizontal_significant <= 2 && summary.vertical_significant <= 2 && summary.diagonal_significant <= 4,
        cap + 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 1 <= u32::MAX,
        f.symbols->Mq_0.work_units + 16 <= f.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_sign_mark_stat(f, x, y, summary);
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + 0x8000_0000nat, stat_bound + 1)
                && r.1.plane.width == f.plane.width && r.1.plane.height == f.plane.height
                && r.1.state == f.state
                && r.1.symbols->Mq_0.maximum_work_units == f.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= f.symbols->Mq_0.work_units + 16
        }),
{
    reveal(part1_legacy_sign_mark);
    assert((f.plane.width as nat) * (f.plane.height as nat) > 0) by(nonlinear_arith)
        requires f.plane.width > 0, f.plane.height > 0;
    contexts_in_range(summary, crate::tier1::SubbandOrientation::Ll, f.plane.coefficients[0]);
    let sign = part1_legacy_sign_context(summary);
    legacy_symbol_sound(f.symbols, sign.context as usize);
    magnitude_bit_small(f.state.bitplane);
    assert((y as nat) * (f.plane.width as nat) + (x as nat) < (f.plane.width as nat) * (f.plane.height as nat)) by(nonlinear_arith)
        requires x < f.plane.width, y < f.plane.height;
    let r = part1_legacy_sign_mark_stat(f, x, y, summary);
    let idx = (y as nat * f.plane.width as nat + x as nat) as int;
    assert forall|i: int| 0 <= i < r.1.plane.coefficients.len() implies
        legacy_coeff_small(#[trigger] r.1.plane.coefficients[i], cap + 0x8000_0000nat) by {
        if i != idx {
            assert(r.1.plane.coefficients[i] == f.plane.coefficients[i]);
        }
    }
    assert forall|i: int| 0 <= i < r.1.plane.coefficients.len() implies
        (r.1.state.significant_before[i] ==> r.1.plane.coefficients[i].significant) by {
        if i != idx {
            assert(r.1.plane.coefficients[i] == f.plane.coefficients[i]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn legacy_sig_cell_total(
    f: Part1LegacyFrame,
    x: u16,
    y: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(f, cap, stat_bound),
        x < f.plane.width && y < f.plane.height,
        cap + 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 4 <= u32::MAX,
        f.symbols->Mq_0.work_units + 32 <= f.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_sig_cell(f, x, y, orientation, causal);
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + 0x8000_0000nat, stat_bound + 4)
                && r.1.plane.width == f.plane.width && r.1.plane.height == f.plane.height
                && r.1.state.bitplane == f.state.bitplane
                && r.1.state.significant_before == f.state.significant_before
                && r.1.state.significance_propagation_complete == f.state.significance_propagation_complete
                && r.1.state.magnitude_refinement_complete == f.state.magnitude_refinement_complete
                && r.1.state.cleanup_complete == f.state.cleanup_complete
                && r.1.symbols->Mq_0.maximum_work_units == f.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= f.symbols->Mq_0.work_units + 32
        }),
{
    reveal(part1_legacy_sig_cell);
    assert((y as nat) * (f.plane.width as nat) + (x as nat) < (f.plane.width as nat) * (f.plane.height as nat)) by(nonlinear_arith)
        requires x < f.plane.width, y < f.plane.height;
    let idx = (y as nat * f.plane.width as nat + x as nat) as int;
    if !f.plane.coefficients[idx].significant {
        ht_neighbors_total(f.plane, x, y, causal);
        let summary = ht_neighbors(f.plane, x, y, causal).get_Ok_0();
        if ht_significant_neighbor_count(summary) != 0 {
            contexts_in_range(summary, orientation, f.plane.coefficients[idx]);
            let ctx = part1_legacy_zero_context(summary, orientation) as usize;
            let scanned = part1_legacy_stat(f, 0, 1).1;
            legacy_symbol_sound(scanned.symbols, ctx);
            let bit = part1_legacy_symbol(scanned.symbols, ctx);
            let decoded = Part1LegacyFrame { symbols: bit.1, ..scanned };
            let visited = Part1LegacyFrame {
                state: Part1LegacyBitplane {
                    significance_visited: decoded.state.significance_visited.update(idx, true),
                    ..decoded.state
                },
                ..decoded
            };
            let counted = part1_legacy_stat(visited, 1, 1).1;
            if bit.0.get_Ok_0() {
                legacy_sign_mark_stat_total(counted, x, y, summary, cap, stat_bound + 1);
            }
        }
    }
    let r = part1_legacy_sig_cell(f, x, y, orientation, causal);
    assert forall|i: int| 0 <= i < r.1.plane.coefficients.len() implies
        legacy_coeff_small(#[trigger] r.1.plane.coefficients[i], cap + 0x8000_0000nat) by {
        if r.1.plane == f.plane {
            assert(legacy_coeff_small(f.plane.coefficients[i], cap));
        }
    }
}

#[verifier::spinoff_prover]
proof fn legacy_mag_cell_total(
    f: Part1LegacyFrame,
    x: u16,
    y: u16,
    causal: bool,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(f, cap, stat_bound),
        x < f.plane.width && y < f.plane.height,
        cap + 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 4 <= u32::MAX,
        f.symbols->Mq_0.work_units + 16 <= f.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_mag_cell(f, x, y, causal);
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + 0x8000_0000nat, stat_bound + 4)
                && r.1.plane.width == f.plane.width && r.1.plane.height == f.plane.height
                && r.1.state == f.state
                && r.1.symbols->Mq_0.maximum_work_units == f.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= f.symbols->Mq_0.work_units + 16
        }),
{
    reveal(part1_legacy_mag_cell);
    assert((y as nat) * (f.plane.width as nat) + (x as nat) < (f.plane.width as nat) * (f.plane.height as nat)) by(nonlinear_arith)
        requires x < f.plane.width, y < f.plane.height;
    let idx = (y as nat * f.plane.width as nat + x as nat) as int;
    if f.state.significant_before[idx] {
        assert(f.plane.coefficients[idx].significant);
        assert(legacy_coeff_small(f.plane.coefficients[idx], cap));
        ht_neighbors_total(f.plane, x, y, causal);
        let summary = ht_neighbors(f.plane, x, y, causal).get_Ok_0();
        let coeff = f.plane.coefficients[idx];
        contexts_in_range(summary, crate::tier1::SubbandOrientation::Ll, coeff);
        let ctx = part1_legacy_refinement_context(coeff, summary) as usize;
        legacy_symbol_sound(f.symbols, ctx);
        small_limbs_value(coeff.limbs);
        magnitude_bit_small(f.state.bitplane);
        let bit_val = pow2(f.state.bitplane as nat);
        assert(part1_magnitude_value(coeff.limbs) + bit_val < 18446744073709551616nat);
        assert(pow2(384) > 18446744073709551616nat) by {
            vstd::arithmetic::power2::lemma2_to64_rest();
            assert(pow2(64) == 18446744073709551616nat);
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 384);
        }
        tier1_value_limbs_small(part1_magnitude_value(coeff.limbs) + bit_val);
    }
    let r = part1_legacy_mag_cell(f, x, y, causal);
    assert forall|i: int| 0 <= i < r.1.plane.coefficients.len() implies
        legacy_coeff_small(#[trigger] r.1.plane.coefficients[i], cap + 0x8000_0000nat) by {
        if i != idx {
            assert(r.1.plane.coefficients[i] == f.plane.coefficients[i]);
        }
    }
    assert forall|i: int| 0 <= i < r.1.plane.coefficients.len() implies
        (r.1.state.significant_before[i] ==> r.1.plane.coefficients[i].significant) by {
        if i != idx {
            assert(r.1.plane.coefficients[i] == f.plane.coefficients[i]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn legacy_cleanup_cell_total(
    f: Part1LegacyFrame,
    x: u16,
    y: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(f, cap, stat_bound),
        x < f.plane.width && y < f.plane.height,
        cap + 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 3 <= u32::MAX,
        f.symbols->Mq_0.work_units + 32 <= f.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_cleanup_cell(f, x, y, orientation, causal);
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + 0x8000_0000nat, stat_bound + 3)
                && r.1.plane.width == f.plane.width && r.1.plane.height == f.plane.height
                && r.1.state == f.state
                && r.1.symbols->Mq_0.maximum_work_units == f.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= f.symbols->Mq_0.work_units + 32
        }),
{
    reveal(part1_legacy_cleanup_cell);
    assert((y as nat) * (f.plane.width as nat) + (x as nat) < (f.plane.width as nat) * (f.plane.height as nat)) by(nonlinear_arith)
        requires x < f.plane.width, y < f.plane.height;
    let idx = (y as nat * f.plane.width as nat + x as nat) as int;
    if !f.plane.coefficients[idx].significant && !f.state.significance_visited[idx] {
        ht_neighbors_total(f.plane, x, y, causal);
        let summary = ht_neighbors(f.plane, x, y, causal).get_Ok_0();
        contexts_in_range(summary, orientation, f.plane.coefficients[idx]);
        let ctx = part1_legacy_zero_context(summary, orientation) as usize;
        legacy_symbol_sound(f.symbols, ctx);
        let bit = part1_legacy_symbol(f.symbols, ctx);
        let decoded = Part1LegacyFrame { symbols: bit.1, ..f };
        let counted = part1_legacy_stat(decoded, 1, 1).1;
        if bit.0.get_Ok_0() {
            legacy_sign_mark_stat_total(counted, x, y, summary, cap, stat_bound + 1);
        }
    }
    let r = part1_legacy_cleanup_cell(f, x, y, orientation, causal);
    assert forall|i: int| 0 <= i < r.1.plane.coefficients.len() implies
        legacy_coeff_small(#[trigger] r.1.plane.coefficients[i], cap + 0x8000_0000nat) by {
        if r.1.plane == f.plane {
            assert(legacy_coeff_small(f.plane.coefficients[i], cap));
        }
    }
}

#[verifier::spinoff_prover]
proof fn legacy_cleanup_rows_total(
    f: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    row: nat,
    rows: nat,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(f, cap, stat_bound),
        x < f.plane.width,
        row <= rows && rows <= 4,
        stripe as nat + rows <= f.plane.height as nat,
        cap + (rows - row) * 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 3 * (rows - row) <= u32::MAX,
        f.symbols->Mq_0.work_units + 32 * (rows - row) <= f.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_cleanup_rows(f, x, stripe, row, rows, orientation, causal);
            let rem = (rows - row) as nat;
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + rem * 0x8000_0000nat, stat_bound + 3 * rem)
                && r.1.plane.width == f.plane.width && r.1.plane.height == f.plane.height
                && r.1.state == f.state
                && r.1.symbols->Mq_0.maximum_work_units == f.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= f.symbols->Mq_0.work_units + 32 * rem
        }),
    decreases rows - row,
{
    if row < rows {
        legacy_cleanup_cell_total(f, x, (stripe as nat + row) as u16, orientation, causal, cap, stat_bound);
        let step = part1_legacy_cleanup_cell(f, x, (stripe as nat + row) as u16, orientation, causal);
        legacy_cleanup_rows_total(step.1, x, stripe, row + 1, rows, orientation, causal, cap + 0x8000_0000nat, stat_bound + 3);
    }
}

#[verifier::spinoff_prover]
proof fn legacy_rows_total(
    f: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    row: nat,
    rows: nat,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
    kind: u8,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(f, cap, stat_bound),
        kind == 0 || kind == 1 || kind == 2,
        x < f.plane.width,
        row <= rows && rows <= 4,
        stripe as nat + rows <= f.plane.height as nat,
        cap + (rows - row) * 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 4 * (rows - row) <= u32::MAX,
        f.symbols->Mq_0.work_units + 32 * (rows - row) <= f.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_rows(f, x, stripe, row, rows, orientation, causal, kind);
            let rem = (rows - row) as nat;
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + rem * 0x8000_0000nat, stat_bound + 4 * rem)
                && r.1.plane.width == f.plane.width && r.1.plane.height == f.plane.height
                && r.1.state.bitplane == f.state.bitplane
                && r.1.state.significant_before == f.state.significant_before
                && r.1.state.significance_propagation_complete == f.state.significance_propagation_complete
                && r.1.state.magnitude_refinement_complete == f.state.magnitude_refinement_complete
                && r.1.state.cleanup_complete == f.state.cleanup_complete
                && r.1.symbols->Mq_0.maximum_work_units == f.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= f.symbols->Mq_0.work_units + 32 * rem
        }),
    decreases rows - row,
{
    if row < rows {
        let y = (stripe as nat + row) as u16;
        if kind == 0 {
            legacy_sig_cell_total(f, x, y, orientation, causal, cap, stat_bound);
        } else if kind == 1 {
            legacy_mag_cell_total(f, x, y, causal, cap, stat_bound);
        } else {
            let scanned = part1_legacy_stat(f, 0, 1);
            legacy_cleanup_cell_total(scanned.1, x, y, orientation, causal, cap, stat_bound + 1);
        }
        let step = part1_legacy_cell(f, x, y, orientation, causal, kind);
        legacy_rows_total(step.1, x, stripe, row + 1, rows, orientation, causal, kind, cap + 0x8000_0000nat, stat_bound + 4);
    }
}

#[verifier::spinoff_prover]
proof fn cleanup_run_sound(
    plane: Tier1RawPlane,
    state: Part1LegacyBitplane,
    x: u16,
    stripe: u16,
    rows: u16,
    causal: bool,
    cap: nat,
)
    requires
        legacy_plane_valid(plane, cap),
        state.width == plane.width && state.height == plane.height,
        state.significant_before.len() == plane.coefficients.len(),
        state.significance_visited.len() == plane.coefficients.len(),
        x < plane.width,
        1 <= rows && rows <= 4,
        stripe as nat + rows as nat <= plane.height as nat,
    ensures
        part1_legacy_cleanup_run(plane, state, x, stripe, rows, causal).is_ok(),
        part1_legacy_cleanup_run(plane, state, x, stripe, rows, causal) == Ok::<bool, crate::DecodeError>(true) ==> (
            rows == 4
                && !plane.coefficients[(stripe as nat * plane.width as nat + x as nat) as int].significant
                && !plane.coefficients[((stripe + 1) as nat * plane.width as nat + x as nat) as int].significant
                && !plane.coefficients[((stripe + 2) as nat * plane.width as nat + x as nat) as int].significant
                && !plane.coefficients[((stripe + 3) as nat * plane.width as nat + x as nat) as int].significant
        ),
{
    reveal(part1_legacy_cleanup_run);
    reveal(part1_legacy_cleanup_candidate);
    assert(plane.height <= 4096) by(nonlinear_arith)
        requires plane.width >= 1, (plane.width as nat) * (plane.height as nat) <= 4096;
    if rows == 4 {
        assert forall|dy: u16| dy < 4 implies ({
            let c = #[trigger] part1_legacy_cleanup_candidate(plane, state, x, (stripe + dy) as u16, causal);
            c.is_ok()
                && (c == Ok::<bool, crate::DecodeError>(true) ==>
                    !plane.coefficients[(((stripe + dy) as nat) * (plane.width as nat) + (x as nat)) as int].significant)
        }) by {
            ht_neighbors_total(plane, x, (stripe + dy) as u16, causal);
            assert(((stripe + dy) as nat) * (plane.width as nat) + (x as nat) < (plane.width as nat) * (plane.height as nat)) by(nonlinear_arith)
                requires x < plane.width, stripe + dy < plane.height;
        }
        assert((stripe + 0u16) as u16 == stripe);
        assert(part1_legacy_cleanup_candidate(plane, state, x, stripe, causal).is_ok());
        assert(part1_legacy_cleanup_candidate(plane, state, x, (stripe + 1) as u16, causal).is_ok());
        assert(part1_legacy_cleanup_candidate(plane, state, x, (stripe + 2) as u16, causal).is_ok());
        assert(part1_legacy_cleanup_candidate(plane, state, x, (stripe + 3) as u16, causal).is_ok());
    }
}

#[verifier::spinoff_prover]
proof fn legacy_cleanup_interrupt_total(
    s0: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(s0, cap, stat_bound),
        x < s0.plane.width,
        stripe as nat + 4 <= s0.plane.height as nat,
        !s0.plane.coefficients[(stripe as nat * s0.plane.width as nat + x as nat) as int].significant,
        !s0.plane.coefficients[((stripe + 1) as nat * s0.plane.width as nat + x as nat) as int].significant,
        !s0.plane.coefficients[((stripe + 2) as nat * s0.plane.width as nat + x as nat) as int].significant,
        !s0.plane.coefficients[((stripe + 3) as nat * s0.plane.width as nat + x as nat) as int].significant,
        cap + 4 * 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 12 <= u32::MAX,
        s0.symbols->Mq_0.work_units + 144 <= s0.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_cleanup_interrupt(s0, x, stripe, orientation, causal);
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + 4 * 0x8000_0000nat, stat_bound + 12)
                && r.1.plane.width == s0.plane.width && r.1.plane.height == s0.plane.height
                && r.1.state == s0.state
                && r.1.symbols->Mq_0.maximum_work_units == s0.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= s0.symbols->Mq_0.work_units + 144
        }),
{
    reveal(part1_legacy_cleanup_interrupt);
    legacy_symbol_sound(s0.symbols, 18);
    let hbit = part1_legacy_symbol(s0.symbols, 18);
    legacy_symbol_sound(hbit.1, 18);
    let lbit = part1_legacy_symbol(hbit.1, 18);
    let s2 = part1_legacy_stat(Part1LegacyFrame { symbols: lbit.1, ..s0 }, 1, 2).1;
    let run: nat = if hbit.0.get_Ok_0() { if lbit.0.get_Ok_0() { 3nat } else { 2nat } }
        else if lbit.0.get_Ok_0() { 1nat } else { 0nat };
    let y = (stripe as nat + run) as u16;
    ht_neighbors_total(s2.plane, x, y, causal);
    let summary = ht_neighbors(s2.plane, x, y, causal).get_Ok_0();
    assert((y as nat) * (s2.plane.width as nat) + (x as nat) < (s2.plane.width as nat) * (s2.plane.height as nat)) by(nonlinear_arith)
        requires x < s2.plane.width, y < s2.plane.height;
    assert(!s2.plane.coefficients[(y as nat * s2.plane.width as nat + x as nat) as int].significant) by {
        assert((stripe + (run as u16)) as u16 == y);
    }
    legacy_sign_mark_stat_total(s2, x, y, summary, cap, stat_bound + 2);
    let marked = part1_legacy_sign_mark_stat(s2, x, y, summary);
    legacy_cleanup_rows_total(marked.1, x, stripe, run + 1, 4, orientation, causal, cap + 0x8000_0000nat, stat_bound + 3);
}

#[verifier::spinoff_prover]
proof fn legacy_cleanup_column_total(
    f: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    rows: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(f, cap, stat_bound),
        x < f.plane.width,
        1 <= rows && rows <= 4,
        stripe as nat + rows as nat <= f.plane.height as nat,
        cap + (rows as nat) * 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 4 * (rows as nat) <= u32::MAX,
        f.symbols->Mq_0.work_units + 40 * (rows as nat) <= f.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_cleanup_column(f, x, stripe, rows, orientation, causal);
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + (rows as nat) * 0x8000_0000nat, stat_bound + 4 * (rows as nat))
                && r.1.plane.width == f.plane.width && r.1.plane.height == f.plane.height
                && r.1.state.bitplane == f.state.bitplane
                && r.1.state.significant_before == f.state.significant_before
                && r.1.state.significance_propagation_complete == f.state.significance_propagation_complete
                && r.1.state.magnitude_refinement_complete == f.state.magnitude_refinement_complete
                && r.1.state.cleanup_complete == f.state.cleanup_complete
                && r.1.symbols->Mq_0.maximum_work_units == f.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= f.symbols->Mq_0.work_units + 40 * (rows as nat)
        }),
{
    reveal(part1_legacy_cleanup_column);
    cleanup_run_sound(f.plane, f.state, x, stripe, rows, causal, cap);
    let run_res = part1_legacy_cleanup_run(f.plane, f.state, x, stripe, rows, causal);
    if !run_res.get_Ok_0() {
        legacy_rows_total(f, x, stripe, 0, rows as nat, orientation, causal, 2, cap, stat_bound);
    } else {
        let c1 = part1_legacy_stat_then(part1_legacy_stat(f, 0, 4), 4, 1);
        assert(c1.0.is_ok());
        legacy_symbol_sound(c1.1.symbols, 17);
        let inter = part1_legacy_symbol(c1.1.symbols, 17);
        let c2 = part1_legacy_stat(Part1LegacyFrame { symbols: inter.1, ..c1.1 }, 1, 1);
        if inter.0.get_Ok_0() {
            legacy_cleanup_interrupt_total(c2.1, x, stripe, orientation, causal, cap, stat_bound + 4);
        } else {
            assert forall|i: int| 0 <= i < c2.1.plane.coefficients.len() implies
                legacy_coeff_small(#[trigger] c2.1.plane.coefficients[i], cap + (rows as nat) * 0x8000_0000nat) by {
                assert(legacy_coeff_small(f.plane.coefficients[i], cap));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn legacy_columns_total(
    f: Part1LegacyFrame,
    x: nat,
    stripe: u16,
    rows: nat,
    width: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
    kind: u8,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(f, cap, stat_bound),
        kind == 0 || kind == 1 || kind == 2,
        width == f.plane.width,
        x <= width,
        1 <= rows && rows <= 4,
        stripe as nat + rows <= f.plane.height as nat,
        cap + ((width - x) as nat) * rows * 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 4 * ((width - x) as nat) * rows <= u32::MAX,
        f.symbols->Mq_0.work_units + 40 * ((width - x) as nat) * rows <= f.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_columns(f, x, stripe, rows, width, orientation, causal, kind);
            let cells = ((width - x) as nat) * rows;
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + cells * 0x8000_0000nat, stat_bound + 4 * cells)
                && r.1.plane.width == f.plane.width && r.1.plane.height == f.plane.height
                && r.1.state.bitplane == f.state.bitplane
                && r.1.state.significant_before == f.state.significant_before
                && r.1.state.significance_propagation_complete == f.state.significance_propagation_complete
                && r.1.state.magnitude_refinement_complete == f.state.magnitude_refinement_complete
                && r.1.state.cleanup_complete == f.state.cleanup_complete
                && r.1.symbols->Mq_0.maximum_work_units == f.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= f.symbols->Mq_0.work_units + 40 * cells
        }),
    decreases width - x,
{
    if x < width {
        let rem = (width - x - 1) as nat;
        assert(((width - x) as nat) * rows == rows + rem * rows) by(nonlinear_arith)
            requires width > x, rem == (width - x - 1) as nat;
        assert(((width - x) as nat) * rows * 0x8000_0000nat == rows * 0x8000_0000nat + rem * rows * 0x8000_0000nat) by(nonlinear_arith)
            requires ((width - x) as nat) * rows == rows + rem * rows;
        assert(4 * ((width - x) as nat) * rows == 4 * rows + 4 * rem * rows) by(nonlinear_arith)
            requires ((width - x) as nat) * rows == rows + rem * rows;
        assert(40 * ((width - x) as nat) * rows == 40 * rows + 40 * rem * rows) by(nonlinear_arith)
            requires ((width - x) as nat) * rows == rows + rem * rows;
        if kind == 2 {
            legacy_cleanup_column_total(f, x as u16, stripe, rows as u16, orientation, causal, cap, stat_bound);
        } else {
            legacy_rows_total(f, x as u16, stripe, 0, rows, orientation, causal, kind, cap, stat_bound);
        }
        let step = if kind == 2 {
            part1_legacy_cleanup_column(f, x as u16, stripe, rows as u16, orientation, causal)
        } else {
            part1_legacy_rows(f, x as u16, stripe, 0, rows, orientation, causal, kind)
        };
        legacy_columns_total(step.1, x + 1, stripe, rows, width, orientation, causal, kind, cap + rows * 0x8000_0000nat, stat_bound + 4 * rows);
    }
}

#[verifier::spinoff_prover]
proof fn legacy_stripes_total(
    f: Part1LegacyFrame,
    stripe: nat,
    width: u16,
    height: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
    kind: u8,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_frame_valid(f, cap, stat_bound),
        kind == 0 || kind == 1 || kind == 2,
        width == f.plane.width && height == f.plane.height,
        stripe <= height,
        cap + ((height - stripe) as nat) * (width as nat) * 0x8000_0000nat <= 0x0100_0000_0000_0000nat,
        stat_bound + 4 * ((height - stripe) as nat) * (width as nat) <= u32::MAX,
        f.symbols->Mq_0.work_units + 40 * ((height - stripe) as nat) * (width as nat) <= f.symbols->Mq_0.maximum_work_units,
    ensures
        ({
            let r = part1_legacy_stripes(f, stripe, width, height, orientation, causal, kind);
            let cells = ((height - stripe) as nat) * (width as nat);
            r.0.is_ok()
                && legacy_frame_valid(r.1, cap + cells * 0x8000_0000nat, stat_bound + 4 * cells)
                && r.1.plane.width == f.plane.width && r.1.plane.height == f.plane.height
                && r.1.state.bitplane == f.state.bitplane
                && r.1.state.significant_before == f.state.significant_before
                && r.1.state.significance_propagation_complete == f.state.significance_propagation_complete
                && r.1.state.magnitude_refinement_complete == f.state.magnitude_refinement_complete
                && r.1.state.cleanup_complete == f.state.cleanup_complete
                && r.1.symbols->Mq_0.maximum_work_units == f.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= f.symbols->Mq_0.work_units + 40 * cells
        }),
    decreases height - stripe,
{
    if stripe < height {
        let rows = if height - stripe < 4 { (height - stripe) as nat } else { 4nat };
        let next_stripe = stripe + rows;
        let tot = ((height - stripe) as nat) * (width as nat);
        let cur = (width as nat) * rows;
        let rem = ((height - next_stripe) as nat) * (width as nat);
        assert(tot == cur + rem) by(nonlinear_arith)
            requires stripe < height, next_stripe == stripe + rows, next_stripe <= height,
                tot == ((height - stripe) as nat) * (width as nat),
                cur == (width as nat) * rows,
                rem == ((height - next_stripe) as nat) * (width as nat);
        assert(tot * 0x8000_0000nat == cur * 0x8000_0000nat + rem * 0x8000_0000nat) by(nonlinear_arith)
            requires tot == cur + rem;
        assert(4 * tot == 4 * cur + 4 * rem) by(nonlinear_arith)
            requires tot == cur + rem;
        assert(40 * tot == 40 * cur + 40 * rem) by(nonlinear_arith)
            requires tot == cur + rem;
        assert(((width - 0) as nat) * rows == cur) by(nonlinear_arith)
            requires cur == (width as nat) * rows;
        assert(4 * ((width - 0) as nat) * rows == 4 * cur) by(nonlinear_arith)
            requires cur == (width as nat) * rows;
        assert(40 * ((width - 0) as nat) * rows == 40 * cur) by(nonlinear_arith)
            requires cur == (width as nat) * rows;
        assert(4 * ((height - next_stripe) as nat) * (width as nat) == 4 * rem) by(nonlinear_arith)
            requires rem == ((height - next_stripe) as nat) * (width as nat);
        assert(40 * ((height - next_stripe) as nat) * (width as nat) == 40 * rem) by(nonlinear_arith)
            requires rem == ((height - next_stripe) as nat) * (width as nat);
        assert(4 * ((height - stripe) as nat) * (width as nat) == 4 * tot) by(nonlinear_arith)
            requires tot == ((height - stripe) as nat) * (width as nat);
        assert(40 * ((height - stripe) as nat) * (width as nat) == 40 * tot) by(nonlinear_arith)
            requires tot == ((height - stripe) as nat) * (width as nat);
        legacy_columns_total(f, 0, stripe as u16, rows, width, orientation, causal, kind, cap, stat_bound);
        let step = part1_legacy_columns(f, 0, stripe as u16, rows, width, orientation, causal, kind);
        legacy_stripes_total(step.1, next_stripe, width, height, orientation, causal, kind,
            cap + cur * 0x8000_0000nat, stat_bound + 4 * cur);
    }
}

pub(crate) open spec fn legacy_run_valid(
    s: Part1LegacySegmentRun,
    cap: nat,
    stat_bound: nat,
    total_passes: nat,
) -> bool {
    let d = s.decoder;
    let samples = (d.plane.width as nat) * (d.plane.height as nat);
    private_legacy_style_ok(d.style)
        && legacy_plane_valid(d.plane, cap)
        && d.next_pass <= d.maximum_passes
        && d.maximum_passes <= 91
        && total_passes == d.maximum_passes as nat
        && (d.next_pass < d.maximum_passes ==> {
            d.bitplane < 31
                && (d.maximum_passes as nat - d.next_pass as nat == 3 * (d.bitplane as nat) + (if d.next_pass % 3 == 0 { 1nat } else if d.next_pass % 3 == 1 { 3nat } else { 2nat }))
        })
        && match d.bitplane_state {
            None => d.next_pass == 0 || d.next_pass % 3 == 1,
            Some(st) => {
                st.width == d.plane.width
                    && st.height == d.plane.height
                    && st.bitplane == d.bitplane
                    && st.significant_before.len() == d.plane.coefficients.len()
                    && st.significance_visited.len() == d.plane.coefficients.len()
                    && (forall|i: int| 0 <= i < d.plane.coefficients.len() ==>
                        st.significant_before[i] ==> d.plane.coefficients[i].significant)
                    && !st.cleanup_complete
                    && if d.next_pass % 3 == 0 {
                        st.significance_propagation_complete == st.magnitude_refinement_complete
                    } else if d.next_pass % 3 == 1 {
                        !st.significance_propagation_complete && !st.magnitude_refinement_complete
                    } else {
                        st.significance_propagation_complete && !st.magnitude_refinement_complete
                    }
            }
        }
        && (s.symbols is Mq)
        && mq_sound(s.symbols->Mq_0)
        && s.symbols->Mq_0.maximum_work_units <= u64::MAX / 2
        && legacy_stats_bounded(s.statistics, stat_bound)
        && samples <= 4096
}

#[verifier::spinoff_prover]
proof fn legacy_segment_step_total(
    s: Part1LegacySegmentRun,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_run_valid(s, cap, stat_bound, s.decoder.maximum_passes as nat),
        s.decoder.next_pass < s.decoder.maximum_passes,
        ({
            let samples = (s.decoder.plane.width as nat) * (s.decoder.plane.height as nat);
            cap + samples * 0x8000_0000nat <= 0x0100_0000_0000_0000nat
                && stat_bound + 4 * samples <= u32::MAX
                && s.symbols->Mq_0.work_units + 40 * samples <= s.symbols->Mq_0.maximum_work_units
        }),
    ensures
        ({
            let samples = (s.decoder.plane.width as nat) * (s.decoder.plane.height as nat);
            let r = part1_legacy_segment_step(s);
            r.0.is_ok()
                && legacy_run_valid(r.1, cap + samples * 0x8000_0000nat, stat_bound + 4 * samples, s.decoder.maximum_passes as nat)
                && r.1.decoder.plane.width == s.decoder.plane.width
                && r.1.decoder.plane.height == s.decoder.plane.height
                && r.1.decoder.maximum_passes == s.decoder.maximum_passes
                && r.1.decoder.next_pass == s.decoder.next_pass + 1
                && r.1.decoder.decoded_segments == s.decoder.decoded_segments
                && r.1.decoder.decoded_bytes == s.decoder.decoded_bytes
                && r.1.decoder.style == s.decoder.style
                && r.1.symbols->Mq_0.maximum_work_units == s.symbols->Mq_0.maximum_work_units
                && r.1.symbols->Mq_0.work_units <= s.symbols->Mq_0.work_units + 40 * samples
        }),
{
    reveal(part1_legacy_segment_step);
    reveal(part1_legacy_decode_pass);
    let d = s.decoder;
    let samples = (d.plane.width as nat) * (d.plane.height as nat);
    assert(((d.plane.height - 0) as nat) * (d.plane.width as nat) == samples) by(nonlinear_arith)
        requires samples == (d.plane.width as nat) * (d.plane.height as nat);
    assert(4 * ((d.plane.height - 0) as nat) * (d.plane.width as nat) == 4 * samples) by(nonlinear_arith)
        requires samples == (d.plane.width as nat) * (d.plane.height as nat);
    assert(40 * ((d.plane.height - 0) as nat) * (d.plane.width as nat) == 40 * samples) by(nonlinear_arith)
        requires samples == (d.plane.width as nat) * (d.plane.height as nat);
    let plan = part1_legacy_plan(d.style, d.next_pass);
    assert(plan.coding_mode is Mq);
    assert(d.bitplane < 292);
    let ready = part1_legacy_ensure_bitplane(d);
    assert(ready.0.is_ok());
    let d1 = ready.1;
    let st = d1.bitplane_state.unwrap();
    let f0 = Part1LegacyFrame { plane: d1.plane, state: st, symbols: s.symbols, statistics: tier1_statistics_zero() };
    assert(legacy_frame_valid(f0, cap, 0)) by {
        assert(st.width == d1.plane.width && st.height == d1.plane.height);
        assert(st.significant_before.len() == d1.plane.coefficients.len());
        assert(st.significance_visited.len() == d1.plane.coefficients.len());
        assert forall|i: int| 0 <= i < d1.plane.coefficients.len() implies
            (st.significant_before[i] ==> d1.plane.coefficients[i].significant) by {
            if d.bitplane_state.is_none() {
                assert(st.significant_before[i] == d1.plane.coefficients[i].significant);
            }
        }
    }
    if plan.kind is Cleanup {
        legacy_stripes_total(f0, 0, d1.plane.width, d1.plane.height, d1.orientation, d1.style.vertical_causal_context, 2, cap, 0);
    } else if plan.kind is SignificancePropagation {
        legacy_stripes_total(f0, 0, d1.plane.width, d1.plane.height, d1.orientation, d1.style.vertical_causal_context, 0, cap, 0);
    } else {
        legacy_stripes_total(f0, 0, d1.plane.width, d1.plane.height, crate::tier1::SubbandOrientation::Ll, d1.style.vertical_causal_context, 1, cap, 0);
    }
    let dec = part1_legacy_decode_pass(d, s.symbols, plan.kind);
    assert(dec.0.is_ok());
    if plan.kind is Cleanup && d.next_pass + 1 < d.maximum_passes {
        assert(d.bitplane >= 1);
    }
}

#[verifier::spinoff_prover]
proof fn legacy_segment_run_total(
    s: Part1LegacySegmentRun,
    remaining: nat,
    cap: nat,
    stat_bound: nat,
)
    requires
        legacy_run_valid(s, cap, stat_bound, s.decoder.maximum_passes as nat),
        s.decoder.next_pass as nat + remaining <= s.decoder.maximum_passes as nat,
        ({
            let samples = (s.decoder.plane.width as nat) * (s.decoder.plane.height as nat);
            cap + remaining * samples * 0x8000_0000nat <= 0x0100_0000_0000_0000nat
                && stat_bound + remaining * (4 * samples) <= u32::MAX
                && s.symbols->Mq_0.work_units + remaining * (40 * samples) <= s.symbols->Mq_0.maximum_work_units
        }),
    ensures
        ({
            let r = part1_legacy_segment_run(s, remaining);
            r.0.is_ok()
                && (r.1.symbols is Mq)
                && r.1.decoder.decoded_segments == s.decoder.decoded_segments
                && r.1.decoder.decoded_bytes == s.decoder.decoded_bytes
                && r.1.decoder.style == s.decoder.style
        }),
    decreases remaining,
{
    if remaining > 0 {
        let samples = (s.decoder.plane.width as nat) * (s.decoder.plane.height as nat);
        assert(remaining * samples == samples + (remaining - 1) * samples) by(nonlinear_arith)
            requires remaining > 0;
        assert(remaining * (4 * samples) == 4 * samples + (remaining - 1) * (4 * samples)) by(nonlinear_arith)
            requires remaining > 0;
        assert(remaining * (40 * samples) == 40 * samples + (remaining - 1) * (40 * samples)) by(nonlinear_arith)
            requires remaining > 0;
        assert(remaining * samples * 0x8000_0000nat == samples * 0x8000_0000nat + (remaining - 1) * samples * 0x8000_0000nat) by(nonlinear_arith)
            requires remaining > 0;
        legacy_segment_step_total(s, cap, stat_bound);
        let step = part1_legacy_segment_step(s);
        legacy_segment_run_total(step.1, (remaining - 1) as nat, cap + samples * 0x8000_0000nat, stat_bound + 4 * samples);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn private_legacy_segment_total_no_ff(
    b: PrivateLegacyBlockSpec,
    zero_bitplanes: u16,
    input: Seq<u8>,
    count: u32,
    pass_limit: u32,
    byte_limit: u64,
    input_limit: u64,
    work_limit: u64,
)
    requires
        b.width > 0 && b.height > 0 && (b.width as nat) * (b.height as nat) <= 4096,
        b.significant_bitplanes > 0 && b.significant_bitplanes <= 31,
        zero_bitplanes < b.significant_bitplanes,
        private_legacy_style_ok(b.style),
        count > 0,
        count as nat <= 3 * ((b.significant_bitplanes - zero_bitplanes) as nat) - 2,
        count <= pass_limit,
        input.len() > 0 && input.len() <= u32::MAX,
        input.len() <= byte_limit && input.len() <= input_limit,
        private_legacy_no_invalid_ff_pair(input),
        40 * ((b.width as nat) * (b.height as nat)) * (count as nat) <= work_limit as nat,
        work_limit <= u64::MAX / 2,
    ensures
        part1_legacy_segment(
            private_legacy_block_zero_state(b, zero_bitplanes),
            input,
            count,
            pass_limit,
            byte_limit,
            input_limit,
            work_limit,
        ).0.is_ok(),
{
    let s = private_legacy_block_zero_state(b, zero_bitplanes);
    let samples = (b.width as nat) * (b.height as nat);
    reveal(part1_legacy_segment);
    reveal(part1_legacy_segment_admission);
    reveal(part1_legacy_segment_account);
    private_legacy_segment_passes_all(b.style, 0, count);
    assert(part1_legacy_segment_admission(s, input, count, pass_limit, byte_limit).is_ok());
    mq_initial_sound(input, input_limit, work_limit);
    let mq0 = part1_mq_initial(input, input_limit, work_limit).get_Ok_0();
    let ready = part1_legacy_segment_setup(s, mq0);
    assert(mq_sound(ready.1)) by {
        reveal(mq_sound);
        assert(forall|i: int| 0 <= i < 19 ==> ready.1.contexts[i].0 < 47);
    }
    let run0 = Part1LegacySegmentRun {
        decoder: ready.0,
        symbols: Part1LegacySymbols::Mq(ready.1),
        statistics: tier1_statistics_zero(),
    };
    assert(legacy_run_valid(run0, 0, 0, s.maximum_passes as nat)) by {
        assert(s.maximum_passes <= 91);
        assert(s.bitplane < 31);
        assert forall|i: int| 0 <= i < ready.0.plane.coefficients.len() implies
            legacy_coeff_small(#[trigger] ready.0.plane.coefficients[i], 0) by {
            assert(ready.0.plane.coefficients[i] == tier1_empty_coefficient());
        }
    }
    assert((count as nat) * (40 * samples) == 40 * samples * (count as nat)) by(nonlinear_arith);
    assert((count as nat) * samples * 0x8000_0000nat <= 0x0100_0000_0000_0000nat) by(nonlinear_arith)
        requires count <= 91, samples <= 4096;
    assert((count as nat) * (4 * samples) <= u32::MAX) by(nonlinear_arith)
        requires count <= 91, samples <= 4096;
    legacy_segment_run_total(run0, count as nat, 0, 0);
}

}
