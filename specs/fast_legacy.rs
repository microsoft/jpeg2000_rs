//! Formal verification specs and proof lemmas for the 4-row 64-bit packed Legacy Tier-1
//! + hybrid branchless CSEL/CLZ MQ decoder (`src/tier1/fast_legacy.rs`).
use super::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};
use vstd::arithmetic::power2::{lemma_pow2_pos, pow2};

verus! {

// ============================================================================
// Part 1: FastMq spec & equivalence lemmas to `Part1MqState`
// ============================================================================

pub(crate) open spec fn fast_mq_padded(padded: Seq<u8>, input: Seq<u8>) -> bool {
    padded.len() == input.len() + 2
        && (forall|i: int| 0 <= i < input.len() ==> padded[i] == input[i])
        && padded[input.len() as int] == 0xffu8
        && padded[input.len() as int + 1] == 0xffu8
}

pub(crate) open spec fn fast_mq_ctx_item_ok(st: u8, c: Part1MqContext) -> bool {
    c.0 < 47u8 && st == (((c.0 as u8) << 1u8) | if c.1 { 1u8 } else { 0u8 })
}

pub(crate) open spec fn fast_mq_ctx_match(ctx: Seq<u8>, contexts: Seq<Part1MqContext>) -> bool {
    ctx.len() == 32
        && contexts.len() == 19
        && (forall|i: int| 0 <= i < 19 ==> fast_mq_ctx_item_ok(#[trigger] ctx[i], contexts[i]))
        && ctx[18] == 92u8
}

pub(crate) open spec fn fast_mq_ctx_safe(ctx: Seq<u8>) -> bool {
    ctx.len() == 32
        && (forall|i: int| 0 <= i < 19 ==> #[trigger] ctx[i] < 94u8)
        && ctx[18] == 92u8
}

pub(crate) open spec fn fast_mq_table_entry(st: u8) -> u64
    recommends st < 94u8,
{
    let state = (st >> 1u8) as int;
    let mps = (st & 1u8) as u8;
    let p = part1_mq_probabilities()[state];
    let nmps = (((p.1 as u8) << 1u8) | mps) as u64;
    let nlps = (((p.2 as u8) << 1u8) | if p.3 { (mps ^ 1u8) as u8 } else { mps }) as u64;
    ((p.0 as u64) << 48u64) | (nlps << 8u64) | nmps
}

pub(crate) open spec fn fast_mq_valid(
    padded: Seq<u8>,
    pos: usize,
    a_hi: u32,
    c: u32,
    ct: u32,
    ctx: Seq<u8>,
    ov_mask: u32,
    s: Part1MqState,
) -> bool {
    fast_mq_padded(padded, s.input)
        && s.input.len() <= 0xffff_fffdu64 as nat
        && pos <= s.input.len()
        && a_hi >= 0x8000_0000u32
        && (a_hi & 0xffffu32) == 0u32
        && ct <= 8u32
        && fast_mq_ctx_safe(ctx)
        && (ov_mask == 0u32 ==> (
            pos == s.byte_index
            && a_hi == ((s.a as u32) << 16u32)
            && 0x8000u32 <= s.a && s.a <= 0xffffu32
            && c == s.c
            && ct == s.ct as u32
            && s.ct <= 8u8
            && fast_mq_ctx_match(ctx, s.contexts)
            && s.marker_padding_count <= s.work_units + 1
        ))
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_table_entry_fields(st: u8)
    requires
        st < 94u8,
    ensures
        ({
            let entry = fast_mq_table_entry(st);
            let state = (st >> 1u8) as int;
            let mps = (st & 1u8) != 0u8;
            let p = part1_mq_probabilities()[state];
            let qe_hi = (entry >> 32u64) as u32;
            let next_mps_st = (entry & 0xffu64) as u8;
            let next_lps_st = ((entry >> 8u64) & 0xffu64) as u8;
            state < 47
                && 1u16 <= p.0 && p.0 <= 0x5601u16
                && p.1 < 47u8 && p.2 < 47u8
                && qe_hi == ((p.0 as u32) << 16u32)
                && (qe_hi & 0xffffu32) == 0u32
                && 0x0001_0000u32 <= qe_hi && qe_hi <= 0x5601_0000u32
                && next_mps_st < 94u8
                && next_lps_st < 94u8
                && next_mps_st == (((p.1 as u8) << 1u8) | if mps { 1u8 } else { 0u8 })
                && next_lps_st == (((p.2 as u8) << 1u8) | if mps != p.3 { 1u8 } else { 0u8 })
                && ((st & 1u8) != 0u8) == mps
        }),
{
    let state = (st >> 1u8) as int;
    assert((st >> 1u8) < 47u8) by (bit_vector)
        requires st < 94u8;
    assert(part1_mq_probabilities().len() == 47);
    let p = part1_mq_probabilities()[state];
    assert(1u16 <= p.0 && p.0 <= 0x5601u16 && p.1 < 47u8 && p.2 < 47u8) by {
        assert(state == 0 || state == 1 || state == 2 || state == 3 || state == 4
            || state == 5 || state == 6 || state == 7 || state == 8 || state == 9
            || state == 10 || state == 11 || state == 12 || state == 13 || state == 14
            || state == 15 || state == 16 || state == 17 || state == 18 || state == 19
            || state == 20 || state == 21 || state == 22 || state == 23 || state == 24
            || state == 25 || state == 26 || state == 27 || state == 28 || state == 29
            || state == 30 || state == 31 || state == 32 || state == 33 || state == 34
            || state == 35 || state == 36 || state == 37 || state == 38 || state == 39
            || state == 40 || state == 41 || state == 42 || state == 43 || state == 44
            || state == 45 || state == 46);
    }
    let p0 = p.0;
    let p1 = p.1;
    let p2 = p.2;
    let p3 = p.3;
    let mps_u8 = (st & 1u8) as u8;
    let mps = mps_u8 != 0u8;
    let nmps: u8 = ((p1 << 1u8) | mps_u8);
    let nlps: u8 = ((p2 << 1u8) | if p3 { (mps_u8 ^ 1u8) as u8 } else { mps_u8 });
    let entry: u64 = fast_mq_table_entry(st);
    assert(entry == (((p0 as u64) << 48u64) | ((nlps as u64) << 8u64) | (nmps as u64)));
    assert(
        nmps < 94u8 && nlps < 94u8
        && ((entry >> 32u64) as u32) == ((p0 as u32) << 16u32)
        && ((((entry >> 32u64) as u32) & 0xffffu32) == 0u32)
        && 0x0001_0000u32 <= ((entry >> 32u64) as u32)
        && ((entry >> 32u64) as u32) <= 0x5601_0000u32
        && ((entry & 0xffu64) as u8) == nmps
        && (((entry >> 8u64) & 0xffu64) as u8) == nlps
        && nmps == ((p1 << 1u8) | if mps { 1u8 } else { 0u8 })
        && nlps == ((p2 << 1u8) | if mps != p3 { 1u8 } else { 0u8 })
        && (if p3 { (mps_u8 ^ 1u8) as u8 } else { mps_u8 }) == (if mps != p3 { 1u8 } else { 0u8 })
    ) by (bit_vector)
        requires
            1u16 <= p0, p0 <= 0x5601u16, p1 < 47u8, p2 < 47u8,
            mps_u8 == (st & 1u8),
            mps == (mps_u8 != 0u8),
            nmps == ((p1 << 1u8) | mps_u8),
            nlps == ((p2 << 1u8) | if p3 { (mps_u8 ^ 1u8) as u8 } else { mps_u8 }),
            entry == ((p0 as u64) << 48u64) | ((nlps as u64) << 8u64) | (nmps as u64);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_padded_bytes(padded: Seq<u8>, s: Part1MqState)
    requires
        fast_mq_padded(padded, s.input),
        s.byte_index <= s.input.len(),
        s.input.len() <= 0xffff_fffdu64 as nat,
    ensures
        (s.byte_index as int) + 1 < padded.len(),
        padded[s.byte_index as int] == part1_mq_current(s),
        padded[s.byte_index as int + 1] == part1_mq_next(s),
{
    if s.byte_index < s.input.len() {
        assert(padded[s.byte_index as int] == s.input[s.byte_index as int]);
        if s.byte_index + 1 < s.input.len() {
            assert(padded[s.byte_index as int + 1] == s.input[s.byte_index as int + 1]);
        } else {
            assert(s.byte_index + 1 == s.input.len());
            assert(padded[s.byte_index as int + 1] == 0xffu8);
        }
    } else {
        assert(s.byte_index == s.input.len());
        assert(padded[s.byte_index as int] == 0xffu8);
        assert(padded[s.byte_index as int + 1] == 0xffu8);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_byte_in_equiv(
    padded: Seq<u8>,
    s: Part1MqState,
    pos_after: usize,
    c_after: u32,
    ct_after: u32,
    ov: bool,
)
    requires
        fast_mq_padded(padded, s.input),
        s.byte_index <= s.input.len(),
        s.input.len() <= 0xffff_fffdu64 as nat,
        s.marker_padding_count < (u64::MAX),
        ({
            let cur = padded[s.byte_index as int];
            let nxt = padded[s.byte_index as int + 1];
            if cur == 0xffu8 {
                if nxt > 0x8fu8 {
                    pos_after == s.byte_index
                    && c_after == s.c.wrapping_add(0xff00u32)
                    && ov == (s.c as nat + 0xff00nat > u32::MAX)
                    && ct_after == 8u32
                } else {
                    pos_after == (s.byte_index + 1) as usize
                    && c_after == s.c.wrapping_add((nxt as u32) << 9u32)
                    && ov == (s.c as nat + ((nxt as u32) << 9u32) as nat > u32::MAX)
                    && ct_after == 7u32
                }
            } else {
                pos_after == (s.byte_index + 1) as usize
                && c_after == s.c.wrapping_add((nxt as u32) << 8u32)
                && ov == (s.c as nat + ((nxt as u32) << 8u32) as nat > u32::MAX)
                && ct_after == 8u32
            }
        }),
    ensures
        pos_after <= s.input.len(),
        ct_after == 7u32 || ct_after == 8u32,
        !ov ==> ({
            let r = part1_mq_byte_in(s);
            r.0 == Ok::<(), crate::DecodeError>(())
            && r.1.input == s.input
            && r.1.byte_index == pos_after
            && r.1.a == s.a
            && r.1.c == c_after
            && r.1.ct == ct_after as u8
            && r.1.contexts == s.contexts
            && r.1.work_units == s.work_units
            && r.1.maximum_work_units == s.maximum_work_units
            && r.1.marker_padding_count <= s.marker_padding_count + 1
        }),
{
    fast_mq_padded_bytes(padded, s);
    let cur = part1_mq_current(s);
    let nxt = part1_mq_next(s);
    if s.byte_index == s.input.len() {
        assert(cur == 0xffu8 && nxt == 0xffu8);
        assert(nxt > 0x8fu8);
        assert(pos_after == s.byte_index);
    } else {
        assert(s.byte_index + 1 <= s.input.len());
    }
    if !ov {
        let addend = part1_mq_byte_addend(cur, nxt);
        assert(s.c as nat + addend as nat <= u32::MAX);
        assert(c_after == (s.c + addend) as u32);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_shift_bits_split(c: u32, k: u32)
    requires
        1u32 <= k && k <= 15u32,
        ((c as u64) >> ((32u32 - k) as u64)) == 0u64,
    ensures
        c <= 0x7fff_ffffu32,
        (c * 2) as u32 == (c << 1u32),
        ((c << 1u32) << ((k - 1u32) as u32)) == (c << k),
        (((c << 1u32) as u64) >> ((32u32 - (k - 1u32)) as u64)) == 0u64,
{
    assert(
        c <= 0x7fff_ffffu32
        && ((c << 1u32) == ((c * 2u32) as u32))
        && (((c << 1u32) << ((k - 1u32) as u32)) == (c << k))
        && ((((c << 1u32) as u64) >> ((32u32 - (k - 1u32)) as u64)) == 0u64)
    ) by (bit_vector)
        requires 1u32 <= k, k <= 15u32, ((c as u64) >> ((32u32 - k) as u64)) == 0u64;
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_a_shift_step(a: u32, k: u32)
    requires
        1u32 <= k && k <= 15u32,
        1u32 <= a && a < 0x8000u32,
        ((a << 16u32) << k) >= 0x8000_0000u32,
        ((a << 16u32) >> ((32u32 - k) as u32)) == 0u32,
    ensures
        (a * 2) as u32 == (a << 1u32),
        (a << 1u32) <= 0xffffu32,
        ((a << 1u32) << ((k - 1u32) as u32)) == (a << k),
        (a << k) >= 0x8000u32 && (a << k) <= 0xffffu32,
        ((a << k) << 16u32) == ((a << 16u32) << k),
        if k == 1u32 {
            (a << 1u32) >= 0x8000u32
            && (((a << 1u32) << 16u32) << 0u32) >= 0x8000_0000u32
        } else {
            1u32 <= (a << 1u32) && (a << 1u32) < 0x8000u32
            && (((a << 1u32) << 16u32) << ((k - 1u32) as u32)) >= 0x8000_0000u32
            && (((a << 1u32) << 16u32) >> ((32u32 - (k - 1u32)) as u32)) == 0u32
        },
{
    let k1: u32 = (k - 1u32) as u32;
    let tc: u32 = (32u32 - k) as u32;
    assert(
        (a * 2u32) == (a << 1u32)
        && (a << 1u32) <= 0xffffu32
        && ((a << 1u32) << k1) == (a << k)
        && (a << k) >= 0x8000u32 && (a << k) <= 0xffffu32
        && ((a << k) << 16u32) == ((a << 16u32) << k)
        && (k == 1u32 ==> ((a << 1u32) >= 0x8000u32 && (((a << 1u32) << 16u32) << 0u32) >= 0x8000_0000u32))
    ) by (bit_vector)
        requires
            1u32 <= k, k <= 15u32, k1 == (k - 1u32), tc == (32u32 - k),
            1u32 <= a, a < 0x8000u32,
            ((a << 16u32) << k) >= 0x8000_0000u32,
            ((a << 16u32) >> tc) == 0u32;
    if k > 1u32 {
        let tc1: u32 = (32u32 - k1) as u32;
        assert(
            1u32 <= (a << 1u32) && (a << 1u32) < 0x8000u32
            && (((a << 1u32) << 16u32) << k1) >= 0x8000_0000u32
            && (((a << 1u32) << 16u32) >> tc1) == 0u32
        ) by (bit_vector)
            requires
                2u32 <= k, k <= 15u32, k1 == (k - 1u32), tc == (32u32 - k), tc1 == (32u32 - k1),
                1u32 <= a, a < 0x8000u32,
                ((a << 16u32) << k) >= 0x8000_0000u32,
                ((a << 16u32) >> tc) == 0u32;
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_leading_zeros_shift(a: u32)
    requires
        1u32 <= a && a <= 0xffffu32,
    ensures
        ({
            let a_hi = a << 16u32;
            let shift = vstd::std_specs::bits::u32_leading_zeros(a_hi);
            shift <= 15u32
            && (shift == 0u32) == (a >= 0x8000u32)
            && (a_hi << shift) >= 0x8000_0000u32
            && (((a_hi << shift) & 0xffffu32) == 0u32)
            && (a << shift) >= 0x8000u32
            && (a << shift) <= 0xffffu32
            && ((a << shift) << 16u32) == (a_hi << shift)
            && (shift > 0u32 ==> (a_hi >> ((32u32 - shift) as u32)) == 0u32)
        }),
{
    let a_hi = a << 16u32;
    vstd::std_specs::bits::axiom_u32_leading_zeros(a_hi);
    let shift = vstd::std_specs::bits::u32_leading_zeros(a_hi);
    assert(a_hi >= 0x0001_0000u32 && (a_hi & 0xffffu32) == 0u32) by (bit_vector)
        requires 1u32 <= a, a <= 0xffffu32, a_hi == (a << 16u32);
    assert(shift < 32u32);
    let bit_pos: u32 = (31u32 - shift) as u32;
    let top_clear_shift: u32 = (32u32 - shift) as u32;
    assert(((a_hi >> bit_pos) & 1u32) != 0u32);
    assert((a_hi >> top_clear_shift) == 0u32);
    assert(
        shift <= 15u32
        && (shift == 0u32) == (a >= 0x8000u32)
        && (a_hi << shift) >= 0x8000_0000u32
        && (((a_hi << shift) & 0xffffu32) == 0u32)
        && (a << shift) >= 0x8000u32
        && (a << shift) <= 0xffffu32
        && ((a << shift) << 16u32) == (a_hi << shift)
    ) by (bit_vector)
        requires
            1u32 <= a, a <= 0xffffu32, a_hi == (a << 16u32),
            shift < 32u32,
            bit_pos == (31u32 - shift),
            top_clear_shift == (32u32 - shift),
            ((a_hi >> bit_pos) & 1u32) != 0u32,
            (a_hi >> top_clear_shift) == 0u32;
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_renorm_chunk(
    s: Part1MqState,
    k: u32,
    total_rem: u32,
    budget: nat,
)
    requires
        k <= s.ct as u32,
        k <= total_rem,
        total_rem <= 15u32,
        total_rem <= budget,
        (s.work_units as nat + total_rem as nat) <= s.maximum_work_units as nat,
        (s.work_units as nat + total_rem as nat) < u64::MAX,
        1u32 <= s.a && s.a <= 0xffffu32,
        ((s.a << 16u32) << total_rem) >= 0x8000_0000u32,
        total_rem > 0u32 ==> ((s.a << 16u32) >> ((32u32 - total_rem) as u32)) == 0u32,
        total_rem == 0u32 ==> s.a >= 0x8000u32,
        k > 0u32 ==> ((s.c as u64) >> ((32u32 - k) as u64)) == 0u64,
    ensures
        ({
            let next = Part1MqState {
                a: s.a << k,
                c: s.c << k,
                ct: (s.ct as u32 - k) as u8,
                work_units: (s.work_units + k as u64) as u64,
                ..s
            };
            part1_mq_renormalize(s, budget) == part1_mq_renormalize(next, (budget - k) as nat)
            && 1u32 <= next.a && next.a <= 0xffffu32
            && ((next.a << 16u32) << ((total_rem - k) as u32)) >= 0x8000_0000u32
            && (total_rem > k ==> ((next.a << 16u32) >> ((32u32 - (total_rem - k)) as u32)) == 0u32)
            && (total_rem == k ==> next.a >= 0x8000u32)
        }),
    decreases k,
{
    if k == 0u32 {
        let sa = s.a;
        let sc = s.c;
        assert((sa << 0u32) == sa && (sc << 0u32) == sc) by (bit_vector);
        assert(Part1MqState {
            a: s.a << 0u32,
            c: s.c << 0u32,
            ct: (s.ct as u32 - 0u32) as u8,
            work_units: (s.work_units + 0u64) as u64,
            ..s
        } == s);
    } else {
        assert(total_rem >= 1u32);
        let sa = s.a;
        let sc = s.c;
        let tc: u32 = (32u32 - total_rem) as u32;
        assert(sa < 0x8000u32) by (bit_vector)
            requires
                1u32 <= sa, sa <= 0xffffu32,
                1u32 <= total_rem, total_rem <= 15u32, tc == (32u32 - total_rem),
                ((sa << 16u32) >> tc) == 0u32;
        fast_mq_a_shift_step(s.a, total_rem);
        fast_mq_shift_bits_split(s.c, k);
        let mid = Part1MqState {
            a: s.a << 1u32,
            c: s.c << 1u32,
            ct: (s.ct - 1u8) as u8,
            work_units: (s.work_units + 1u64) as u64,
            ..s
        };
        assert(part1_mq_renorm_step(s) == (Ok::<(), crate::DecodeError>(()), mid)) by {
            assert(s.ct >= 1u8);
            assert(s.a <= u32::MAX / 2);
            assert(s.c <= u32::MAX / 2);
            assert((s.a * 2) as u32 == (s.a << 1u32));
            assert((s.c * 2) as u32 == (s.c << 1u32));
        }
        reveal_with_fuel(part1_mq_renormalize, 2);
        assert(part1_mq_renormalize(s, budget) == part1_mq_renormalize(mid, (budget - 1) as nat));
        fast_mq_renorm_chunk(mid, (k - 1u32) as u32, (total_rem - 1u32) as u32, (budget - 1) as nat);
        assert(((sa << 1u32) << ((k - 1u32) as u32)) == (sa << k)) by (bit_vector)
            requires 1u32 <= k, k <= 15u32;
        assert(((sc << 1u32) << ((k - 1u32) as u32)) == (sc << k)) by (bit_vector)
            requires 1u32 <= k, k <= 15u32;
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_renorm_done(s: Part1MqState, budget: nat)
    requires
        s.a >= 0x8000u32,
    ensures
        part1_mq_renormalize(s, budget) == (Ok::<(), crate::DecodeError>(()), s),
{
    reveal_with_fuel(part1_mq_renormalize, 1);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_renorm_byte_in_step(s: Part1MqState, budget: nat)
    requires
        s.ct == 0u8,
        s.a < 0x8000u32,
        budget >= 1,
        part1_mq_byte_in(s).0 == Ok::<(), crate::DecodeError>(()),
        part1_mq_byte_in(s).1.ct > 0u8,
    ensures
        part1_mq_renormalize(s, budget) == part1_mq_renormalize(part1_mq_byte_in(s).1, budget),
{
    reveal_with_fuel(part1_mq_renormalize, 2);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_decode_pre_renorm(
    s: Part1MqState,
    cx: usize,
    st: u8,
    entry: u64,
)
    requires
        cx < 19,
        s.contexts.len() == 19,
        s.work_units < s.maximum_work_units,
        s.work_units < (u64::MAX),
        0x8000u32 <= s.a && s.a <= 0xffffu32,
        st < 94u8,
        cx == 18 ==> st == 92u8,
        s.contexts[cx as int].0 < 47u8,
        st == (((s.contexts[cx as int].0 as u8) << 1u8) | if s.contexts[cx as int].1 { 1u8 } else { 0u8 }),
        entry == fast_mq_table_entry(st),
    ensures
        ({
            let a_hi = s.a << 16u32;
            let qe_hi = (entry >> 32u64) as u32;
            let a_new = a_hi.wrapping_sub(qe_hi);
            let c_lt_qe = s.c < qe_hi;
            let c_next = if c_lt_qe { s.c } else { s.c.wrapping_sub(qe_hi) };
            let a_lt_qe = a_new < qe_hi;
            let no_renorm = !c_lt_qe && (a_new as i32) < 0i32;
            let is_lps = c_lt_qe != a_lt_qe;
            let a_ren = if c_lt_qe { qe_hi } else { a_new };
            let next_st = if no_renorm { st } else if is_lps { ((entry >> 8u64) & 0xffu64) as u8 } else { (entry & 0xffu64) as u8 };
            let decision = (((st & 1u8) ^ if is_lps { 1u8 } else { 0u8 }) != 0u8);
            let a_ren_u16 = a_ren >> 16u32;
            let pre_state = Part1MqState {
                a: a_ren_u16,
                c: c_next,
                contexts: s.contexts.update(cx as int, ((next_st >> 1u8) as u8, (next_st & 1u8) != 0u8)),
                work_units: (s.work_units + 1u64) as u64,
                ..s
            };
            1u32 <= a_ren_u16 && a_ren_u16 <= 0xffffu32
            && (a_ren_u16 << 16u32) == a_ren
            && (no_renorm ==> (
                a_ren_u16 >= 0x8000u32
                && !is_lps
                && pre_state.contexts == s.contexts
                && part1_mq_decode(s, cx) == (Ok::<bool, crate::DecodeError>(decision), pre_state)
            ))
            && (!no_renorm ==> (
                a_ren_u16 < 0x8000u32
                && ({
                    let ren = part1_mq_renormalize(pre_state, 16);
                    part1_mq_decode(s, cx) == (match ren.0 {
                        Err(e) => Err(e),
                        Ok(()) => Ok(decision),
                    }, ren.1)
                })
            ))
            && next_st < 94u8
            && (cx == 18 ==> next_st == st && a_ren_u16 >= 0x29ffu32)
        }),
{
    fast_mq_table_entry_fields(st);
    let c_ctx = s.contexts[cx as int];
    let c0 = c_ctx.0;
    let c1 = c_ctx.1;
    assert((st >> 1u8) == c0 && ((st & 1u8) != 0u8) == c1) by (bit_vector)
        requires c0 < 47u8, st == ((c0 << 1u8) | if c1 { 1u8 } else { 0u8 });
    let p = part1_mq_probabilities()[c0 as int];
    let p0 = p.0;
    let sa = s.a;
    let sc = s.c;
    let a_hi = sa << 16u32;
    let qe_hi = (entry >> 32u64) as u32;
    let a_new = a_hi.wrapping_sub(qe_hi);
    let a_sub = (sa - p0 as u32) as u32;
    let c_lt_qe = sc < qe_hi;
    let a_lt_qe = a_new < qe_hi;
    let no_renorm = !c_lt_qe && (a_new as i32) < 0i32;
    assert(
        a_hi >= 0x8000_0000u32
        && qe_hi == ((p0 as u32) << 16u32)
        && a_new == (a_sub << 16u32)
        && (c_lt_qe == ((sc >> 16u32) < (p0 as u32)))
        && (a_lt_qe == (a_sub < (p0 as u32)))
        && (((a_new as i32) < 0i32) == (a_sub >= 0x8000u32))
        && (((a_new as i32) < 0i32) == ((a_sub & 0x8000u32) != 0u32))
        && (!c_lt_qe ==> (
            (p0 as u64) * 65536u64 <= (sc as u64)
            && sc.wrapping_sub(qe_hi) == (((sc as u64) - (p0 as u64) * 65536u64) as u32)
        ))
        && (no_renorm ==> !a_lt_qe)
        && (1u32 <= a_sub && a_sub <= 0xffffu32)
        && (1u32 <= (p0 as u32) && (p0 as u32) <= 0x5601u32)
        && ((a_sub << 16u32) >> 16u32 == a_sub)
        && ((qe_hi >> 16u32) == (p0 as u32))
        && (p0 == 0x5601u16 ==> a_sub >= 0x29ffu32)
    ) by (bit_vector)
        requires
            0x8000u32 <= sa, sa <= 0xffffu32,
            1u16 <= p0, p0 <= 0x5601u16,
            a_hi == (sa << 16u32),
            qe_hi == ((p0 as u32) << 16u32),
            a_new == a_hi.wrapping_sub(qe_hi),
            a_sub == ((sa - (p0 as u32)) as u32),
            c_lt_qe == (sc < qe_hi),
            a_lt_qe == (a_new < qe_hi),
            no_renorm == (!c_lt_qe && (a_new as i32) < 0i32);

    let is_lps = c_lt_qe != a_lt_qe;
    let next_st = if no_renorm {
        st
    } else if is_lps {
        ((entry >> 8u64) & 0xffu64) as u8
    } else {
        (entry & 0xffu64) as u8
    };
    let decision = (((st & 1u8) ^ if is_lps { 1u8 } else { 0u8 }) != 0u8);
    assert(decision == (c1 != is_lps)) by (bit_vector)
        requires ((st & 1u8) != 0u8) == c1,
            decision == (((st & 1u8) ^ if is_lps { 1u8 } else { 0u8 }) != 0u8);
    if no_renorm {
        assert(s.contexts.update(cx as int, (c0, c1)) =~= s.contexts);
        assert(((next_st >> 1u8) as u8, (next_st & 1u8) != 0u8) == c_ctx);
    } else {
        let tgt_state = if is_lps { p.2 } else { p.1 };
        let tgt_mps = if is_lps { c1 != p.3 } else { c1 };
        assert(((next_st >> 1u8) as u8) == tgt_state && ((next_st & 1u8) != 0u8) == tgt_mps) by (bit_vector)
            requires
                tgt_state < 47u8,
                next_st == ((tgt_state << 1u8) | if tgt_mps { 1u8 } else { 0u8 });
    }
    if cx == 18 && st == 92u8 {
        assert(c0 == 46u8 && !c1) by (bit_vector)
            requires st == 92u8, c0 < 47u8, st == ((c0 << 1u8) | if c1 { 1u8 } else { 0u8 });
        assert(p == (0x5601u16, 46u8, 46u8, false));
        assert(next_st == 92u8);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mq_uniform_shift_bound(a: u32)
    requires
        0x29ffu32 <= a && a <= 0xffffu32,
    ensures
        vstd::std_specs::bits::u32_leading_zeros(a << 16u32) <= 2u32,
{
    let a_hi = a << 16u32;
    vstd::std_specs::bits::axiom_u32_leading_zeros(a_hi);
    let shift = vstd::std_specs::bits::u32_leading_zeros(a_hi);
    assert(a_hi >= 0x29ff_0000u32) by (bit_vector)
        requires 0x29ffu32 <= a, a <= 0xffffu32, a_hi == (a << 16u32);
    assert(shift < 32u32);
    let top_clear: u32 = (32u32 - shift) as u32;
    assert((a_hi >> top_clear) == 0u32);
    assert(shift <= 2u32) by (bit_vector)
        requires
            a_hi >= 0x29ff_0000u32,
            shift < 32u32,
            top_clear == (32u32 - shift),
            (a_hi >> top_clear) == 0u32;
}

// ============================================================================
// Part 2: 64-bit Packed 4-Row Column Flags & Shifted Magnitude Specs
// ============================================================================

pub(crate) open spec fn fast_flag_idx(fw: int, x: int, s: int) -> int {
    (s + 1) * fw + (x + 1)
}

pub(crate) open spec fn fast_sig_bit(f: u64, r: int) -> bool {
    (f & (1u64 << (r as u64))) != 0u64
}

pub(crate) open spec fn fast_vis_bit(f: u64, r: int) -> bool {
    (f & (1u64 << ((4 + r) as u64))) != 0u64
}

pub(crate) open spec fn fast_ref_bit(f: u64, r: int) -> bool {
    (f & (1u64 << ((8 + r) as u64))) != 0u64
}

pub(crate) open spec fn fast_sign_bit(f: u64, r: int) -> bool {
    (f & (1u64 << ((12 + r) as u64))) != 0u64
}

pub(crate) open spec fn fast_zc_mask(f: u64, r: int) -> u8 {
    ((f >> ((16 + 8 * r) as u64)) & 0xffu64) as u8
}

pub(crate) open spec fn fast_cell_mag_ok(m: u32, c: Tier1RawCoefficient) -> bool {
    if !c.significant {
        c == tier1_empty_coefficient()
    } else {
        c.limbs.len() == 6
            && c.limbs[1] == 0u64 && c.limbs[2] == 0u64 && c.limbs[3] == 0u64
            && c.limbs[4] == 0u64 && c.limbs[5] == 0u64
            && c.legacy_bitplane.is_some()
            && ({
                let lbp = c.legacy_bitplane.get_Some_0();
                lbp < 31u16
                    && c.limbs[0] < 0x8000_0000u64
                    && c.limbs[0] != 0u64
                    && (c.limbs[0] & (((1u64 << (lbp as u64)) - 1u64) as u64)) == 0u64
                    && (m as u64) == ((c.limbs[0] << 1u64) | (1u64 << (lbp as u64)))
            })
    }
}

pub(crate) open spec fn fast_flags_shape(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
) -> bool {
    let sh = (h + 3) / 4;
    let fw = w + 2;
    let fh = sh + 2;
    0 < w && w <= 4096 && 0 < h && h <= 4096 && w * h <= 4096
        && flags.len() >= fw * fh
        && mag.len() >= w * h
        && (forall|i: int| 0 <= i < (fw * fh) as int ==> (#[trigger] flags[i] >> 48u64) == 0u64)
        && (forall|px: int, ps: int| 0 <= px < fw && 0 <= ps < fh
            && (px == 0 || px == w + 1 || ps == 0 || ps == sh + 1)
            ==> (#[trigger] flags[ps * (fw as int) + px] & 0xffffu64) == 0u64)
        && (forall|x: int, s: int| 0 <= x < w && 0 <= s < sh
            ==> {
                let f = #[trigger] flags[fast_flag_idx(fw, x, s)];
                forall|r: int| 0 <= r < 4 && 4 * s + r >= h ==>
                    !fast_sig_bit(f, r) && !fast_vis_bit(f, r) && !fast_ref_bit(f, r) && !fast_sign_bit(f, r)
            })
}

pub(crate) open spec fn fast_flags_match_plane(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: Tier1RawPlane,
) -> bool {
    let fw = w + 2;
    fast_flags_shape(w, h, flags, mag)
        && plane.width == w as u16
        && plane.height == h as u16
        && plane.coefficients.len() == w * h
        && (forall|x: int, y: int| 0 <= x < w && 0 <= y < h ==> {
            let s = y / 4;
            let r = y % 4;
            let f = flags[fast_flag_idx(fw, x, s)];
            let c = #[trigger] plane.coefficients[y * (w as int) + x];
            fast_sig_bit(f, r) == c.significant
                && fast_ref_bit(f, r) == c.refined
                && fast_sign_bit(f, r) == (c.significant && c.negative)
                && fast_cell_mag_ok(mag[y * (w as int) + x], c)
                && (forall|d: u32| d < 8u32 ==>
                    (((fast_zc_mask(f, r) >> (d as u8)) & 1u8) != 0u8)
                    == match #[trigger] compact_neighbor_index(w, h, x, y, d) {
                        None => false,
                        Some(j) => plane.coefficients[j].significant,
                    })
        })
}

pub(crate) open spec fn fast_vis_all_zero(w: usize, h: usize, flags: Seq<u64>) -> bool {
    let sh = (h + 3) / 4;
    let fw = w + 2;
    forall|x: int, s: int| 0 <= x < w && 0 <= s < sh ==>
        (#[trigger] flags[fast_flag_idx(fw, x, s)] & 0xf0u64) == 0u64
}

pub(crate) open spec fn fast_vis_match_state(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    plane: Tier1RawPlane,
    state: Part1LegacyBitplane,
) -> bool {
    let fw = w + 2;
    state.width == w as u16
        && state.height == h as u16
        && state.significant_before.len() == w * h
        && state.significance_visited.len() == w * h
        && (forall|x: int, y: int| 0 <= x < w && 0 <= y < h ==> {
            let f = flags[fast_flag_idx(fw, x, y / 4)];
            let r = y % 4;
            fast_vis_bit(f, r) == #[trigger] state.significance_visited[y * (w as int) + x]
                && state.significant_before[y * (w as int) + x] == (plane.coefficients[y * (w as int) + x].significant && !state.significance_visited[y * (w as int) + x])
        })
}

pub(crate) open spec fn fast_vis_match_cleanup(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    state: Part1LegacyBitplane,
    cur_s: int,
    cur_x: int,
) -> bool {
    let fw = w + 2;
    state.width == w as u16
        && state.height == h as u16
        && state.significant_before.len() == w * h
        && state.significance_visited.len() == w * h
        && (forall|x: int, y: int| 0 <= x < w && 0 <= y < h ==> {
            let s = y / 4;
            let r = y % 4;
            let f = flags[fast_flag_idx(fw, x, s)];
            if s < cur_s || (s == cur_s && x < cur_x) {
                !fast_vis_bit(f, r)
            } else {
                fast_vis_bit(f, r) == #[trigger] state.significance_visited[y * (w as int) + x]
            }
        })
}

pub(crate) open spec fn fast_lbp_exact(plane: Tier1RawPlane, bp: u16) -> bool {
    forall|i: int| 0 <= i < plane.coefficients.len() && (#[trigger] plane.coefficients[i]).significant
        ==> plane.coefficients[i].legacy_bitplane == Some(bp)
}

pub(crate) open spec fn fast_lbp_sigprop(plane: Tier1RawPlane, state: Part1LegacyBitplane) -> bool {
    forall|i: int| 0 <= i < plane.coefficients.len() && (#[trigger] plane.coefficients[i]).significant
        ==> plane.coefficients[i].legacy_bitplane == Some(
            if state.significant_before[i] { (state.bitplane + 1) as u16 } else { state.bitplane }
        )
}

pub(crate) open spec fn fast_lbp_magref(
    w: usize,
    h: usize,
    plane: Tier1RawPlane,
    state: Part1LegacyBitplane,
    stripe: usize,
    rows: usize,
    cur_x: usize,
    cur_row: usize,
) -> bool {
    forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
        && (#[trigger] plane.coefficients[ty * (w as int) + tx]).significant
        ==> plane.coefficients[ty * (w as int) + tx].legacy_bitplane == Some(
            if state.significant_before[ty * (w as int) + tx]
                && !compact_processed(stripe, rows, cur_x, cur_row, tx, ty)
            {
                (state.bitplane + 1) as u16
            } else {
                state.bitplane
            }
        )
}

// Pass-0 non-causal invariant: every column after (cur_s, cur_x), and rows > cur_r in (cur_s, cur_x), is insignificant.
pub(crate) open spec fn fast_pass0_suffix_empty(
    w: usize,
    h: usize,
    plane: Tier1RawPlane,
    cur_s: int,
    cur_x: int,
    cur_r: int,
) -> bool {
    forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h ==> {
        let ts = ty / 4;
        let tr = ty % 4;
        (ts > cur_s || (ts == cur_s && tx > cur_x) || (ts == cur_s && tx == cur_x && tr >= cur_r))
            ==> !(#[trigger] plane.coefficients[ty * (w as int) + tx]).significant
    }
}

// ============================================================================
// Part 3: Constant ZC Masks & Neighbor/Mark/Refine/Export Proofs
// ============================================================================

pub(crate) open spec fn fast_self_zc(r: int) -> u64 {
    if r == 0 { 0x0000_0000_0200_0000u64 }
    else if r == 1 { 0x0000_0002_0040_0000u64 }
    else if r == 2 { 0x0000_0200_4000_0000u64 }
    else { 0x0000_0040_0000_0000u64 }
}

pub(crate) open spec fn fast_left_zc(r: int) -> u64 {
    if r == 0 { 0x0000_0000_0410_0000u64 }
    else if r == 1 { 0x0000_0004_1080_0000u64 }
    else if r == 2 { 0x0000_0410_8000_0000u64 }
    else { 0x0000_1080_0000_0000u64 }
}

pub(crate) open spec fn fast_right_zc(r: int) -> u64 {
    if r == 0 { 0x0000_0000_0108_0000u64 }
    else if r == 1 { 0x0000_0001_0820_0000u64 }
    else if r == 2 { 0x0000_0108_2000_0000u64 }
    else { 0x0000_0820_0000_0000u64 }
}

pub(crate) open spec fn fast_grid_bounds(w: usize, h: usize) -> bool {
    0 < w && w <= 4096 && 0 < h && h <= 4096 && w * h <= 4096
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_idx_bounds(w: usize, h: usize, x: usize, s: usize)
    requires
        fast_grid_bounds(w, h),
        x < w,
        s < (h + 3) / 4,
    ensures
        ({
            let sh = (h + 3) / 4;
            let fw = w + 2;
            let fh = sh + 2;
            let idx = (s + 1) * fw + (x + 1);
            fw < idx && idx + fw + 1 < fw * fh
                && fw * fh <= 16384
        }),
{
    let sh = (h + 3) / 4;
    let fw = w + 2;
    let fh = sh + 2;
    let idx = (s + 1) * fw + (x + 1);
    assert(s + 2 <= sh + 1);
    assert(x + 2 < fw);
    assert((s + 2) * fw + (x + 2) < (sh + 1) * fw + fw) by (nonlinear_arith)
        requires s + 2 <= sh + 1, x + 2 < fw, fw > 0;
    assert((sh + 1) * fw + fw == fh * fw) by (nonlinear_arith)
        requires fh == sh + 2;
    assert(idx + fw + 1 == (s + 2) * fw + (x + 2)) by (nonlinear_arith)
        requires idx == (s + 1) * fw + (x + 1);
    assert(idx > fw) by (nonlinear_arith)
        requires idx == (s + 1) * fw + (x + 1), s >= 0, fw >= 3;
    assert(sh <= h);
    assert(w * sh <= w * h) by (nonlinear_arith)
        requires 0 < w, sh <= h;
    assert(w * sh <= 4096);
    assert(sh <= 1024);
    assert(fw * fh == w * sh + 2 * w + 2 * sh + 4) by (nonlinear_arith)
        requires fw == w + 2, fh == sh + 2;
    assert(fw * fh <= 4096 + 8192 + 2048 + 4);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_initial_empty_plane(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
)
    requires
        fast_grid_bounds(w, h),
        flags.len() >= (w + 2) * (((h + 3) / 4) + 2),
        mag.len() >= w * h,
        forall|i: int| 0 <= i < ((w + 2) * (((h + 3) / 4) + 2)) as int ==> #[trigger] flags[i] == 0u64,
    ensures
        fast_flags_match_plane(w, h, flags, mag, private_legacy_empty_plane(w as u16, h as u16)),
        fast_vis_all_zero(w, h, flags),
        fast_lbp_exact(private_legacy_empty_plane(w as u16, h as u16), 0u16),
        fast_pass0_suffix_empty(w, h, private_legacy_empty_plane(w as u16, h as u16), 0, 0, 0),
{
    let sh = (h + 3) / 4;
    let fw = w + 2;
    let fh = sh + 2;
    let plane = private_legacy_empty_plane(w as u16, h as u16);
    assert(
        (0u64 >> 48u64) == 0u64
        && (0u64 & 0xffffu64) == 0u64
        && (0u64 & 0xf0u64) == 0u64
        && !fast_sig_bit(0u64, 0) && !fast_vis_bit(0u64, 0) && !fast_ref_bit(0u64, 0) && !fast_sign_bit(0u64, 0)
        && !fast_sig_bit(0u64, 1) && !fast_vis_bit(0u64, 1) && !fast_ref_bit(0u64, 1) && !fast_sign_bit(0u64, 1)
        && !fast_sig_bit(0u64, 2) && !fast_vis_bit(0u64, 2) && !fast_ref_bit(0u64, 2) && !fast_sign_bit(0u64, 2)
        && !fast_sig_bit(0u64, 3) && !fast_vis_bit(0u64, 3) && !fast_ref_bit(0u64, 3) && !fast_sign_bit(0u64, 3)
    ) by (bit_vector);
    assert forall|i: int| 0 <= i < (fw * fh) as int implies (#[trigger] flags[i] >> 48u64) == 0u64 by {
        assert(flags[i] == 0u64);
    }
    assert forall|px: int, ps: int| 0 <= px < fw && 0 <= ps < fh
        && (px == 0 || px == w + 1 || ps == 0 || ps == sh + 1)
        implies (#[trigger] flags[ps * (fw as int) + px] & 0xffffu64) == 0u64 by {
        assert(ps * (fw as int) + px < (fw * fh) as int) by (nonlinear_arith)
            requires 0 <= px < fw, 0 <= ps < fh;
        assert(flags[ps * (fw as int) + px] == 0u64);
    }
    assert forall|x: int, s: int| 0 <= x < w && 0 <= s < sh
        implies {
            let f = #[trigger] flags[fast_flag_idx(fw, x, s)];
            forall|r: int| 0 <= r < 4 && 4 * s + r >= h ==>
                !fast_sig_bit(f, r) && !fast_vis_bit(f, r) && !fast_ref_bit(f, r) && !fast_sign_bit(f, r)
        } by {
        fast_idx_bounds(w, h, x as usize, s as usize);
        assert(flags[fast_flag_idx(fw, x, s)] == 0u64);
    }
    assert forall|x: int, y: int| 0 <= x < w && 0 <= y < h implies {
        let s = y / 4;
        let r = y % 4;
        let f = flags[fast_flag_idx(fw, x, s)];
        let c = #[trigger] plane.coefficients[y * (w as int) + x];
        fast_sig_bit(f, r) == c.significant
            && fast_ref_bit(f, r) == c.refined
            && fast_sign_bit(f, r) == (c.significant && c.negative)
            && fast_cell_mag_ok(mag[y * (w as int) + x], c)
            && (forall|d: u32| d < 8u32 ==>
                (((fast_zc_mask(f, r) >> (d as u8)) & 1u8) != 0u8)
                == match #[trigger] compact_neighbor_index(w, h, x, y, d) {
                    None => false,
                    Some(j) => plane.coefficients[j].significant,
                })
    } by {
        let s = y / 4;
        let r = y % 4;
        fast_idx_bounds(w, h, x as usize, s as usize);
        let f = flags[fast_flag_idx(fw, x, s)];
        assert(f == 0u64);
        assert(r == 0 || r == 1 || r == 2 || r == 3);
        let ru: u64 = r as u64;
        assert(
            (0u64 & (1u64 << ru)) == 0u64
            && (0u64 & (1u64 << (8u64 + ru))) == 0u64
            && (0u64 & (1u64 << (12u64 + ru))) == 0u64
            && (((0u64 >> (16u64 + 8u64 * ru)) & 0xffu64) as u8) == 0u8
        ) by (bit_vector) requires ru < 4u64;
        assert(y * (w as int) + x < w * h) by (nonlinear_arith)
            requires 0 <= x < w, 0 <= y < h;
        assert(plane.coefficients[y * (w as int) + x] == tier1_empty_coefficient());
        assert forall|d: u32| d < 8u32 implies
            (((fast_zc_mask(0u64, r) >> (d as u8)) & 1u8) != 0u8)
            == match #[trigger] compact_neighbor_index(w, h, x, y, d) {
                None => false,
                Some(j) => plane.coefficients[j].significant,
            } by {
            assert(((0u8 >> (d as u8)) & 1u8) == 0u8) by (bit_vector) requires d < 8u32;
            match compact_neighbor_index(w, h, x, y, d) {
                None => {}
                Some(j) => {
                    let nx = x + compact_dx(d);
                    let ny = y + compact_dy(d);
                    assert(j == ny * (w as int) + nx);
                    assert(0 <= j && j < w * h) by (nonlinear_arith)
                        requires 0 <= nx < w, 0 <= ny < h, j == ny * (w as int) + nx;
                    assert(!plane.coefficients[j].significant);
                }
            }
        }
    }
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies
        !(#[trigger] plane.coefficients[ty * (w as int) + tx]).significant by {
        assert(0 <= ty * (w as int) + tx < w * h) by (nonlinear_arith)
            requires 0 <= tx < w, 0 <= ty < h;
        assert(plane.coefficients[ty * (w as int) + tx] == tier1_empty_coefficient());
    }
    assert forall|x: int, s: int| 0 <= x < w && 0 <= s < sh implies
        (#[trigger] flags[fast_flag_idx(fw, x, s)] & 0xf0u64) == 0u64 by {
        fast_idx_bounds(w, h, x as usize, s as usize);
        assert(flags[fast_flag_idx(fw, x, s)] == 0u64);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_zc_bit_test(word: u64, mask: u64, tr: int, d: u32)
    requires
        0 <= tr < 4,
        d < 8u32,
        (word >> 48u64) == 0u64,
        (mask >> 48u64) == 0u64,
    ensures
        (((fast_zc_mask(word | mask, tr) >> (d as u8)) & 1u8) != 0u8)
        == ((((fast_zc_mask(word, tr) >> (d as u8)) & 1u8) != 0u8)
            || ((mask & (1u64 << ((16 + 8 * tr + (d as int)) as u64))) != 0u64)),
        ((word | mask) >> 48u64) == 0u64,
{
    let tr_u: u64 = tr as u64;
    let d_u8: u8 = d as u8;
    let sh_r: u64 = (16u64 + 8u64 * tr_u) as u64;
    let bit_pos: u64 = (sh_r + (d as u64)) as u64;
    assert(
        (((((word | mask) >> sh_r) & 0xffu64) as u8 >> d_u8) & 1u8 != 0u8)
        == (((((word >> sh_r) & 0xffu64) as u8 >> d_u8) & 1u8 != 0u8)
            || ((mask & (1u64 << bit_pos)) != 0u64))
        && (((word | mask) >> 48u64) == 0u64)
    ) by (bit_vector)
        requires
            tr_u < 4u64, d < 8u32, d_u8 == d as u8,
            sh_r == (16u64 + 8u64 * tr_u),
            bit_pos == (sh_r + (d as u64)),
            (word >> 48u64) == 0u64,
            (mask >> 48u64) == 0u64;
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mask_lower16_zero(r: int)
    requires
        0 <= r < 4,
    ensures
        (fast_self_zc(r) & 0xffffu64) == 0u64,
        (fast_self_zc(r) >> 48u64) == 0u64,
        (fast_left_zc(r) & 0xffffu64) == 0u64,
        (fast_left_zc(r) >> 48u64) == 0u64,
        (fast_right_zc(r) & 0xffffu64) == 0u64,
        (fast_right_zc(r) >> 48u64) == 0u64,
{
    let s = fast_self_zc(r);
    let l = fast_left_zc(r);
    let ri = fast_right_zc(r);
    assert(r == 0 || r == 1 || r == 2 || r == 3);
    assert(
        (s & 0xffffu64) == 0u64 && (s >> 48u64) == 0u64
        && (l & 0xffffu64) == 0u64 && (l >> 48u64) == 0u64
        && (ri & 0xffffu64) == 0u64 && (ri >> 48u64) == 0u64
    ) by (bit_vector)
        requires
            (s == 0x0000_0000_0200_0000u64 || s == 0x0000_0002_0040_0000u64
                || s == 0x0000_0200_4000_0000u64 || s == 0x0000_0040_0000_0000u64),
            (l == 0x0000_0000_0410_0000u64 || l == 0x0000_0004_1080_0000u64
                || l == 0x0000_0410_8000_0000u64 || l == 0x0000_1080_0000_0000u64),
            (ri == 0x0000_0000_0108_0000u64 || ri == 0x0000_0001_0820_0000u64
                || ri == 0x0000_0108_2000_0000u64 || ri == 0x0000_0820_0000_0000u64);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mark_zc_bit_char(
    r: int,
    dx_col: int,
    ds_stripe: int,
    tr: int,
    d: u32,
)
    requires
        0 <= r < 4,
        0 <= tr < 4,
        d < 8u32,
        -1 <= dx_col <= 1,
        -1 <= ds_stripe <= 1,
    ensures
        ({
            let mask: u64 = if ds_stripe == 0 {
                if dx_col == 0 { fast_self_zc(r) }
                else if dx_col == -1 { fast_left_zc(r) }
                else { fast_right_zc(r) }
            } else if ds_stripe == -1 && r == 0 {
                if dx_col == -1 { 0x0000_8000_0000_0000u64 }
                else if dx_col == 0 { 0x0000_4000_0000_0000u64 }
                else { 0x0000_2000_0000_0000u64 }
            } else if ds_stripe == 1 && r == 3 {
                if dx_col == -1 { 0x0000_0000_0004_0000u64 }
                else if dx_col == 0 { 0x0000_0000_0002_0000u64 }
                else { 0x0000_0000_0001_0000u64 }
            } else {
                0u64
            };
            let bit_set = (mask & (1u64 << ((16 + 8 * tr + (d as int)) as u64))) != 0u64;
            let is_dir = (dx_col + compact_dx(d) == 0) && (4 * ds_stripe + tr + compact_dy(d) == r);
            bit_set == is_dir
        }),
{
    let ru: u64 = r as u64;
    let tru: u64 = tr as u64;
    let dxc: i8 = dx_col as i8;
    let dss: i8 = ds_stripe as i8;
    let dxd: i8 = compact_dx(d) as i8;
    let dyd: i8 = compact_dy(d) as i8;
    let mask: u64 = if ds_stripe == 0 {
        if dx_col == 0 { fast_self_zc(r) }
        else if dx_col == -1 { fast_left_zc(r) }
        else { fast_right_zc(r) }
    } else if ds_stripe == -1 && r == 0 {
        if dx_col == -1 { 0x0000_8000_0000_0000u64 }
        else if dx_col == 0 { 0x0000_4000_0000_0000u64 }
        else { 0x0000_2000_0000_0000u64 }
    } else if ds_stripe == 1 && r == 3 {
        if dx_col == -1 { 0x0000_0000_0004_0000u64 }
        else if dx_col == 0 { 0x0000_0000_0002_0000u64 }
        else { 0x0000_0000_0001_0000u64 }
    } else {
        0u64
    };
    let pos: u64 = (16u64 + 8u64 * tru + (d as u64)) as u64;
    let is_dir: bool = (dxc + dxd == 0i8) && (4i8 * dss + (tr as i8) + dyd == (r as i8));
    let tri8: i8 = tr as i8;
    let ri8: i8 = r as i8;
    if ds_stripe == 0 {
        assert(((mask & (1u64 << pos)) != 0u64) == is_dir) by (bit_vector)
            requires
                ru < 4u64, tru < 4u64, d < 8u32,
                ri8 == ru as i8, tri8 == tru as i8,
                dxc == -1i8 || dxc == 0i8 || dxc == 1i8,
                dss == 0i8,
                pos == (16u64 + 8u64 * tru + (d as u64)),
                dxd == (if d == 0u32 || d == 3u32 || d == 5u32 { -1i8 } else if d == 2u32 || d == 4u32 || d == 7u32 { 1i8 } else { 0i8 }),
                dyd == (if d < 3u32 { -1i8 } else if d >= 5u32 { 1i8 } else { 0i8 }),
                is_dir == ((dxc + dxd == 0i8) && (tri8 + dyd == ri8)),
                mask == (if dxc == 0i8 {
                    if ru == 0u64 { 0x0000_0000_0200_0000u64 }
                    else if ru == 1u64 { 0x0000_0002_0040_0000u64 }
                    else if ru == 2u64 { 0x0000_0200_4000_0000u64 }
                    else { 0x0000_0040_0000_0000u64 }
                } else if dxc == -1i8 {
                    if ru == 0u64 { 0x0000_0000_0410_0000u64 }
                    else if ru == 1u64 { 0x0000_0004_1080_0000u64 }
                    else if ru == 2u64 { 0x0000_0410_8000_0000u64 }
                    else { 0x0000_1080_0000_0000u64 }
                } else {
                    if ru == 0u64 { 0x0000_0000_0108_0000u64 }
                    else if ru == 1u64 { 0x0000_0001_0820_0000u64 }
                    else if ru == 2u64 { 0x0000_0108_2000_0000u64 }
                    else { 0x0000_0820_0000_0000u64 }
                });
    } else if ds_stripe == -1 {
        assert(((mask & (1u64 << pos)) != 0u64) == is_dir) by (bit_vector)
            requires
                ru < 4u64, tru < 4u64, d < 8u32,
                ri8 == ru as i8, tri8 == tru as i8,
                dxc == -1i8 || dxc == 0i8 || dxc == 1i8,
                dss == -1i8,
                pos == (16u64 + 8u64 * tru + (d as u64)),
                dxd == (if d == 0u32 || d == 3u32 || d == 5u32 { -1i8 } else if d == 2u32 || d == 4u32 || d == 7u32 { 1i8 } else { 0i8 }),
                dyd == (if d < 3u32 { -1i8 } else if d >= 5u32 { 1i8 } else { 0i8 }),
                is_dir == ((dxc + dxd == 0i8) && (-4i8 + tri8 + dyd == ri8)),
                mask == (if ru == 0u64 {
                    if dxc == -1i8 { 0x0000_8000_0000_0000u64 }
                    else if dxc == 0i8 { 0x0000_4000_0000_0000u64 }
                    else { 0x0000_2000_0000_0000u64 }
                } else { 0u64 });
    } else {
        assert(((mask & (1u64 << pos)) != 0u64) == is_dir) by (bit_vector)
            requires
                ru < 4u64, tru < 4u64, d < 8u32,
                ri8 == ru as i8, tri8 == tru as i8,
                dxc == -1i8 || dxc == 0i8 || dxc == 1i8,
                dss == 1i8,
                pos == (16u64 + 8u64 * tru + (d as u64)),
                dxd == (if d == 0u32 || d == 3u32 || d == 5u32 { -1i8 } else if d == 2u32 || d == 4u32 || d == 7u32 { 1i8 } else { 0i8 }),
                dyd == (if d < 3u32 { -1i8 } else if d >= 5u32 { 1i8 } else { 0i8 }),
                is_dir == ((dxc + dxd == 0i8) && (4i8 + tri8 + dyd == ri8)),
                mask == (if ru == 3u64 {
                    if dxc == -1i8 { 0x0000_0000_0004_0000u64 }
                    else if dxc == 0i8 { 0x0000_0000_0002_0000u64 }
                    else { 0x0000_0000_0001_0000u64 }
                } else { 0u64 });
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mark_mag_ok(bp: u16, neg: bool)
    requires
        bp < 31u16,
    ensures
        ({
            let half: u32 = 1u32 << (bp as u32);
            let oneplushalf: u32 = (half << 1u32) | half;
            let c = Tier1RawCoefficient {
                limbs: part1_magnitude_bit(bp),
                legacy_bitplane: Some(bp),
                significant: true,
                negative: neg,
                refined: false,
            };
            fast_cell_mag_ok(oneplushalf, c)
        }),
{
    let half: u32 = 1u32 << (bp as u32);
    let oneplushalf: u32 = (half << 1u32) | half;
    let limb0: u64 = 1u64 << (bp as u64);
    assert(part1_magnitude_bit(bp)[0] == limb0) by {
        assert((bp as nat) / 64 == 0 && (bp as nat) % 64 == bp as nat);
    }
    assert(
        limb0 < 0x8000_0000u64
        && limb0 != 0u64
        && (limb0 & (((1u64 << (bp as u64)) - 1u64) as u64)) == 0u64
        && (oneplushalf as u64) == ((limb0 << 1u64) | (1u64 << (bp as u64)))
    ) by (bit_vector)
        requires
            bp < 31u16,
            half == (1u32 << (bp as u32)),
            oneplushalf == ((half << 1u32) | half),
            limb0 == (1u64 << (bp as u64));
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_magref_mag_ok(m: u32, c: Tier1RawCoefficient, bp: u16, bit: bool)
    requires
        bp < 30u16,
        c.significant,
        c.legacy_bitplane == Some((bp + 1) as u16),
        fast_cell_mag_ok(m, c),
    ensures
        ({
            let half: u32 = 1u32 << (bp as u32);
            let m_next: u32 = if bit { m.wrapping_add(half) } else { m.wrapping_sub(half) };
            let new_mag = (c.limbs[0] + if bit { 1u64 << (bp as u64) } else { 0u64 }) as u64;
            let c_next = Tier1RawCoefficient {
                limbs: seq![new_mag, 0u64, 0u64, 0u64, 0u64, 0u64],
                refined: true,
                legacy_bitplane: Some(bp),
                ..c
            };
            fast_cell_mag_ok(m_next, c_next)
                && new_mag == c.limbs[0] + if bit { 1u64 << (bp as u64) } else { 0u64 }
                && part1_magnitude_value(c.limbs) == c.limbs[0] as nat
                && part1_magnitude_value(c_next.limbs) == new_mag as nat
                && (1u64 << (bp as u64)) as nat == pow2(bp as nat)
                && new_mag < 0x8000_0000u64
        }),
{
    let lbp = (bp + 1) as u16;
    let limb0 = c.limbs[0];
    let half: u32 = 1u32 << (bp as u32);
    let m_next: u32 = if bit { m.wrapping_add(half) } else { m.wrapping_sub(half) };
    let delta: u64 = if bit { 1u64 << (bp as u64) } else { 0u64 };
    let new_mag: u64 = (limb0 + delta) as u64;
    assert(
        new_mag == limb0 + delta
        && new_mag < 0x8000_0000u64
        && new_mag != 0u64
        && (new_mag & (((1u64 << (bp as u64)) - 1u64) as u64)) == 0u64
        && (m_next as u64) == ((new_mag << 1u64) | (1u64 << (bp as u64)))
    ) by (bit_vector)
        requires
            bp < 30u16,
            lbp == (bp + 1) as u16,
            limb0 < 0x8000_0000u64,
            limb0 != 0u64,
            (limb0 & (((1u64 << (lbp as u64)) - 1u64) as u64)) == 0u64,
            (m as u64) == ((limb0 << 1u64) | (1u64 << (lbp as u64))),
            half == (1u32 << (bp as u32)),
            m_next == (if bit { m.wrapping_add(half) } else { m.wrapping_sub(half) }),
            delta == (if bit { 1u64 << (bp as u64) } else { 0u64 }),
            new_mag == ((limb0 + delta) as u64);

    let c_next = Tier1RawCoefficient {
        limbs: seq![new_mag, 0u64, 0u64, 0u64, 0u64, 0u64],
        refined: true,
        legacy_bitplane: Some(bp),
        ..c
    };
    assert(part1_magnitude_u64(c.limbs) == Some(limb0));
    crate::proofs::production_impl::production_legacy_magnitude_u64(c.limbs);
    assert(part1_magnitude_u64(c_next.limbs) == Some(new_mag));
    crate::proofs::production_impl::production_legacy_magnitude_u64(c_next.limbs);
    vstd::bits::lemma_u64_pow2_no_overflow(bp as nat);
    vstd::bits::lemma_u64_shl_is_mul(1u64, bp as u64);
    assert((1u64 << (bp as u64)) as nat == pow2(bp as nat));
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_export_mag_decode(m: u32, c: Tier1RawCoefficient)
    requires
        c.significant,
        fast_cell_mag_ok(m, c),
    ensures
        vstd::std_specs::bits::u32_trailing_zeros(m) == c.legacy_bitplane.get_Some_0() as u32,
        (((m & m.wrapping_sub(1u32)) >> 1u32) as u64) == c.limbs[0],
        ((m >> 1u32) as u64) == part2_narrow_magnitude(c).get_Some_0(),
{
    let lbp = c.legacy_bitplane.get_Some_0();
    let lbp_u32 = lbp as u32;
    let limb0 = c.limbs[0];
    assert(
        m != 0u32
        && (((m & m.wrapping_sub(1u32)) >> 1u32) as u64) == limb0
        && ((m >> 1u32) as u64) == (limb0 + if lbp == 0u16 { 0u64 } else { 1u64 << ((lbp - 1u16) as u64) })
        && (m & (((1u32 << lbp_u32) - 1u32) as u32)) == 0u32
        && ((m >> lbp_u32) & 1u32) == 1u32
    ) by (bit_vector)
        requires
            lbp < 31u16,
            lbp_u32 == lbp as u32,
            limb0 < 0x8000_0000u64,
            limb0 != 0u64,
            (limb0 & (((1u64 << (lbp as u64)) - 1u64) as u64)) == 0u64,
            (m as u64) == ((limb0 << 1u64) | (1u64 << (lbp as u64)));
    vstd::std_specs::bits::axiom_u32_trailing_zeros(m);
    let tz = vstd::std_specs::bits::u32_trailing_zeros(m);
    assert(tz < 32u32);
    assert(((m >> tz) & 1u32) == 1u32);
    let clear_sh: u32 = (32u32 - tz) as u32;
    assert((m << clear_sh) == 0u32);
    assert(tz == lbp_u32) by (bit_vector)
        requires
            lbp_u32 < 31u32,
            tz < 32u32,
            clear_sh == (32u32 - tz),
            ((m >> tz) & 1u32) == 1u32,
            (m << clear_sh) == 0u32,
            (m & (((1u32 << lbp_u32) - 1u32) as u32)) == 0u32,
            ((m >> lbp_u32) & 1u32) == 1u32;
    assert(part1_magnitude_u64(c.limbs) == Some(limb0));
    assert(part1_tier1_midpoint_delta(lbp) == if lbp == 0u16 { 0u64 } else { 1u64 << ((lbp - 1u16) as u64) });
    assert(limb0 + part1_tier1_midpoint_delta(lbp) <= u64::MAX);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_export_word_equiv(
    m: u32,
    c: Tier1RawCoefficient,
    neg: bool,
    refined: bool,
)
    requires
        c.significant,
        c.negative == neg,
        c.refined == refined,
        fast_cell_mag_ok(m, c),
    ensures
        ({
            let bp = vstd::std_specs::bits::u32_trailing_zeros(m) as u64;
            let raw_mag = ((m & m.wrapping_sub(1u32)) >> 1u32) as u64;
            let word = raw_mag
                | (bp << 32u64)
                | 0x0000_0040_0000_0000u64
                | (if neg { 0x0000_0080_0000_0000u64 } else { 0u64 })
                | (if refined { 0x0000_0100_0000_0000u64 } else { 0u64 });
            compact_coefficient(word) == c
        }),
{
    fast_export_mag_decode(m, c);
    let lbp = c.legacy_bitplane.get_Some_0();
    let bp = lbp as u64;
    let raw_mag = c.limbs[0];
    let word = raw_mag
        | (bp << 32u64)
        | 0x0000_0040_0000_0000u64
        | (if neg { 0x0000_0080_0000_0000u64 } else { 0u64 })
        | (if refined { 0x0000_0100_0000_0000u64 } else { 0u64 });
    assert(
        (word & 0xffff_ffffu64) == raw_mag
        && ((word >> 32u64) & 63u64) == bp
        && ((word & (1u64 << 38u64)) != 0u64)
        && (((word & (1u64 << 39u64)) != 0u64) == neg)
        && (((word & (1u64 << 40u64)) != 0u64) == refined)
    ) by (bit_vector)
        requires
            lbp < 31u16,
            bp == lbp as u64,
            raw_mag < 0x8000_0000u64,
            word == (raw_mag
                | (bp << 32u64)
                | 0x0000_0040_0000_0000u64
                | (if neg { 0x0000_0080_0000_0000u64 } else { 0u64 })
                | (if refined { 0x0000_0100_0000_0000u64 } else { 0u64 }));
    assert(compact_coefficient(word).limbs =~= c.limbs);
    assert(compact_coefficient(word) == c);
}

#[verifier::spinoff_prover]
proof fn fast_plane_neighbor_step(
    plane: Tier1RawPlane,
    x: usize,
    y: usize,
    word: u64,
    d: u32,
    before: (Result<(), crate::DecodeError>, crate::tier1::NeighborSummary),
)
    requires
        plane.width > 0 && plane.height > 0,
        plane.coefficients.len() == (plane.width as int) * (plane.height as int),
        plane.coefficients.len() <= 4096,
        x < plane.width && y < plane.height && d < 8u32,
        ({
            let nb = compact_neighbor_index(plane.width as usize, plane.height as usize, x as int, y as int, d);
            compact_flag(word, d, false) == match nb { None => false, Some(j) => plane.coefficients[j].significant }
            && compact_flag(word, d, true) == match nb { None => false, Some(j) => plane.coefficients[j].significant && plane.coefficients[j].negative }
        }),
    ensures
        ht_neighbor_then(
            before,
            plane,
            x as u16,
            y as u16,
            compact_dx(d) as i8,
            compact_dy(d) as i8,
            compact_neighbor_kind(d),
        ) == compact_flag_step(before, word, d, false),
{
    let w = plane.width as usize;
    let h = plane.height as usize;
    let nx = x as int + compact_dx(d);
    let ny = y as int + compact_dy(d);
    assert(compact_dx(d) as i8 as int == compact_dx(d) && compact_dy(d) as i8 as int == compact_dy(d));
    if 0 <= nx < w && 0 <= ny < h {
        assert(ny * (w as int) + nx < plane.coefficients.len()) by (nonlinear_arith)
            requires 0 <= nx < w, 0 <= ny < h, plane.coefficients.len() == (w as int) * (h as int);
        let idx = ny * (w as int) + nx;
        let coeff = plane.coefficients[idx];
        assert(tier1_raw_plane_index(plane, nx as u16, ny as u16) == Ok(idx as usize));
        assert(tier1_raw_plane_coefficient(plane, nx as u16, ny as u16) == Ok(coeff));
    }
}

#[verifier::spinoff_prover]
proof fn fast_plane_ht_neighbors_from_word(
    plane: Tier1RawPlane,
    x: usize,
    y: usize,
    word: u64,
    causal: bool,
)
    requires
        plane.width > 0 && plane.height > 0,
        plane.coefficients.len() == (plane.width as int) * (plane.height as int),
        plane.coefficients.len() <= 4096,
        x < plane.width && y < plane.height,
        forall|d: u32| d < 8u32 ==> {
            let nb = compact_neighbor_index(plane.width as usize, plane.height as usize, x as int, y as int, d);
            #[trigger] compact_flag(word, d, false) == match nb { None => false, Some(j) => plane.coefficients[j].significant }
            && compact_flag(word, d, true) == match nb { None => false, Some(j) => plane.coefficients[j].significant && plane.coefficients[j].negative }
        },
    ensures
        ht_neighbors(plane, x as u16, y as u16, causal) == Ok(compact_flag_summary(
            ((word >> 41u64) as u8) & if causal && y % 4 == 3 { 0x1fu8 } else { 0xffu8 },
            ((word >> 49u64) as u8) & if causal && y % 4 == 3 { 0x1fu8 } else { 0xffu8 },
        )),
{
    let trim = causal && y % 4 == 3;
    compact_flags_fold_summary(word, trim);
    assert(y * (plane.width as int) + x < plane.coefficients.len()) by (nonlinear_arith)
        requires x < plane.width, y < plane.height, plane.coefficients.len() == (plane.width as int) * (plane.height as int);
    assert(tier1_raw_plane_index(plane, x as u16, y as u16) == Ok((y * (plane.width as int) + x) as usize));
    let a = (Ok::<(), crate::DecodeError>(()), ht_neighbor_zero());
    fast_plane_neighbor_step(plane, x, y, word, 3, a);
    let b = compact_flag_step(a, word, 3, trim);
    fast_plane_neighbor_step(plane, x, y, word, 4, b);
    let c = compact_flag_step(b, word, 4, trim);
    fast_plane_neighbor_step(plane, x, y, word, 1, c);
    let d = compact_flag_step(c, word, 1, trim);
    fast_plane_neighbor_step(plane, x, y, word, 0, d);
    let e = compact_flag_step(d, word, 0, trim);
    fast_plane_neighbor_step(plane, x, y, word, 2, e);
    let f = compact_flag_step(e, word, 2, trim);
    if !trim {
        fast_plane_neighbor_step(plane, x, y, word, 6, f);
        let g = compact_flag_step(f, word, 6, trim);
        fast_plane_neighbor_step(plane, x, y, word, 5, g);
        let hh = compact_flag_step(g, word, 5, trim);
        fast_plane_neighbor_step(plane, x, y, word, 7, hh);
    }
}

#[verifier::spinoff_prover]
proof fn fast_word_from_bytes_flags(raw_zc: u8, raw_neg: u8, d: u32)
    requires
        d < 8u32,
    ensures
        ({
            let word: u64 = ((raw_zc as u64) << 41u64) | ((raw_neg as u64) << 49u64);
            ((word >> 41u64) as u8) == raw_zc
            && ((word >> 49u64) as u8) == raw_neg
            && compact_flag(word, d, false) == (((raw_zc >> (d as u8)) & 1u8) != 0u8)
            && compact_flag(word, d, true) == (((raw_neg >> (d as u8)) & 1u8) != 0u8)
        }),
{
    let word: u64 = ((raw_zc as u64) << 41u64) | ((raw_neg as u64) << 49u64);
    assert(
        ((word >> 41u64) as u8) == raw_zc
        && ((word >> 49u64) as u8) == raw_neg
        && ((word & (1u64 << ((41u32 + d) as u64))) != 0u64) == (((raw_zc >> (d as u8)) & 1u8) != 0u8)
        && ((word & (1u64 << ((49u32 + d) as u64))) != 0u64) == (((raw_neg >> (d as u8)) & 1u8) != 0u8)
    ) by (bit_vector)
        requires d < 8u32, word == (((raw_zc as u64) << 41u64) | ((raw_neg as u64) << 49u64));
}

#[verifier::spinoff_prover]
proof fn fast_pack_neg_byte(b0: bool, b1: bool, b2: bool, b3: bool, b4: bool, b5: bool, b6: bool, b7: bool)
    ensures
        ({
            let v: u8 = (if b0 { 1u8 } else { 0u8 })
                | (if b1 { 2u8 } else { 0u8 })
                | (if b2 { 4u8 } else { 0u8 })
                | (if b3 { 8u8 } else { 0u8 })
                | (if b4 { 16u8 } else { 0u8 })
                | (if b5 { 32u8 } else { 0u8 })
                | (if b6 { 64u8 } else { 0u8 })
                | (if b7 { 128u8 } else { 0u8 });
            (((v >> 0u8) & 1u8) != 0u8) == b0
            && (((v >> 1u8) & 1u8) != 0u8) == b1
            && (((v >> 2u8) & 1u8) != 0u8) == b2
            && (((v >> 3u8) & 1u8) != 0u8) == b3
            && (((v >> 4u8) & 1u8) != 0u8) == b4
            && (((v >> 5u8) & 1u8) != 0u8) == b5
            && (((v >> 6u8) & 1u8) != 0u8) == b6
            && (((v >> 7u8) & 1u8) != 0u8) == b7
        }),
{
    let v: u8 = (if b0 { 1u8 } else { 0u8 })
        | (if b1 { 2u8 } else { 0u8 })
        | (if b2 { 4u8 } else { 0u8 })
        | (if b3 { 8u8 } else { 0u8 })
        | (if b4 { 16u8 } else { 0u8 })
        | (if b5 { 32u8 } else { 0u8 })
        | (if b6 { 64u8 } else { 0u8 })
        | (if b7 { 128u8 } else { 0u8 });
    assert(
        (((v >> 0u8) & 1u8) != 0u8) == b0
        && (((v >> 1u8) & 1u8) != 0u8) == b1
        && (((v >> 2u8) & 1u8) != 0u8) == b2
        && (((v >> 3u8) & 1u8) != 0u8) == b3
        && (((v >> 4u8) & 1u8) != 0u8) == b4
        && (((v >> 5u8) & 1u8) != 0u8) == b5
        && (((v >> 6u8) & 1u8) != 0u8) == b6
        && (((v >> 7u8) & 1u8) != 0u8) == b7
    ) by (bit_vector)
        requires v == ((if b0 { 1u8 } else { 0u8 })
            | (if b1 { 2u8 } else { 0u8 })
            | (if b2 { 4u8 } else { 0u8 })
            | (if b3 { 8u8 } else { 0u8 })
            | (if b4 { 16u8 } else { 0u8 })
            | (if b5 { 32u8 } else { 0u8 })
            | (if b6 { 64u8 } else { 0u8 })
            | (if b7 { 128u8 } else { 0u8 }));
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_zc_matches_ht_neighbors(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: Tier1RawPlane,
    x: usize,
    y: usize,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, plane),
        x < w,
        y < h,
    ensures
        ({
            let s = y / 4;
            let r = y % 4;
            let f = flags[fast_flag_idx(w + 2, x as int, s as int)];
            let zc = fast_zc_mask(f, r as int) & if causal && r == 3 { 0x1fu8 } else { 0xffu8 };
            let summary = ht_neighbors(plane, x as u16, y as u16, causal).get_Ok_0();
            ht_neighbors(plane, x as u16, y as u16, causal).is_ok()
                && (zc == 0u8) == (ht_significant_neighbor_count(summary) == 0)
                && (forall|orient: crate::tier1::SubbandOrientation|
                    part1_legacy_zero_context(compact_flag_summary(zc, 0u8), orient)
                    == part1_legacy_zero_context(summary, orient))
        }),
{
    let s = y / 4;
    let r = y % 4;
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let _c = plane.coefficients[y * w + x];
    let f = flags[fast_flag_idx(w + 2, x as int, s as int)];
    let raw_zc = fast_zc_mask(f, r as int);
    let nb_neg = |d: u32| -> bool {
        match compact_neighbor_index(w, h, x as int, y as int, d) {
            None => false,
            Some(j) => plane.coefficients[j].significant && plane.coefficients[j].negative,
        }
    };
    let b0 = nb_neg(0); let b1 = nb_neg(1); let b2 = nb_neg(2); let b3 = nb_neg(3);
    let b4 = nb_neg(4); let b5 = nb_neg(5); let b6 = nb_neg(6); let b7 = nb_neg(7);
    fast_pack_neg_byte(b0, b1, b2, b3, b4, b5, b6, b7);
    let raw_neg: u8 = (if b0 { 1u8 } else { 0u8 })
        | (if b1 { 2u8 } else { 0u8 })
        | (if b2 { 4u8 } else { 0u8 })
        | (if b3 { 8u8 } else { 0u8 })
        | (if b4 { 16u8 } else { 0u8 })
        | (if b5 { 32u8 } else { 0u8 })
        | (if b6 { 64u8 } else { 0u8 })
        | (if b7 { 128u8 } else { 0u8 });
    let word: u64 = ((raw_zc as u64) << 41u64) | ((raw_neg as u64) << 49u64);
    assert forall|d: u32| d < 8u32 implies {
        let nb = compact_neighbor_index(w, h, x as int, y as int, d);
        #[trigger] compact_flag(word, d, false) == match nb { None => false, Some(j) => plane.coefficients[j].significant }
        && compact_flag(word, d, true) == match nb { None => false, Some(j) => plane.coefficients[j].significant && plane.coefficients[j].negative }
    } by {
        fast_word_from_bytes_flags(raw_zc, raw_neg, d);
        assert(d == 0u32 || d == 1u32 || d == 2u32 || d == 3u32 || d == 4u32 || d == 5u32 || d == 6u32 || d == 7u32);
    }
    assert(plane.width as usize == w && plane.height as usize == h);
    fast_word_from_bytes_flags(raw_zc, raw_neg, 0);
    fast_plane_ht_neighbors_from_word(plane, x, y, word, causal);
    let mask = if causal && y % 4 == 3 { 0x1fu8 } else { 0xffu8 };
    let zc = raw_zc & mask;
    let neg_m = raw_neg & mask;
    assert forall|orient: crate::tier1::SubbandOrientation|
        part1_legacy_zero_context(compact_flag_summary(zc, 0u8), orient)
        == part1_legacy_zero_context(compact_flag_summary(zc, neg_m), orient) by {
        compact_mask_context(zc, neg_m, orient);
    }
    compact_mask_context(zc, neg_m, crate::tier1::SubbandOrientation::Ll);
}

#[verifier::spinoff_prover]
proof fn fast_sign_cardinals_match_plane(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: Tier1RawPlane,
    x: usize,
    s: usize,
    r: usize,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, plane),
        x < w,
        r < 4,
        4 * s + r < h,
    ensures
        ({
            let fw = w + 2;
            let y = 4 * s + r;
            let idx = (s + 1) * fw + (x + 1);
            let f = flags[idx as int];
            let fl = flags[(idx - 1) as int];
            let fr = flags[(idx + 1) as int];
            let fn_w = flags[(idx - fw) as int];
            let fs_w = flags[(idx + fw) as int];
            let s_w = ((fl >> (r as u64)) & 1u64) as u8;
            let n_w = ((fl >> ((12 + r) as u64)) & 1u64) as u8;
            let s_e = ((fr >> (r as u64)) & 1u64) as u8;
            let n_e = ((fr >> ((12 + r) as u64)) & 1u64) as u8;
            let s_n = if r == 0 { ((fn_w >> 3u64) & 1u64) as u8 } else { ((f >> ((r - 1) as u64)) & 1u64) as u8 };
            let n_n = if r == 0 { ((fn_w >> 15u64) & 1u64) as u8 } else { ((f >> ((11 + r) as u64)) & 1u64) as u8 };
            let s_s = if r == 3 {
                if causal { 0u8 } else { (fs_w & 1u64) as u8 }
            } else {
                ((f >> ((r + 1) as u64)) & 1u64) as u8
            };
            let n_s = if r == 3 {
                if causal { 0u8 } else { ((fs_w >> 12u64) & 1u64) as u8 }
            } else {
                ((f >> ((13 + r) as u64)) & 1u64) as u8
            };
            s_n <= 1u8 && s_w <= 1u8 && s_e <= 1u8 && s_s <= 1u8
                && n_n <= 1u8 && n_w <= 1u8 && n_e <= 1u8 && n_s <= 1u8
                && (s_n != 0u8) == (y > 0 && plane.coefficients[((y - 1) * w + x) as int].significant)
                && (n_n != 0u8) == (y > 0 && plane.coefficients[((y - 1) * w + x) as int].significant && plane.coefficients[((y - 1) * w + x) as int].negative)
                && (s_w != 0u8) == (x > 0 && plane.coefficients[(y * w + (x - 1)) as int].significant)
                && (n_w != 0u8) == (x > 0 && plane.coefficients[(y * w + (x - 1)) as int].significant && plane.coefficients[(y * w + (x - 1)) as int].negative)
                && (s_e != 0u8) == (x + 1 < w && plane.coefficients[(y * w + (x + 1)) as int].significant)
                && (n_e != 0u8) == (x + 1 < w && plane.coefficients[(y * w + (x + 1)) as int].significant && plane.coefficients[(y * w + (x + 1)) as int].negative)
                && (s_s != 0u8) == (!(causal && r == 3) && y + 1 < h && plane.coefficients[((y + 1) * w + x) as int].significant)
                && (n_s != 0u8) == (!(causal && r == 3) && y + 1 < h && plane.coefficients[((y + 1) * w + x) as int].significant && plane.coefficients[((y + 1) * w + x) as int].negative)
        }),
{
    let fw = w + 2;
    let y = 4 * s + r;
    fast_idx_bounds(w, h, x, s);
    let idx = (s + 1) * fw + (x + 1);
    assert(idx - fw == (s as int) * (fw as int) + (x as int + 1)
        && idx + fw == (s as int + 2) * (fw as int) + (x as int + 1)) by (nonlinear_arith)
        requires idx == (s + 1) * fw + (x + 1);
    let f = flags[idx as int];
    let fl = flags[(idx - 1) as int];
    let fr = flags[(idx + 1) as int];
    let fn_w = flags[(idx - fw) as int];
    let fs_w = flags[(idx + fw) as int];
    let s_w = ((fl >> (r as u64)) & 1u64) as u8;
    let n_w = ((fl >> ((12 + r) as u64)) & 1u64) as u8;
    let s_e = ((fr >> (r as u64)) & 1u64) as u8;
    let n_e = ((fr >> ((12 + r) as u64)) & 1u64) as u8;
    let s_n = if r == 0 { ((fn_w >> 3u64) & 1u64) as u8 } else { ((f >> ((r - 1) as u64)) & 1u64) as u8 };
    let n_n = if r == 0 { ((fn_w >> 15u64) & 1u64) as u8 } else { ((f >> ((11 + r) as u64)) & 1u64) as u8 };
    let s_s = if r == 3 {
        if causal { 0u8 } else { (fs_w & 1u64) as u8 }
    } else {
        ((f >> ((r + 1) as u64)) & 1u64) as u8
    };
    let n_s = if r == 3 {
        if causal { 0u8 } else { ((fs_w >> 12u64) & 1u64) as u8 }
    } else {
        ((f >> ((13 + r) as u64)) & 1u64) as u8
    };
    let ru: u64 = r as u64;
    if x == 0 {
        assert((fl & 0xffffu64) == 0u64);
        assert(s_w == 0u8 && n_w == 0u8) by (bit_vector)
            requires ru < 4u64, (fl & 0xffffu64) == 0u64,
                s_w == (((fl >> ru) & 1u64) as u8),
                n_w == (((fl >> (12u64 + ru)) & 1u64) as u8);
    } else {
        assert(idx - 1 == fast_flag_idx(fw, (x - 1) as int, s as int));
        let cw = plane.coefficients[y * w + (x - 1)];
        let cw_s = cw.significant;
        let cw_n = cw.significant && cw.negative;
        assert(s_w <= 1u8 && n_w <= 1u8 && (s_w != 0u8) == cw_s && (n_w != 0u8) == cw_n) by (bit_vector)
            requires ru < 4u64,
                ((fl & (1u64 << ru)) != 0u64) == cw_s,
                ((fl & (1u64 << (12u64 + ru))) != 0u64) == cw_n,
                s_w == (((fl >> ru) & 1u64) as u8),
                n_w == (((fl >> (12u64 + ru)) & 1u64) as u8);
    }
    if x + 1 == w {
        assert((idx + 1) as int == (s as int + 1) * (fw as int) + (w as int + 1));
        assert((fr & 0xffffu64) == 0u64);
        assert(s_e == 0u8 && n_e == 0u8) by (bit_vector)
            requires ru < 4u64, (fr & 0xffffu64) == 0u64,
                s_e == (((fr >> ru) & 1u64) as u8),
                n_e == (((fr >> (12u64 + ru)) & 1u64) as u8);
    } else {
        assert(idx + 1 == fast_flag_idx(fw, (x + 1) as int, s as int));
        let ce = plane.coefficients[y * w + (x + 1)];
        let ce_s = ce.significant;
        let ce_n = ce.significant && ce.negative;
        assert(s_e <= 1u8 && n_e <= 1u8 && (s_e != 0u8) == ce_s && (n_e != 0u8) == ce_n) by (bit_vector)
            requires ru < 4u64,
                ((fr & (1u64 << ru)) != 0u64) == ce_s,
                ((fr & (1u64 << (12u64 + ru))) != 0u64) == ce_n,
                s_e == (((fr >> ru) & 1u64) as u8),
                n_e == (((fr >> (12u64 + ru)) & 1u64) as u8);
    }
    if y == 0 {
        assert(s == 0 && r == 0);
        assert((fn_w & 0xffffu64) == 0u64);
        assert(s_n == 0u8 && n_n == 0u8) by (bit_vector)
            requires (fn_w & 0xffffu64) == 0u64,
                s_n == (((fn_w >> 3u64) & 1u64) as u8),
                n_n == (((fn_w >> 15u64) & 1u64) as u8);
    } else if r == 0 {
        assert(s >= 1 && (y - 1) / 4 == s - 1 && (y - 1) % 4 == 3);
        assert(idx - fw == fast_flag_idx(fw, x as int, (s - 1) as int));
        let cn = plane.coefficients[(y - 1) * w + x];
        let cn_s = cn.significant;
        let cn_n = cn.significant && cn.negative;
        assert(s_n <= 1u8 && n_n <= 1u8 && (s_n != 0u8) == cn_s && (n_n != 0u8) == cn_n) by (bit_vector)
            requires
                ((fn_w & (1u64 << 3u64)) != 0u64) == cn_s,
                ((fn_w & (1u64 << 15u64)) != 0u64) == cn_n,
                s_n == (((fn_w >> 3u64) & 1u64) as u8),
                n_n == (((fn_w >> 15u64) & 1u64) as u8);
    } else {
        assert((y - 1) / 4 == s && (y - 1) % 4 == r - 1);
        let cn = plane.coefficients[(y - 1) * w + x];
        let cn_s = cn.significant;
        let cn_n = cn.significant && cn.negative;
        let rm1: u64 = (ru - 1u64) as u64;
        assert(s_n <= 1u8 && n_n <= 1u8 && (s_n != 0u8) == cn_s && (n_n != 0u8) == cn_n) by (bit_vector)
            requires 0u64 < ru, ru < 4u64, rm1 == (ru - 1u64),
                ((f & (1u64 << rm1)) != 0u64) == cn_s,
                ((f & (1u64 << (12u64 + rm1))) != 0u64) == cn_n,
                s_n == (((f >> rm1) & 1u64) as u8),
                n_n == (((f >> (11u64 + ru)) & 1u64) as u8);
    }
    if causal && r == 3 {
        assert(s_s == 0u8 && n_s == 0u8);
    } else if y + 1 >= h {
        if r == 3 {
            assert(s + 1 == (h + 3) / 4);
            assert((fs_w & 0xffffu64) == 0u64);
            assert(s_s == 0u8 && n_s == 0u8) by (bit_vector)
                requires (fs_w & 0xffffu64) == 0u64,
                    s_s == ((fs_w & 1u64) as u8),
                    n_s == (((fs_w >> 12u64) & 1u64) as u8);
        } else {
            assert(4 * s + (r + 1) >= h);
            assert(idx as int == fast_flag_idx(fw as int, x as int, s as int));
            assert(!fast_sig_bit(f, (r + 1) as int) && !fast_sign_bit(f, (r + 1) as int));
            let rp1: u64 = (ru + 1u64) as u64;
            assert(s_s == 0u8 && n_s == 0u8) by (bit_vector)
                requires ru < 3u64, rp1 == (ru + 1u64),
                    (f & (1u64 << rp1)) == 0u64, (f & (1u64 << (12u64 + rp1))) == 0u64,
                    s_s == (((f >> rp1) & 1u64) as u8),
                    n_s == (((f >> (13u64 + ru)) & 1u64) as u8);
        }
    } else if r == 3 {
        assert((y + 1) / 4 == s + 1 && (y + 1) % 4 == 0);
        assert(idx + fw == fast_flag_idx(fw, x as int, (s + 1) as int));
        let cs = plane.coefficients[(y + 1) * w + x];
        let cs_s = cs.significant;
        let cs_n = cs.significant && cs.negative;
        assert(s_s <= 1u8 && n_s <= 1u8 && (s_s != 0u8) == cs_s && (n_s != 0u8) == cs_n) by (bit_vector)
            requires
                ((fs_w & (1u64 << 0u64)) != 0u64) == cs_s,
                ((fs_w & (1u64 << 12u64)) != 0u64) == cs_n,
                s_s == ((fs_w & 1u64) as u8),
                n_s == (((fs_w >> 12u64) & 1u64) as u8);
    } else {
        assert((y + 1) / 4 == s && (y + 1) % 4 == r + 1);
        let cs = plane.coefficients[(y + 1) * w + x];
        let cs_s = cs.significant;
        let cs_n = cs.significant && cs.negative;
        let rp1: u64 = (ru + 1u64) as u64;
        assert(s_s <= 1u8 && n_s <= 1u8 && (s_s != 0u8) == cs_s && (n_s != 0u8) == cs_n) by (bit_vector)
            requires ru < 3u64, rp1 == (ru + 1u64),
                ((f & (1u64 << rp1)) != 0u64) == cs_s,
                ((f & (1u64 << (12u64 + rp1))) != 0u64) == cs_n,
                s_s == (((f >> rp1) & 1u64) as u8),
                n_s == (((f >> (13u64 + ru)) & 1u64) as u8);
    }
}

#[verifier::spinoff_prover]
proof fn fast_cardinal_mask_bit(
    raw_zc: u8,
    raw_neg: u8,
    trim_s: bool,
    bit: u8,
    s_v: u8,
    n_v: u8,
)
    requires
        bit == 1u8 || bit == 3u8 || bit == 4u8 || bit == 6u8,
        s_v <= 1u8 && n_v <= 1u8,
        (s_v != 0u8) == (!(trim_s && bit == 6u8) && (((raw_zc >> bit) & 1u8) != 0u8)),
        (n_v != 0u8) == (!(trim_s && bit == 6u8) && (((raw_neg >> bit) & 1u8) != 0u8)),
        (((raw_neg >> bit) & 1u8) != 0u8) ==> (((raw_zc >> bit) & 1u8) != 0u8),
    ensures
        ({
            let mask = if trim_s { 0x1fu8 } else { 0xffu8 };
            let sig_m = raw_zc & mask;
            let neg_m = raw_neg & mask & sig_m;
            n_v <= s_v
                && ((sig_m >> bit) & 1u8) == s_v
                && ((neg_m >> bit) & 1u8) == n_v
        }),
{
    let mask = if trim_s { 0x1fu8 } else { 0xffu8 };
    let sig_m = raw_zc & mask;
    let neg_m = raw_neg & mask & sig_m;
    assert(
        n_v <= s_v
        && ((sig_m >> bit) & 1u8) == s_v
        && ((neg_m >> bit) & 1u8) == n_v
    ) by (bit_vector)
        requires
            bit == 1u8 || bit == 3u8 || bit == 4u8 || bit == 6u8,
            mask == (if trim_s { 0x1fu8 } else { 0xffu8 }),
            sig_m == (raw_zc & mask),
            neg_m == (raw_neg & mask & sig_m),
            s_v <= 1u8, n_v <= 1u8,
            (s_v != 0u8) == (!(trim_s && bit == 6u8) && (((raw_zc >> bit) & 1u8) != 0u8)),
            (n_v != 0u8) == (!(trim_s && bit == 6u8) && (((raw_neg >> bit) & 1u8) != 0u8)),
            (((raw_neg >> bit) & 1u8) != 0u8) ==> (((raw_zc >> bit) & 1u8) != 0u8);
}

#[verifier::spinoff_prover]
proof fn fast_ht_step_diag(
    before: (Result<(), crate::DecodeError>, crate::tier1::NeighborSummary),
    plane: Tier1RawPlane,
    x: usize,
    y: usize,
    dx: i8,
    dy: i8,
)
    requires
        before.0 == Ok::<(), crate::DecodeError>(()),
        before.1.diagonal_significant <= 3u8,
        plane.width > 0 && plane.height > 0,
        plane.coefficients.len() == (plane.width as int) * (plane.height as int),
        plane.coefficients.len() <= 4096,
        x < plane.width && y < plane.height,
        -1i8 <= dx <= 1i8 && -1i8 <= dy <= 1i8,
    ensures
        ({
            let after = ht_neighbor_then(before, plane, x as u16, y as u16, dx, dy, 2u8);
            after.0 == Ok::<(), crate::DecodeError>(())
                && after.1.horizontal_significant == before.1.horizontal_significant
                && after.1.vertical_significant == before.1.vertical_significant
                && after.1.horizontal_sign_balance == before.1.horizontal_sign_balance
                && after.1.vertical_sign_balance == before.1.vertical_sign_balance
                && after.1.diagonal_significant <= before.1.diagonal_significant + 1u8
        }),
{
    let w = plane.width as usize;
    let h = plane.height as usize;
    let nx = x as int + dx as int;
    let ny = y as int + dy as int;
    if 0 <= nx < w && 0 <= ny < h {
        assert(ny * (w as int) + nx < w * h) by (nonlinear_arith)
            requires 0 <= nx < w, 0 <= ny < h;
        assert(tier1_raw_plane_index(plane, nx as u16, ny as u16) == Ok((ny * (w as int) + nx) as usize));
    }
}

#[verifier::spinoff_prover]
proof fn fast_ht_step_card(
    before: (Result<(), crate::DecodeError>, crate::tier1::NeighborSummary),
    plane: Tier1RawPlane,
    x: usize,
    y: usize,
    dx: i8,
    dy: i8,
    kind: u8,
    s_v: u8,
    n_v: u8,
)
    requires
        before.0 == Ok::<(), crate::DecodeError>(()),
        kind == 0u8 || kind == 1u8,
        kind == 0u8 ==> before.1.horizontal_significant <= 1u8
            && -before.1.horizontal_significant <= before.1.horizontal_sign_balance
            && before.1.horizontal_sign_balance <= before.1.horizontal_significant,
        kind == 1u8 ==> before.1.vertical_significant <= 1u8
            && -before.1.vertical_significant <= before.1.vertical_sign_balance
            && before.1.vertical_sign_balance <= before.1.vertical_significant,
        plane.width > 0 && plane.height > 0,
        plane.coefficients.len() == (plane.width as int) * (plane.height as int),
        plane.coefficients.len() <= 4096,
        x < plane.width && y < plane.height,
        -1i8 <= dx <= 1i8 && -1i8 <= dy <= 1i8,
        s_v <= 1u8 && n_v <= 1u8,
        ({
            let nx = x as int + dx as int;
            let ny = y as int + dy as int;
            let w = plane.width as usize;
            let h = plane.height as usize;
            (s_v != 0u8) == (0 <= nx < w && 0 <= ny < h && plane.coefficients[ny * (w as int) + nx].significant)
            && (n_v != 0u8) == (0 <= nx < w && 0 <= ny < h && plane.coefficients[ny * (w as int) + nx].significant && plane.coefficients[ny * (w as int) + nx].negative)
        }),
    ensures
        ({
            let after = ht_neighbor_then(before, plane, x as u16, y as u16, dx, dy, kind);
            after.0 == Ok::<(), crate::DecodeError>(())
                && n_v <= s_v
                && after.1.diagonal_significant == before.1.diagonal_significant
                && (kind == 0u8 ==> (
                    after.1.horizontal_significant == (before.1.horizontal_significant + s_v) as u8
                    && after.1.horizontal_sign_balance == (before.1.horizontal_sign_balance as int + s_v as int - 2 * (n_v as int)) as i8
                    && after.1.vertical_significant == before.1.vertical_significant
                    && after.1.vertical_sign_balance == before.1.vertical_sign_balance
                ))
                && (kind == 1u8 ==> (
                    after.1.vertical_significant == (before.1.vertical_significant + s_v) as u8
                    && after.1.vertical_sign_balance == (before.1.vertical_sign_balance as int + s_v as int - 2 * (n_v as int)) as i8
                    && after.1.horizontal_significant == before.1.horizontal_significant
                    && after.1.horizontal_sign_balance == before.1.horizontal_sign_balance
                ))
        }),
{
    let w = plane.width as usize;
    let h = plane.height as usize;
    let nx = x as int + dx as int;
    let ny = y as int + dy as int;
    if 0 <= nx < w && 0 <= ny < h {
        assert(ny * (w as int) + nx < w * h) by (nonlinear_arith)
            requires 0 <= nx < w, 0 <= ny < h;
        assert(tier1_raw_plane_index(plane, nx as u16, ny as u16) == Ok((ny * (w as int) + nx) as usize));
    }
}

#[verifier::spinoff_prover]
proof fn fast_sign_summary_from_cardinals(
    plane: Tier1RawPlane,
    x: usize,
    y: usize,
    causal: bool,
    s_n: u8, s_w: u8, s_e: u8, s_s: u8,
    n_n: u8, n_w: u8, n_e: u8, n_s: u8,
)
    requires
        plane.width > 0 && plane.height > 0,
        plane.coefficients.len() == (plane.width as int) * (plane.height as int),
        plane.coefficients.len() <= 4096,
        x < plane.width && y < plane.height,
        s_n <= 1u8 && s_w <= 1u8 && s_e <= 1u8 && s_s <= 1u8,
        n_n <= 1u8 && n_w <= 1u8 && n_e <= 1u8 && n_s <= 1u8,
        ({
            let w = plane.width as usize;
            let h = plane.height as usize;
            let trim_s = causal && y % 4 == 3;
            (s_n != 0u8) == (y > 0 && plane.coefficients[((y - 1) * w + x) as int].significant)
            && (n_n != 0u8) == (y > 0 && plane.coefficients[((y - 1) * w + x) as int].significant && plane.coefficients[((y - 1) * w + x) as int].negative)
            && (s_w != 0u8) == (x > 0 && plane.coefficients[(y * w + (x - 1)) as int].significant)
            && (n_w != 0u8) == (x > 0 && plane.coefficients[(y * w + (x - 1)) as int].significant && plane.coefficients[(y * w + (x - 1)) as int].negative)
            && (s_e != 0u8) == (x + 1 < w && plane.coefficients[(y * w + (x + 1)) as int].significant)
            && (n_e != 0u8) == (x + 1 < w && plane.coefficients[(y * w + (x + 1)) as int].significant && plane.coefficients[(y * w + (x + 1)) as int].negative)
            && (s_s != 0u8) == (!trim_s && y + 1 < h && plane.coefficients[((y + 1) * w + x) as int].significant)
            && (n_s != 0u8) == (!trim_s && y + 1 < h && plane.coefficients[((y + 1) * w + x) as int].significant && plane.coefficients[((y + 1) * w + x) as int].negative)
        }),
    ensures
        ({
            let summary = ht_neighbors(plane, x as u16, y as u16, causal).get_Ok_0();
            ht_neighbors(plane, x as u16, y as u16, causal).is_ok()
                && n_n <= s_n && n_w <= s_w && n_e <= s_e && n_s <= s_s
                && summary.horizontal_significant == (s_w + s_e) as u8
                && summary.vertical_significant == (s_n + s_s) as u8
                && summary.horizontal_sign_balance == ((s_w as int + s_e as int) - 2 * (n_w as int + n_e as int)) as i8
                && summary.vertical_sign_balance == ((s_n as int + s_s as int) - 2 * (n_n as int + n_s as int)) as i8
        }),
{
    let w = plane.width as usize;
    let h = plane.height as usize;
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    assert(tier1_raw_plane_index(plane, x as u16, y as u16) == Ok((y * w + x) as usize));
    let a = (Ok::<(), crate::DecodeError>(()), ht_neighbor_zero());
    fast_ht_step_card(a, plane, x, y, -1i8, 0i8, 0u8, s_w, n_w);
    let b = ht_neighbor_then(a, plane, x as u16, y as u16, -1i8, 0i8, 0u8);
    fast_ht_step_card(b, plane, x, y, 1i8, 0i8, 0u8, s_e, n_e);
    let c = ht_neighbor_then(b, plane, x as u16, y as u16, 1i8, 0i8, 0u8);
    fast_ht_step_card(c, plane, x, y, 0i8, -1i8, 1u8, s_n, n_n);
    let d = ht_neighbor_then(c, plane, x as u16, y as u16, 0i8, -1i8, 1u8);
    fast_ht_step_diag(d, plane, x, y, -1i8, -1i8);
    let e = ht_neighbor_then(d, plane, x as u16, y as u16, -1i8, -1i8, 2u8);
    fast_ht_step_diag(e, plane, x, y, 1i8, -1i8);
    let f = ht_neighbor_then(e, plane, x as u16, y as u16, 1i8, -1i8, 2u8);
    if !(causal && y % 4 == 3) {
        fast_ht_step_card(f, plane, x, y, 0i8, 1i8, 1u8, s_s, n_s);
        let g = ht_neighbor_then(f, plane, x as u16, y as u16, 0i8, 1i8, 1u8);
        fast_ht_step_diag(g, plane, x, y, -1i8, 1i8);
        let hh = ht_neighbor_then(g, plane, x as u16, y as u16, -1i8, 1i8, 2u8);
        fast_ht_step_diag(hh, plane, x, y, 1i8, 1i8);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_sign_bits_match_ht_neighbors(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: Tier1RawPlane,
    x: usize,
    s: usize,
    r: usize,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, plane),
        x < w,
        r < 4,
        4 * s + r < h,
    ensures
        ({
            let fw = w + 2;
            let y = 4 * s + r;
            let idx = (s + 1) * fw + (x + 1);
            let f = flags[idx as int];
            let fl = flags[(idx - 1) as int];
            let fr = flags[(idx + 1) as int];
            let fn_w = flags[(idx - fw) as int];
            let fs_w = flags[(idx + fw) as int];
            let s_w = ((fl >> (r as u64)) & 1u64) as u8;
            let n_w = ((fl >> ((12 + r) as u64)) & 1u64) as u8;
            let s_e = ((fr >> (r as u64)) & 1u64) as u8;
            let n_e = ((fr >> ((12 + r) as u64)) & 1u64) as u8;
            let s_n = if r == 0 { ((fn_w >> 3u64) & 1u64) as u8 } else { ((f >> ((r - 1) as u64)) & 1u64) as u8 };
            let n_n = if r == 0 { ((fn_w >> 15u64) & 1u64) as u8 } else { ((f >> ((11 + r) as u64)) & 1u64) as u8 };
            let s_s = if r == 3 {
                if causal { 0u8 } else { (fs_w & 1u64) as u8 }
            } else {
                ((f >> ((r + 1) as u64)) & 1u64) as u8
            };
            let n_s = if r == 3 {
                if causal { 0u8 } else { ((fs_w >> 12u64) & 1u64) as u8 }
            } else {
                ((f >> ((13 + r) as u64)) & 1u64) as u8
            };
            let idx8: u8 = ((s_n << 4u8) | (s_w << 5u8) | (s_e << 6u8) | (s_s << 7u8)
                | n_n | (n_w << 1u8) | (n_e << 2u8) | (n_s << 3u8)) as u8;
            let summary = ht_neighbors(plane, x as u16, y as u16, causal).get_Ok_0();
            let sc = part1_legacy_sign_context(summary);
            ht_neighbors(plane, x as u16, y as u16, causal).is_ok()
                && s_n <= 1u8 && s_w <= 1u8 && s_e <= 1u8 && s_s <= 1u8
                && n_n <= s_n && n_w <= s_w && n_e <= s_e && n_s <= s_s
                && (((idx8 / 16u8) % 2u8) == s_n)
                && (((idx8 / 32u8) % 2u8) == s_w)
                && (((idx8 / 64u8) % 2u8) == s_e)
                && (((idx8 / 128u8) % 2u8) == s_s)
                && ((idx8 % 2u8) == n_n)
                && (((idx8 / 2u8) % 2u8) == n_w)
                && (((idx8 / 4u8) % 2u8) == n_e)
                && (((idx8 / 8u8) % 2u8) == n_s)
                && summary.horizontal_significant == (s_w + s_e) as u8
                && summary.vertical_significant == (s_n + s_s) as u8
                && summary.horizontal_sign_balance == ((s_w as int + s_e as int) - 2 * (n_w as int + n_e as int)) as i8
                && summary.vertical_sign_balance == ((s_n as int + s_s as int) - 2 * (n_n as int + n_s as int)) as i8
                && sc == part1_legacy_sign_context(crate::tier1::NeighborSummary {
                    horizontal_significant: (s_w + s_e) as u8,
                    vertical_significant: (s_n + s_s) as u8,
                    diagonal_significant: 0u8,
                    horizontal_sign_balance: ((s_w as int + s_e as int) - 2 * (n_w as int + n_e as int)) as i8,
                    vertical_sign_balance: ((s_n as int + s_s as int) - 2 * (n_n as int + n_s as int)) as i8,
                })
        }),
{
    fast_sign_cardinals_match_plane(w, h, flags, mag, plane, x, s, r, causal);
    let fw = w + 2;
    let y = 4 * s + r;
    let idx = (s + 1) * fw + (x + 1);
    let f = flags[idx as int];
    let fl = flags[(idx - 1) as int];
    let fr = flags[(idx + 1) as int];
    let fn_w = flags[(idx - fw) as int];
    let fs_w = flags[(idx + fw) as int];
    let s_w = ((fl >> (r as u64)) & 1u64) as u8;
    let n_w = ((fl >> ((12 + r) as u64)) & 1u64) as u8;
    let s_e = ((fr >> (r as u64)) & 1u64) as u8;
    let n_e = ((fr >> ((12 + r) as u64)) & 1u64) as u8;
    let s_n = if r == 0 { ((fn_w >> 3u64) & 1u64) as u8 } else { ((f >> ((r - 1) as u64)) & 1u64) as u8 };
    let n_n = if r == 0 { ((fn_w >> 15u64) & 1u64) as u8 } else { ((f >> ((11 + r) as u64)) & 1u64) as u8 };
    let s_s = if r == 3 {
        if causal { 0u8 } else { (fs_w & 1u64) as u8 }
    } else {
        ((f >> ((r + 1) as u64)) & 1u64) as u8
    };
    let n_s = if r == 3 {
        if causal { 0u8 } else { ((fs_w >> 12u64) & 1u64) as u8 }
    } else {
        ((f >> ((13 + r) as u64)) & 1u64) as u8
    };
    let idx8: u8 = ((s_n << 4u8) | (s_w << 5u8) | (s_e << 6u8) | (s_s << 7u8)
        | n_n | (n_w << 1u8) | (n_e << 2u8) | (n_s << 3u8)) as u8;
    assert(
        (((idx8 / 16u8) % 2u8) == s_n)
        && (((idx8 / 32u8) % 2u8) == s_w)
        && (((idx8 / 64u8) % 2u8) == s_e)
        && (((idx8 / 128u8) % 2u8) == s_s)
        && ((idx8 % 2u8) == n_n)
        && (((idx8 / 2u8) % 2u8) == n_w)
        && (((idx8 / 4u8) % 2u8) == n_e)
        && (((idx8 / 8u8) % 2u8) == n_s)
    ) by (bit_vector)
        requires
            s_n <= 1u8, s_w <= 1u8, s_e <= 1u8, s_s <= 1u8,
            n_n <= 1u8, n_w <= 1u8, n_e <= 1u8, n_s <= 1u8,
            idx8 == (((s_n << 4u8) | (s_w << 5u8) | (s_e << 6u8) | (s_s << 7u8)
                | n_n | (n_w << 1u8) | (n_e << 2u8) | (n_s << 3u8)) as u8);
    fast_sign_summary_from_cardinals(plane, x, y as usize, causal, s_n, s_w, s_e, s_s, n_n, n_w, n_e, n_s);
}

#[verifier::spinoff_prover]
proof fn fast_cleanup_cand_row(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: Tier1RawPlane,
    state: Part1LegacyBitplane,
    x: usize,
    s: usize,
    r: usize,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, plane),
        fast_vis_match_cleanup(w, h, flags, state, s as int, x as int),
        x < w,
        r < 4,
        4 * s + r < h,
    ensures
        ({
            let f = flags[fast_flag_idx(w + 2, x as int, s as int)];
            let cand = !fast_sig_bit(f, r as int)
                && !fast_vis_bit(f, r as int)
                && (fast_zc_mask(f, r as int) & if causal && r == 3 { 0x1fu8 } else { 0xffu8 }) == 0u8;
            part1_legacy_cleanup_candidate(plane, state, x as u16, (4 * s + r) as u16, causal) == Ok(cand)
                && (!fast_sig_bit(f, r as int) ==> !fast_ref_bit(f, r as int) && !fast_sign_bit(f, r as int))
        }),
{
    let y = 4 * s + r;
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let c = plane.coefficients[y * w + x];
    let _v = state.significance_visited[y * w + x];
    fast_zc_matches_ht_neighbors(w, h, flags, mag, plane, x, y as usize, causal);
    reveal(part1_legacy_cleanup_candidate);
    assert(tier1_raw_plane_index(plane, x as u16, y as u16) == Ok((y * w + x) as usize));
    if !c.significant {
        assert(c == tier1_empty_coefficient());
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_cleanup_run_check_equiv(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: Tier1RawPlane,
    state: Part1LegacyBitplane,
    x: usize,
    s: usize,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, plane),
        fast_vis_match_cleanup(w, h, flags, state, s as int, x as int),
        x < w,
        4 * s + 4 <= h,
    ensures
        ({
            let f = flags[fast_flag_idx(w + 2, x as int, s as int)];
            let run_ok = if causal { (f & 0x0000_1fff_ffff_ffffu64) == 0u64 } else { f == 0u64 };
            part1_legacy_cleanup_run(plane, state, x as u16, (4 * s) as u16, 4u16, causal) == Ok(run_ok)
        }),
{
    let fw = w + 2;
    fast_idx_bounds(w, h, x, s);
    let f = flags[fast_flag_idx(fw, x as int, s as int)];
    assert((f >> 48u64) == 0u64);
    fast_cleanup_cand_row(w, h, flags, mag, plane, state, x, s, 0, causal);
    fast_cleanup_cand_row(w, h, flags, mag, plane, state, x, s, 1, causal);
    fast_cleanup_cand_row(w, h, flags, mag, plane, state, x, s, 2, causal);
    fast_cleanup_cand_row(w, h, flags, mag, plane, state, x, s, 3, causal);
    let z0 = fast_zc_mask(f, 0);
    let z1 = fast_zc_mask(f, 1);
    let z2 = fast_zc_mask(f, 2);
    assert((z0 & 0xffu8) == z0 && (z1 & 0xffu8) == z1 && (z2 & 0xffu8) == z2) by (bit_vector);
    let c0 = !fast_sig_bit(f, 0) && !fast_vis_bit(f, 0) && fast_zc_mask(f, 0) == 0u8;
    let c1 = !fast_sig_bit(f, 1) && !fast_vis_bit(f, 1) && fast_zc_mask(f, 1) == 0u8;
    let c2 = !fast_sig_bit(f, 2) && !fast_vis_bit(f, 2) && fast_zc_mask(f, 2) == 0u8;
    let c3 = !fast_sig_bit(f, 3) && !fast_vis_bit(f, 3)
        && (fast_zc_mask(f, 3) & if causal { 0x1fu8 } else { 0xffu8 }) == 0u8;
    let run_ok = if causal { (f & 0x0000_1fff_ffff_ffffu64) == 0u64 } else { f == 0u64 };
    assert(run_ok == (c0 && c1 && c2 && c3)) by (bit_vector)
        requires
            (f >> 48u64) == 0u64,
            !fast_sig_bit(f, 0) ==> !fast_ref_bit(f, 0) && !fast_sign_bit(f, 0),
            !fast_sig_bit(f, 1) ==> !fast_ref_bit(f, 1) && !fast_sign_bit(f, 1),
            !fast_sig_bit(f, 2) ==> !fast_ref_bit(f, 2) && !fast_sign_bit(f, 2),
            !fast_sig_bit(f, 3) ==> !fast_ref_bit(f, 3) && !fast_sign_bit(f, 3),
            c0 == (!fast_sig_bit(f, 0) && !fast_vis_bit(f, 0) && fast_zc_mask(f, 0) == 0u8),
            c1 == (!fast_sig_bit(f, 1) && !fast_vis_bit(f, 1) && fast_zc_mask(f, 1) == 0u8),
            c2 == (!fast_sig_bit(f, 2) && !fast_vis_bit(f, 2) && fast_zc_mask(f, 2) == 0u8),
            c3 == (!fast_sig_bit(f, 3) && !fast_vis_bit(f, 3) && (fast_zc_mask(f, 3) & if causal { 0x1fu8 } else { 0xffu8 }) == 0u8),
            run_ok == (if causal { (f & 0x0000_1fff_ffff_ffffu64) == 0u64 } else { f == 0u64 });
    assert(4 * s + 3 <= u16::MAX);
    assert((4 * s) as u16 == (4 * s + 0) as u16);
    assert(((4 * s) as u16 + 1) as u16 == (4 * s + 1) as u16);
    assert(((4 * s) as u16 + 2) as u16 == (4 * s + 2) as u16);
    assert(((4 * s) as u16 + 3) as u16 == (4 * s + 3) as u16);
    reveal(part1_legacy_cleanup_run);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_zero_summary_sign_context(summary: crate::tier1::NeighborSummary)
    requires
        ht_significant_neighbor_count(summary) == 0,
        -summary.horizontal_significant <= summary.horizontal_sign_balance <= summary.horizontal_significant,
        -summary.vertical_significant <= summary.vertical_sign_balance <= summary.vertical_significant,
    ensures
        part1_legacy_sign_context(summary) == (crate::tier1::SignContext {
            context: 9u8,
            predicted_negative: false,
        }),
{
    assert(summary.horizontal_significant == 0u8 && summary.vertical_significant == 0u8);
    assert(summary.horizontal_sign_balance == 0i8 && summary.vertical_sign_balance == 0i8);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_mark_sig_preserves_plane(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    flags_after: Seq<u64>,
    mag_before: Seq<u32>,
    mag_after: Seq<u32>,
    plane_before: Tier1RawPlane,
    x: usize,
    s: usize,
    r: usize,
    bp: u16,
    neg: bool,
)
    requires
        fast_flags_match_plane(w, h, flags_before, mag_before, plane_before),
        x < w,
        r < 4,
        4 * s + r < h,
        bp < 31u16,
        !plane_before.coefficients[(4 * s + r) * w + x].significant,
        flags_after.len() == flags_before.len(),
        mag_after.len() == mag_before.len(),
        ({
            let y = 4 * s + r;
            let half: u32 = 1u32 << (bp as u32);
            let oneplushalf: u32 = (half << 1u32) | half;
            mag_after == mag_before.update((y * w + x) as int, oneplushalf)
        }),
        ({
            let fw = w + 2;
            let idx = (s + 1) * fw + (x + 1);
            let self_bits: u64 = (1u64 << (r as u64))
                | (if neg { 1u64 << ((12 + r) as u64) } else { 0u64 })
                | fast_self_zc(r as int);
            let f1 = flags_before.update(idx as int, flags_before[idx as int] | self_bits);
            let f2 = f1.update((idx - 1) as int, f1[(idx - 1) as int] | fast_left_zc(r as int));
            let f3 = f2.update((idx + 1) as int, f2[(idx + 1) as int] | fast_right_zc(r as int));
            flags_after == if r == 0 {
                let f4 = f3.update((idx - fw - 1) as int, f3[(idx - fw - 1) as int] | 0x0000_8000_0000_0000u64);
                let f5 = f4.update((idx - fw) as int, f4[(idx - fw) as int] | 0x0000_4000_0000_0000u64);
                f5.update((idx - fw + 1) as int, f5[(idx - fw + 1) as int] | 0x0000_2000_0000_0000u64)
            } else if r == 3 {
                let f4 = f3.update((idx + fw - 1) as int, f3[(idx + fw - 1) as int] | 0x0000_0000_0004_0000u64);
                let f5 = f4.update((idx + fw) as int, f4[(idx + fw) as int] | 0x0000_0000_0002_0000u64);
                f5.update((idx + fw + 1) as int, f5[(idx + fw + 1) as int] | 0x0000_0000_0001_0000u64)
            } else {
                f3
            }
        }),
    ensures
        ({
            let y = 4 * s + r;
            let marked = part1_legacy_mark(plane_before, x as u16, y as u16, bp, neg);
            marked.0 == Ok::<(), crate::DecodeError>(())
                && fast_flags_match_plane(w, h, flags_after, mag_after, marked.1)
                && (forall|tx: int, ts: int| 0 <= tx < w && 0 <= ts < (h + 3) / 4 ==>
                    (#[trigger] flags_after[fast_flag_idx(w + 2, tx, ts)] & 0xf0u64)
                    == (flags_before[fast_flag_idx(w + 2, tx, ts)] & 0xf0u64))
        }),
{
    let sh = (h + 3) / 4;
    let fw = w + 2;
    let fh = sh + 2;
    let y = 4 * s + r;
    fast_idx_bounds(w, h, x, s);
    let idx = (s + 1) * fw + (x + 1);
    assert(idx - fw == (s as int) * (fw as int) + (x as int + 1)
        && idx + fw == (s as int + 2) * (fw as int) + (x as int + 1)) by (nonlinear_arith)
        requires idx == (s + 1) * fw + (x + 1);
    fast_mask_lower16_zero(r as int);
    fast_mark_mag_ok(bp, neg);
    lemma_pow2_pos(bp as nat);
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let marked = part1_legacy_mark(plane_before, x as u16, y as u16, bp, neg);
    assert(tier1_raw_plane_index(plane_before, x as u16, y as u16) == Ok((y * w + x) as usize));
    assert(marked.0 == Ok::<(), crate::DecodeError>(()));
    let plane_after = marked.1;
    let c_new = Tier1RawCoefficient {
        limbs: part1_magnitude_bit(bp),
        legacy_bitplane: Some(bp),
        significant: true,
        negative: neg,
        refined: false,
    };
    assert(plane_after.coefficients == plane_before.coefficients.update((y * w + x) as int, c_new));

    // Characterize every cell (px, ps) of flags_after relative to flags_before!
    let self_bits: u64 = (1u64 << (r as u64))
        | (if neg { 1u64 << ((12 + r) as u64) } else { 0u64 })
        | fast_self_zc(r as int);
    assert((self_bits >> 48u64) == 0u64) by (bit_vector)
        requires r < 4, (fast_self_zc(r as int) >> 48u64) == 0u64,
            self_bits == ((1u64 << (r as u64)) | (if neg { 1u64 << ((12 + r) as u64) } else { 0u64 }) | fast_self_zc(r as int));

    // Helper: every distinct (px, ps) in 0..fw x 0..fh maps injectively to ps * fw + px!
    assert forall|px: int, ps: int| 0 <= px < fw && 0 <= ps < fh implies {
        let tidx = ps * (fw as int) + px;
        let dx_col = px - (x as int + 1);
        let ds_stripe = ps - (s as int + 1);
        let zc_or: u64 = if -1 <= dx_col <= 1 && -1 <= ds_stripe <= 1 {
            if ds_stripe == 0 {
                if dx_col == 0 { fast_self_zc(r as int) }
                else if dx_col == -1 { fast_left_zc(r as int) }
                else { fast_right_zc(r as int) }
            } else if ds_stripe == -1 && r == 0 {
                if dx_col == -1 { 0x0000_8000_0000_0000u64 }
                else if dx_col == 0 { 0x0000_4000_0000_0000u64 }
                else { 0x0000_2000_0000_0000u64 }
            } else if ds_stripe == 1 && r == 3 {
                if dx_col == -1 { 0x0000_0000_0004_0000u64 }
                else if dx_col == 0 { 0x0000_0000_0002_0000u64 }
                else { 0x0000_0000_0001_0000u64 }
            } else {
                0u64
            }
        } else { 0u64 };
        let low_or: u64 = if dx_col == 0 && ds_stripe == 0 {
            (1u64 << (r as u64)) | (if neg { 1u64 << ((12 + r) as u64) } else { 0u64 })
        } else { 0u64 };
        #[trigger] flags_after[ps * (fw as int) + px] == (flags_before[ps * (fw as int) + px] | low_or | zc_or)
            && (flags_after[ps * (fw as int) + px] >> 48u64) == 0u64
    } by {
        let tidx = ps * (fw as int) + px;
        let dx_col = px - (x as int + 1);
        let ds_stripe = ps - (s as int + 1);
        // Distinct indices among the up-to-6 updated slots because fw >= 3:
        assert(fw >= 3);
        assert(tidx == idx as int <==> (dx_col == 0 && ds_stripe == 0)) by {
            if tidx == idx as int {
                compact_coordinate_injective(fw as usize, px, ps, x as int + 1, s as int + 1);
            }
        }
        assert(tidx == (idx - 1) as int <==> (dx_col == -1 && ds_stripe == 0)) by {
            if tidx == (idx - 1) as int {
                compact_coordinate_injective(fw as usize, px, ps, x as int, s as int + 1);
            }
        }
        assert(tidx == (idx + 1) as int <==> (dx_col == 1 && ds_stripe == 0)) by {
            if tidx == (idx + 1) as int {
                compact_coordinate_injective(fw as usize, px, ps, x as int + 2, s as int + 1);
            }
        }
        assert(tidx == (idx - fw - 1) as int <==> (dx_col == -1 && ds_stripe == -1)) by {
            if tidx == (idx - fw - 1) as int {
                compact_coordinate_injective(fw as usize, px, ps, x as int, s as int);
            }
        }
        assert(tidx == (idx - fw) as int <==> (dx_col == 0 && ds_stripe == -1)) by {
            if tidx == (idx - fw) as int {
                compact_coordinate_injective(fw as usize, px, ps, x as int + 1, s as int);
            }
        }
        assert(tidx == (idx - fw + 1) as int <==> (dx_col == 1 && ds_stripe == -1)) by {
            if tidx == (idx - fw + 1) as int {
                compact_coordinate_injective(fw as usize, px, ps, x as int + 2, s as int);
            }
        }
        assert(tidx == (idx + fw - 1) as int <==> (dx_col == -1 && ds_stripe == 1)) by {
            if tidx == (idx + fw - 1) as int {
                compact_coordinate_injective(fw as usize, px, ps, x as int, s as int + 2);
            }
        }
        assert(tidx == (idx + fw) as int <==> (dx_col == 0 && ds_stripe == 1)) by {
            if tidx == (idx + fw) as int {
                compact_coordinate_injective(fw as usize, px, ps, x as int + 1, s as int + 2);
            }
        }
        assert(tidx == (idx + fw + 1) as int <==> (dx_col == 1 && ds_stripe == 1)) by {
            if tidx == (idx + fw + 1) as int {
                compact_coordinate_injective(fw as usize, px, ps, x as int + 2, s as int + 2);
            }
        }
        assert(0 <= tidx < (fw * fh) as int) by (nonlinear_arith)
            requires 0 <= px < fw, 0 <= ps < fh, tidx == ps * (fw as int) + px;
        let fb = flags_before[tidx];
        let fa = flags_after[tidx];
        let szc = fast_self_zc(r as int);
        let lzc = fast_left_zc(r as int);
        let rzc = fast_right_zc(r as int);
        let ru: u64 = r as u64;
        let is_self = dx_col == 0 && ds_stripe == 0;
        let zc_or: u64 = if -1 <= dx_col <= 1 && -1 <= ds_stripe <= 1 {
            if ds_stripe == 0 {
                if dx_col == 0 { szc }
                else if dx_col == -1 { lzc }
                else { rzc }
            } else if ds_stripe == -1 && r == 0 {
                if dx_col == -1 { 0x0000_8000_0000_0000u64 }
                else if dx_col == 0 { 0x0000_4000_0000_0000u64 }
                else { 0x0000_2000_0000_0000u64 }
            } else if ds_stripe == 1 && r == 3 {
                if dx_col == -1 { 0x0000_0000_0004_0000u64 }
                else if dx_col == 0 { 0x0000_0000_0002_0000u64 }
                else { 0x0000_0000_0001_0000u64 }
            } else { 0u64 }
        } else { 0u64 };
        let low_or: u64 = if is_self {
            (1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 })
        } else { 0u64 };
        assert((zc_or >> 48u64) == 0u64) by (bit_vector)
            requires (szc >> 48u64) == 0u64, (lzc >> 48u64) == 0u64, (rzc >> 48u64) == 0u64,
                zc_or == 0u64 || zc_or == szc || zc_or == lzc || zc_or == rzc
                || zc_or == 0x0000_8000_0000_0000u64 || zc_or == 0x0000_4000_0000_0000u64
                || zc_or == 0x0000_2000_0000_0000u64 || zc_or == 0x0000_0000_0004_0000u64
                || zc_or == 0x0000_0000_0002_0000u64 || zc_or == 0x0000_0000_0001_0000u64;
        assert((low_or >> 48u64) == 0u64) by (bit_vector)
            requires ru < 4u64,
                low_or == (if is_self { (1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 }) } else { 0u64 });
        assert(fa == (fb | low_or | zc_or) && (fa >> 48u64) == 0u64) by (bit_vector)
            requires
                (fb >> 48u64) == 0u64,
                (low_or >> 48u64) == 0u64,
                (zc_or >> 48u64) == 0u64,
                fa == (if is_self { fb | (low_or | zc_or) } else if zc_or != 0u64 { fb | zc_or } else { fb }),
                !is_self ==> low_or == 0u64;
    }

    // 1. Shape: high 16 bits, borders, padding rows
    assert forall|i: int| 0 <= i < (fw * fh) as int implies (#[trigger] flags_after[i] >> 48u64) == 0u64 by {
        lemma_fundamental_div_mod(i, fw as int);
        lemma_mod_bound(i, fw as int);
        let px = i % (fw as int);
        let ps = i / (fw as int);
        assert(0 <= ps < fh) by (nonlinear_arith)
            requires 0 <= i < (fw as int) * (fh as int), i == ps * (fw as int) + px, 0 <= px < fw;
        assert(flags_after[ps * (fw as int) + px] >> 48u64 == 0u64);
    }
    assert forall|px: int, ps: int| 0 <= px < fw && 0 <= ps < fh
        && (px == 0 || px == w + 1 || ps == 0 || ps == sh + 1)
        implies (#[trigger] flags_after[ps * (fw as int) + px] & 0xffffu64) == 0u64 by {
        let tidx = ps * (fw as int) + px;
        assert(px != x as int + 1 || ps != s as int + 1);
        let fb = flags_before[tidx];
        let fa = flags_after[tidx];
        let lzc = fast_left_zc(r as int);
        let rzc = fast_right_zc(r as int);
        let dx_col = px - (x as int + 1);
        let ds_stripe = ps - (s as int + 1);
        let zc_or: u64 = if -1 <= dx_col <= 1 && -1 <= ds_stripe <= 1 {
            if ds_stripe == 0 {
                if dx_col == 0 { fast_self_zc(r as int) }
                else if dx_col == -1 { fast_left_zc(r as int) }
                else { fast_right_zc(r as int) }
            } else if ds_stripe == -1 && r == 0 {
                if dx_col == -1 { 0x0000_8000_0000_0000u64 }
                else if dx_col == 0 { 0x0000_4000_0000_0000u64 }
                else { 0x0000_2000_0000_0000u64 }
            } else if ds_stripe == 1 && r == 3 {
                if dx_col == -1 { 0x0000_0000_0004_0000u64 }
                else if dx_col == 0 { 0x0000_0000_0002_0000u64 }
                else { 0x0000_0000_0001_0000u64 }
            } else { 0u64 }
        } else { 0u64 };
        assert(fa == (fb | 0u64 | zc_or));
        assert((fb & 0xffffu64) == 0u64);
        assert((fa & 0xffffu64) == 0u64) by (bit_vector)
            requires (fb & 0xffffu64) == 0u64,
                fa == (fb | 0u64 | zc_or),
                (zc_or == 0u64
                || zc_or == lzc
                || zc_or == rzc
                || zc_or == 0x0000_8000_0000_0000u64
                || zc_or == 0x0000_4000_0000_0000u64
                || zc_or == 0x0000_2000_0000_0000u64
                || zc_or == 0x0000_0000_0004_0000u64
                || zc_or == 0x0000_0000_0002_0000u64
                || zc_or == 0x0000_0000_0001_0000u64),
                (lzc & 0xffffu64) == 0u64,
                (rzc & 0xffffu64) == 0u64;
    }
    assert forall|tx: int, ts: int| 0 <= tx < w && 0 <= ts < sh
        implies {
            let f = #[trigger] flags_after[fast_flag_idx(fw, tx, ts)];
            forall|tr: int| 0 <= tr < 4 && 4 * ts + tr >= h ==>
                !fast_sig_bit(f, tr) && !fast_vis_bit(f, tr) && !fast_ref_bit(f, tr) && !fast_sign_bit(f, tr)
        } by {
        let tidx = fast_flag_idx(fw, tx, ts);
        let px = tx + 1;
        let ps = ts + 1;
        let dx_col = px - (x as int + 1);
        let ds_stripe = ps - (s as int + 1);
        let fb = flags_before[tidx];
        let fa = flags_after[tidx];
        let szc = fast_self_zc(r as int);
        let lzc = fast_left_zc(r as int);
        let rzc = fast_right_zc(r as int);
        let zc_or: u64 = if -1 <= dx_col <= 1 && -1 <= ds_stripe <= 1 {
            if ds_stripe == 0 {
                if dx_col == 0 { szc } else if dx_col == -1 { lzc } else { rzc }
            } else if ds_stripe == -1 && r == 0 {
                if dx_col == -1 { 0x0000_8000_0000_0000u64 }
                else if dx_col == 0 { 0x0000_4000_0000_0000u64 }
                else { 0x0000_2000_0000_0000u64 }
            } else if ds_stripe == 1 && r == 3 {
                if dx_col == -1 { 0x0000_0000_0004_0000u64 }
                else if dx_col == 0 { 0x0000_0000_0002_0000u64 }
                else { 0x0000_0000_0001_0000u64 }
            } else { 0u64 }
        } else { 0u64 };
        let ru: u64 = r as u64;
        let low_or: u64 = if dx_col == 0 && ds_stripe == 0 {
            (1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 })
        } else { 0u64 };
        assert(tidx == ps * (fw as int) + px);
        assert(fa == (fb | low_or | zc_or));
        assert forall|tr: int| 0 <= tr < 4 && 4 * ts + tr >= h implies
            !fast_sig_bit(flags_after[tidx], tr) && !fast_vis_bit(flags_after[tidx], tr)
            && !fast_ref_bit(flags_after[tidx], tr) && !fast_sign_bit(flags_after[tidx], tr) by {
            assert(!fast_sig_bit(fb, tr) && !fast_vis_bit(fb, tr) && !fast_ref_bit(fb, tr) && !fast_sign_bit(fb, tr));
            let tru: u64 = tr as u64;
            if tx == x as int && ts == s as int {
                assert(tr != r as int);
                assert(
                    (fa & (1u64 << tru)) == 0u64
                    && (fa & (1u64 << (4u64 + tru))) == 0u64
                    && (fa & (1u64 << (8u64 + tru))) == 0u64
                    && (fa & (1u64 << (12u64 + tru))) == 0u64
                ) by (bit_vector)
                    requires ru < 4u64, tru < 4u64, tru != ru,
                        (fb & (1u64 << tru)) == 0u64,
                        (fb & (1u64 << (4u64 + tru))) == 0u64,
                        (fb & (1u64 << (8u64 + tru))) == 0u64,
                        (fb & (1u64 << (12u64 + tru))) == 0u64,
                        (szc & 0xffffu64) == 0u64,
                        low_or == ((1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 })),
                        fa == (fb | low_or | szc);
            } else {
                assert((fa & 0xffffu64) == (fb & 0xffffu64)) by (bit_vector)
                    requires
                        fa == (fb | 0u64 | zc_or),
                        (zc_or == 0u64 || zc_or == lzc || zc_or == rzc
                        || zc_or == 0x0000_8000_0000_0000u64 || zc_or == 0x0000_4000_0000_0000u64
                        || zc_or == 0x0000_2000_0000_0000u64 || zc_or == 0x0000_0000_0004_0000u64
                        || zc_or == 0x0000_0000_0002_0000u64 || zc_or == 0x0000_0000_0001_0000u64),
                        (lzc & 0xffffu64) == 0u64,
                        (rzc & 0xffffu64) == 0u64;
                assert(
                    (fa & (1u64 << tru)) == 0u64
                    && (fa & (1u64 << (4u64 + tru))) == 0u64
                    && (fa & (1u64 << (8u64 + tru))) == 0u64
                    && (fa & (1u64 << (12u64 + tru))) == 0u64
                ) by (bit_vector)
                    requires tru < 4u64, (fa & 0xffffu64) == (fb & 0xffffu64),
                        (fb & (1u64 << tru)) == 0u64,
                        (fb & (1u64 << (4u64 + tru))) == 0u64,
                        (fb & (1u64 << (8u64 + tru))) == 0u64,
                        (fb & (1u64 << (12u64 + tru))) == 0u64;
            }
        }
    }

    // 2. VIS bit preservation
    assert forall|tx: int, ts: int| 0 <= tx < w && 0 <= ts < sh implies
        (#[trigger] flags_after[fast_flag_idx(fw, tx, ts)] & 0xf0u64)
        == (flags_before[fast_flag_idx(fw, tx, ts)] & 0xf0u64) by {
        let tidx = fast_flag_idx(fw, tx, ts);
        let px = tx + 1;
        let ps = ts + 1;
        let dx_col = px - (x as int + 1);
        let ds_stripe = ps - (s as int + 1);
        let fb = flags_before[tidx];
        let fa = flags_after[tidx];
        let ru: u64 = r as u64;
        let szc = fast_self_zc(r as int);
        let lzc = fast_left_zc(r as int);
        let rzc = fast_right_zc(r as int);
        let zc_or: u64 = if -1 <= dx_col <= 1 && -1 <= ds_stripe <= 1 {
            if ds_stripe == 0 {
                if dx_col == 0 { szc } else if dx_col == -1 { lzc } else { rzc }
            } else if ds_stripe == -1 && r == 0 {
                if dx_col == -1 { 0x0000_8000_0000_0000u64 }
                else if dx_col == 0 { 0x0000_4000_0000_0000u64 }
                else { 0x0000_2000_0000_0000u64 }
            } else if ds_stripe == 1 && r == 3 {
                if dx_col == -1 { 0x0000_0000_0004_0000u64 }
                else if dx_col == 0 { 0x0000_0000_0002_0000u64 }
                else { 0x0000_0000_0001_0000u64 }
            } else { 0u64 }
        } else { 0u64 };
        let low_or: u64 = if dx_col == 0 && ds_stripe == 0 {
            (1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 })
        } else { 0u64 };
        assert(tidx == ps * (fw as int) + px);
        assert(fa == (fb | low_or | zc_or));
        assert((fa & 0xf0u64) == (fb & 0xf0u64)) by (bit_vector)
            requires ru < 4u64,
                fa == (fb | low_or | zc_or),
                (low_or == 0u64 || low_or == ((1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 }))),
                (zc_or == 0u64 || zc_or == szc || zc_or == lzc || zc_or == rzc
                || zc_or == 0x0000_8000_0000_0000u64 || zc_or == 0x0000_4000_0000_0000u64
                || zc_or == 0x0000_2000_0000_0000u64 || zc_or == 0x0000_0000_0004_0000u64
                || zc_or == 0x0000_0000_0002_0000u64 || zc_or == 0x0000_0000_0001_0000u64),
                (szc & 0xffffu64) == 0u64,
                (lzc & 0xffffu64) == 0u64,
                (rzc & 0xffffu64) == 0u64;
    }

    // 3. Per-cell match with plane_after
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags_after[fast_flag_idx(fw, tx, ts)];
        let c = #[trigger] plane_after.coefficients[ty * (w as int) + tx];
        fast_sig_bit(f, tr) == c.significant
            && fast_ref_bit(f, tr) == c.refined
            && fast_sign_bit(f, tr) == (c.significant && c.negative)
            && fast_cell_mag_ok(mag_after[ty * (w as int) + tx], c)
            && (forall|d: u32| d < 8u32 ==>
                (((fast_zc_mask(f, tr) >> (d as u8)) & 1u8) != 0u8)
                == match #[trigger] compact_neighbor_index(w, h, tx, ty, d) {
                    None => false,
                    Some(j) => plane_after.coefficients[j].significant,
                })
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        let tidx = fast_flag_idx(fw, tx, ts);
        let px = tx + 1;
        let ps = ts + 1;
        let fb = flags_before[tidx];
        let fa = flags_after[tidx];
        let cell_i = ty * (w as int) + tx;
        assert(0 <= cell_i < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h, cell_i == ty * (w as int) + tx;
        let dx_col = tx - (x as int);
        let ds_stripe = ts - (s as int);
        let ru: u64 = r as u64;
        let tru: u64 = tr as u64;
        let szc = fast_self_zc(r as int);
        let lzc = fast_left_zc(r as int);
        let rzc = fast_right_zc(r as int);
        let zc_or: u64 = if -1 <= dx_col <= 1 && -1 <= ds_stripe <= 1 {
            if ds_stripe == 0 {
                if dx_col == 0 { szc } else if dx_col == -1 { lzc } else { rzc }
            } else if ds_stripe == -1 && r == 0 {
                if dx_col == -1 { 0x0000_8000_0000_0000u64 }
                else if dx_col == 0 { 0x0000_4000_0000_0000u64 }
                else { 0x0000_2000_0000_0000u64 }
            } else if ds_stripe == 1 && r == 3 {
                if dx_col == -1 { 0x0000_0000_0004_0000u64 }
                else if dx_col == 0 { 0x0000_0000_0002_0000u64 }
                else { 0x0000_0000_0001_0000u64 }
            } else { 0u64 }
        } else { 0u64 };
        let low_or: u64 = if dx_col == 0 && ds_stripe == 0 {
            (1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 })
        } else { 0u64 };
        assert(tidx == ps * (fw as int) + px);
        assert(fa == (fb | low_or | zc_or));
        if tx == x as int && ty == y as int {
            assert(ts == s as int && tr == r as int && cell_i == (y * w + x) as int);
            assert(
                (fa & (1u64 << tru)) != 0u64
                && (fa & (1u64 << (8u64 + tru))) == 0u64
                && ((fa & (1u64 << (12u64 + tru))) != 0u64) == neg
            ) by (bit_vector)
                requires ru < 4u64, tru == ru,
                    (fb & (1u64 << (8u64 + tru))) == 0u64,
                    (fb & (1u64 << (12u64 + tru))) == 0u64,
                    (szc & 0xffffu64) == 0u64,
                    low_or == ((1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 })),
                    fa == (fb | low_or | szc);
        } else {
            assert(cell_i != (y * w + x) as int) by {
                if cell_i == (y * w + x) as int {
                    compact_coordinate_injective(w, tx, ty, x as int, y as int);
                }
            }
            assert(plane_after.coefficients[cell_i] == plane_before.coefficients[cell_i]);
            assert(mag_after[cell_i] == mag_before[cell_i]);
            if tx == x as int && ts == s as int {
                assert(tr != r as int);
                assert(
                    ((fa & (1u64 << tru)) != 0u64) == ((fb & (1u64 << tru)) != 0u64)
                    && ((fa & (1u64 << (8u64 + tru))) != 0u64) == ((fb & (1u64 << (8u64 + tru))) != 0u64)
                    && ((fa & (1u64 << (12u64 + tru))) != 0u64) == ((fb & (1u64 << (12u64 + tru))) != 0u64)
                ) by (bit_vector)
                    requires ru < 4u64, tru < 4u64, tru != ru,
                        (szc & 0xffffu64) == 0u64,
                        low_or == ((1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 })),
                        fa == (fb | low_or | szc);
            } else {
                assert((fa & 0xffffu64) == (fb & 0xffffu64)) by (bit_vector)
                    requires
                        fa == (fb | 0u64 | zc_or),
                        (zc_or == 0u64 || zc_or == lzc || zc_or == rzc
                        || zc_or == 0x0000_8000_0000_0000u64 || zc_or == 0x0000_4000_0000_0000u64
                        || zc_or == 0x0000_2000_0000_0000u64 || zc_or == 0x0000_0000_0004_0000u64
                        || zc_or == 0x0000_0000_0002_0000u64 || zc_or == 0x0000_0000_0001_0000u64),
                        (lzc & 0xffffu64) == 0u64,
                        (rzc & 0xffffu64) == 0u64;
                assert(
                    ((fa & (1u64 << tru)) != 0u64) == ((fb & (1u64 << tru)) != 0u64)
                    && ((fa & (1u64 << (8u64 + tru))) != 0u64) == ((fb & (1u64 << (8u64 + tru))) != 0u64)
                    && ((fa & (1u64 << (12u64 + tru))) != 0u64) == ((fb & (1u64 << (12u64 + tru))) != 0u64)
                ) by (bit_vector)
                    requires tru < 4u64, (fa & 0xffffu64) == (fb & 0xffffu64);
            }
        }
        assert forall|d: u32| d < 8u32 implies
            (((fast_zc_mask(fa, tr) >> (d as u8)) & 1u8) != 0u8)
            == match #[trigger] compact_neighbor_index(w, h, tx, ty, d) {
                None => false,
                Some(j) => plane_after.coefficients[j].significant,
            } by {
            let nb = compact_neighbor_index(w, h, tx, ty, d);
            let nb_is_marked = nb == Some((y * w + x) as int);
            assert(nb_is_marked == ((tx + compact_dx(d) == x as int) && (ty + compact_dy(d) == y as int))) by {
                if nb_is_marked {
                    compact_coordinate_injective(w, tx + compact_dx(d), ty + compact_dy(d), x as int, y as int);
                }
            }
            if -1 <= dx_col <= 1 && -1 <= ds_stripe <= 1 {
                fast_mark_zc_bit_char(r as int, dx_col, ds_stripe, tr, d);
                let sh_tr: u64 = (16u64 + 8u64 * tru) as u64;
                assert((((fa >> sh_tr) & 0xffu64) as u8) == ((((fb | zc_or) >> sh_tr) & 0xffu64) as u8)) by (bit_vector)
                    requires ru < 4u64, tru < 4u64, sh_tr == (16u64 + 8u64 * tru),
                        fa == (fb | low_or | zc_or),
                        low_or == 0u64 || low_or == ((1u64 << ru) | (if neg { 1u64 << (12u64 + ru) } else { 0u64 }));
                assert((zc_or >> 48u64) == 0u64) by (bit_vector)
                    requires (szc >> 48u64) == 0u64, (lzc >> 48u64) == 0u64, (rzc >> 48u64) == 0u64,
                        zc_or == 0u64 || zc_or == szc || zc_or == lzc || zc_or == rzc
                        || zc_or == 0x0000_8000_0000_0000u64 || zc_or == 0x0000_4000_0000_0000u64
                        || zc_or == 0x0000_2000_0000_0000u64 || zc_or == 0x0000_0000_0004_0000u64
                        || zc_or == 0x0000_0000_0002_0000u64 || zc_or == 0x0000_0000_0001_0000u64;
                fast_zc_bit_test(fb, zc_or, tr, d);
                assert((tx + compact_dx(d) == x as int) == (dx_col + compact_dx(d) == 0));
                assert((ty + compact_dy(d) == y as int) == (4 * ds_stripe + tr + compact_dy(d) == r as int));
            } else {
                assert(fa == fb) by (bit_vector)
                    requires fa == (fb | 0u64 | 0u64);
                assert(!nb_is_marked) by {
                    assert(-1 <= compact_dx(d) <= 1 && -1 <= compact_dy(d) <= 1);
                    if tx + compact_dx(d) == x as int && ty + compact_dy(d) == y as int {
                        assert(-1 <= dx_col <= 1);
                        assert(-1 <= ds_stripe <= 1);
                    }
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_budget_bounds_work(passes: u32, count: usize, max_work: u64)
    requires
        passes > 0 && passes <= 91u32,
        count > 0 && count <= 4096usize,
        (passes as u64) * (count as u64) * 34u64 + 64u64 <= max_work,
    ensures
        (passes as u64) * (count as u64) * 34u64 + 64u64 <= 12_673_088u64,
        (passes as u64) * (count as u64) * 34u64 + 64u64 < (u64::MAX),
{
    assert((passes as u64) * (count as u64) * 34u64 + 64u64 <= 91u64 * 4096u64 * 34u64 + 64u64) by (nonlinear_arith)
        requires passes <= 91u32, count <= 4096usize;
}

#[verifier::spinoff_prover]
proof fn fast_sigprop_skip_cell(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    frame: Part1LegacyFrame,
    x: usize,
    s: usize,
    r: usize,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, frame.plane),
        x < w,
        r < 4,
        4 * s + r < h,
        frame.statistics.coefficients_scanned as nat + 1 <= u32::MAX,
        ({
            let f = flags[fast_flag_idx(w + 2, x as int, s as int)];
            let cm: u8 = if causal && r == 3 { 0x1fu8 } else { 0xffu8 };
            fast_sig_bit(f, r as int) || (fast_zc_mask(f, r as int) & cm) == 0u8
        }),
    ensures
        part1_legacy_cell(frame, x as u16, (4 * s + r) as u16, orientation, causal, 0u8)
            == (Ok::<(), crate::DecodeError>(()), Part1LegacyFrame {
                statistics: crate::tier1::Tier1PassStatistics {
                    coefficients_scanned: (frame.statistics.coefficients_scanned + 1u32) as u32,
                    ..frame.statistics
                },
                ..frame
            }),
{
    let y = 4 * s + r;
    assert(y < 4096);
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let _c = frame.plane.coefficients[y * w + x];
    assert(tier1_raw_plane_index(frame.plane, x as u16, y as u16) == Ok((y * w + x) as usize));
    fast_zc_matches_ht_neighbors(w, h, flags, mag, frame.plane, x, y as usize, causal);
    reveal(part1_legacy_sig_cell);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_sigprop_skip_column(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    frame: Part1LegacyFrame,
    x: usize,
    s: usize,
    rows: usize,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, frame.plane),
        fast_vis_match_state(w, h, flags, frame.plane, frame.state),
        x < w,
        0 < rows && rows <= 4,
        4 * s + rows <= h,
        frame.statistics.coefficients_scanned as nat + rows as nat <= u32::MAX,
        ({
            let f = flags[fast_flag_idx(w + 2, x as int, s as int)];
            let row_mask: u64 = if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 };
            let zc_all: u64 = if rows == 4 {
                if causal { 0x0000_1fff_ffff_0000u64 } else { 0x0000_ffff_ffff_0000u64 }
            } else if rows == 3 {
                0x0000_00ff_ffff_0000u64
            } else if rows == 2 {
                0x0000_0000_ffff_0000u64
            } else {
                0x0000_0000_00ff_0000u64
            };
            (f & zc_all) == 0u64 || (f & row_mask) == row_mask
        }),
    ensures
        part1_legacy_rows(frame, x as u16, (4 * s) as u16, 0, rows as nat, orientation, causal, 0u8)
            == (Ok::<(), crate::DecodeError>(()), Part1LegacyFrame {
                statistics: crate::tier1::Tier1PassStatistics {
                    coefficients_scanned: (frame.statistics.coefficients_scanned + rows as u32) as u32,
                    ..frame.statistics
                },
                ..frame
            }),
{
    let fw = w + 2;
    let f = flags[fast_flag_idx(fw, x as int, s as int)];
    let row_mask: u64 = if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 };
    let zc_all: u64 = if rows == 4 {
        if causal { 0x0000_1fff_ffff_0000u64 } else { 0x0000_ffff_ffff_0000u64 }
    } else if rows == 3 {
        0x0000_00ff_ffff_0000u64
    } else if rows == 2 {
        0x0000_0000_ffff_0000u64
    } else {
        0x0000_0000_00ff_0000u64
    };
    let rowsu: u64 = rows as u64;
    assert(4 * s + rows <= 4096);
    reveal_with_fuel(part1_legacy_rows, 5);
    assert(((f & (1u64 << 0u64)) != 0u64) || ((((f >> 16u64) & 0xffu64) as u8) & 0xffu8) == 0u8) by (bit_vector)
        requires 1u64 <= rowsu, rowsu <= 4u64,
            row_mask == (if rowsu == 4u64 { 0xfu64 } else if rowsu == 3u64 { 0x7u64 } else if rowsu == 2u64 { 0x3u64 } else { 0x1u64 }),
            zc_all == (if rowsu == 4u64 { if causal { 0x0000_1fff_ffff_0000u64 } else { 0x0000_ffff_ffff_0000u64 } } else if rowsu == 3u64 { 0x0000_00ff_ffff_0000u64 } else if rowsu == 2u64 { 0x0000_0000_ffff_0000u64 } else { 0x0000_0000_00ff_0000u64 }),
            (f & zc_all) == 0u64 || (f & row_mask) == row_mask;
    fast_sigprop_skip_cell(w, h, flags, mag, frame, x, s, 0, orientation, causal);
    let f1 = Part1LegacyFrame {
        statistics: crate::tier1::Tier1PassStatistics {
            coefficients_scanned: (frame.statistics.coefficients_scanned + 1u32) as u32,
            ..frame.statistics
        },
        ..frame
    };
    if rows > 1 {
        assert(((f & (1u64 << 1u64)) != 0u64) || ((((f >> 24u64) & 0xffu64) as u8) & 0xffu8) == 0u8) by (bit_vector)
            requires 2u64 <= rowsu, rowsu <= 4u64,
                row_mask == (if rowsu == 4u64 { 0xfu64 } else if rowsu == 3u64 { 0x7u64 } else { 0x3u64 }),
                zc_all == (if rowsu == 4u64 { if causal { 0x0000_1fff_ffff_0000u64 } else { 0x0000_ffff_ffff_0000u64 } } else if rowsu == 3u64 { 0x0000_00ff_ffff_0000u64 } else { 0x0000_0000_ffff_0000u64 }),
                (f & zc_all) == 0u64 || (f & row_mask) == row_mask;
        fast_sigprop_skip_cell(w, h, flags, mag, f1, x, s, 1, orientation, causal);
        let f2 = Part1LegacyFrame {
            statistics: crate::tier1::Tier1PassStatistics {
                coefficients_scanned: (frame.statistics.coefficients_scanned + 2u32) as u32,
                ..frame.statistics
            },
            ..frame
        };
        if rows > 2 {
            assert(((f & (1u64 << 2u64)) != 0u64) || ((((f >> 32u64) & 0xffu64) as u8) & 0xffu8) == 0u8) by (bit_vector)
                requires 3u64 <= rowsu, rowsu <= 4u64,
                    row_mask == (if rowsu == 4u64 { 0xfu64 } else { 0x7u64 }),
                    zc_all == (if rowsu == 4u64 { if causal { 0x0000_1fff_ffff_0000u64 } else { 0x0000_ffff_ffff_0000u64 } } else { 0x0000_00ff_ffff_0000u64 }),
                    (f & zc_all) == 0u64 || (f & row_mask) == row_mask;
            fast_sigprop_skip_cell(w, h, flags, mag, f2, x, s, 2, orientation, causal);
            let f3 = Part1LegacyFrame {
                statistics: crate::tier1::Tier1PassStatistics {
                    coefficients_scanned: (frame.statistics.coefficients_scanned + 3u32) as u32,
                    ..frame.statistics
                },
                ..frame
            };
            if rows > 3 {
                let cm: u8 = if causal { 0x1fu8 } else { 0xffu8 };
                assert(((f & (1u64 << 3u64)) != 0u64) || ((((f >> 40u64) & 0xffu64) as u8) & cm) == 0u8) by (bit_vector)
                    requires rowsu == 4u64, row_mask == 0xfu64,
                        cm == (if causal { 0x1fu8 } else { 0xffu8 }),
                        zc_all == (if causal { 0x0000_1fff_ffff_0000u64 } else { 0x0000_ffff_ffff_0000u64 }),
                        (f & zc_all) == 0u64 || (f & row_mask) == row_mask;
                fast_sigprop_skip_cell(w, h, flags, mag, f3, x, s, 3, orientation, causal);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn fast_magref_skip_cell(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    frame: Part1LegacyFrame,
    x: usize,
    s: usize,
    r: usize,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, frame.plane),
        fast_vis_match_state(w, h, flags, frame.plane, frame.state),
        x < w,
        r < 4,
        4 * s + r < h,
        frame.statistics.coefficients_scanned as nat + 1 <= u32::MAX,
        ({
            let f = flags[fast_flag_idx(w + 2, x as int, s as int)];
            !(fast_sig_bit(f, r as int) && !fast_vis_bit(f, r as int))
        }),
    ensures
        part1_legacy_cell(frame, x as u16, (4 * s + r) as u16, crate::tier1::SubbandOrientation::Ll, causal, 1u8)
            == (Ok::<(), crate::DecodeError>(()), Part1LegacyFrame {
                statistics: crate::tier1::Tier1PassStatistics {
                    coefficients_scanned: (frame.statistics.coefficients_scanned + 1u32) as u32,
                    ..frame.statistics
                },
                ..frame
            }),
{
    let y = 4 * s + r;
    assert(y < 4096);
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let _c = frame.plane.coefficients[y * w + x];
    let _v = frame.state.significance_visited[y * w + x];
    assert(tier1_raw_plane_index(frame.plane, x as u16, y as u16) == Ok((y * w + x) as usize));
    reveal(part1_legacy_mag_cell);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_magref_skip_column(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    frame: Part1LegacyFrame,
    x: usize,
    s: usize,
    rows: usize,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, frame.plane),
        fast_vis_match_state(w, h, flags, frame.plane, frame.state),
        x < w,
        0 < rows && rows <= 4,
        4 * s + rows <= h,
        frame.statistics.coefficients_scanned as nat + rows as nat <= u32::MAX,
        ({
            let f = flags[fast_flag_idx(w + 2, x as int, s as int)];
            let row_mask: u64 = if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 };
            (f & !(f >> 4u64) & row_mask) == 0u64
        }),
    ensures
        part1_legacy_rows(frame, x as u16, (4 * s) as u16, 0, rows as nat, crate::tier1::SubbandOrientation::Ll, causal, 1u8)
            == (Ok::<(), crate::DecodeError>(()), Part1LegacyFrame {
                statistics: crate::tier1::Tier1PassStatistics {
                    coefficients_scanned: (frame.statistics.coefficients_scanned + rows as u32) as u32,
                    ..frame.statistics
                },
                ..frame
            }),
{
    let fw = w + 2;
    let f = flags[fast_flag_idx(fw, x as int, s as int)];
    let row_mask: u64 = if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 };
    let rowsu: u64 = rows as u64;
    assert(4 * s + rows <= 4096);
    reveal_with_fuel(part1_legacy_rows, 5);
    assert(!((f & (1u64 << 0u64)) != 0u64 && (f & (1u64 << 4u64)) == 0u64)) by (bit_vector)
        requires 1u64 <= rowsu, rowsu <= 4u64,
            row_mask == (if rowsu == 4u64 { 0xfu64 } else if rowsu == 3u64 { 0x7u64 } else if rowsu == 2u64 { 0x3u64 } else { 0x1u64 }),
            (f & !(f >> 4u64) & row_mask) == 0u64;
    fast_magref_skip_cell(w, h, flags, mag, frame, x, s, 0, causal);
    let f1 = Part1LegacyFrame {
        statistics: crate::tier1::Tier1PassStatistics {
            coefficients_scanned: (frame.statistics.coefficients_scanned + 1u32) as u32,
            ..frame.statistics
        },
        ..frame
    };
    if rows > 1 {
        assert(!((f & (1u64 << 1u64)) != 0u64 && (f & (1u64 << 5u64)) == 0u64)) by (bit_vector)
            requires 2u64 <= rowsu, rowsu <= 4u64,
                row_mask == (if rowsu == 4u64 { 0xfu64 } else if rowsu == 3u64 { 0x7u64 } else { 0x3u64 }),
                (f & !(f >> 4u64) & row_mask) == 0u64;
        fast_magref_skip_cell(w, h, flags, mag, f1, x, s, 1, causal);
        let f2 = Part1LegacyFrame {
            statistics: crate::tier1::Tier1PassStatistics {
                coefficients_scanned: (frame.statistics.coefficients_scanned + 2u32) as u32,
                ..frame.statistics
            },
            ..frame
        };
        if rows > 2 {
            assert(!((f & (1u64 << 2u64)) != 0u64 && (f & (1u64 << 6u64)) == 0u64)) by (bit_vector)
                requires 3u64 <= rowsu, rowsu <= 4u64,
                    row_mask == (if rowsu == 4u64 { 0xfu64 } else { 0x7u64 }),
                    (f & !(f >> 4u64) & row_mask) == 0u64;
            fast_magref_skip_cell(w, h, flags, mag, f2, x, s, 2, causal);
            let f3 = Part1LegacyFrame {
                statistics: crate::tier1::Tier1PassStatistics {
                    coefficients_scanned: (frame.statistics.coefficients_scanned + 3u32) as u32,
                    ..frame.statistics
                },
                ..frame
            };
            if rows > 3 {
                assert(!((f & (1u64 << 3u64)) != 0u64 && (f & (1u64 << 7u64)) == 0u64)) by (bit_vector)
                    requires rowsu == 4u64, row_mask == 0xfu64,
                        (f & !(f >> 4u64) & row_mask) == 0u64;
                fast_magref_skip_cell(w, h, flags, mag, f3, x, s, 3, causal);
            }
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_cleanup_skip_column(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    frame: Part1LegacyFrame,
    x: usize,
    s: usize,
    rows: usize,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        fast_flags_match_plane(w, h, flags, mag, frame.plane),
        fast_vis_match_cleanup(w, h, flags, frame.state, s as int, x as int),
        x < w,
        0 < rows && rows <= 4,
        4 * s + rows <= h,
        frame.statistics.coefficients_scanned as nat + rows as nat <= u32::MAX,
        ({
            let f = flags[fast_flag_idx(w + 2, x as int, s as int)];
            let row_mask: u64 = if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 };
            (!(f | (f >> 4u64)) & row_mask) == 0u64
        }),
    ensures
        part1_legacy_rows(frame, x as u16, (4 * s) as u16, 0, rows as nat, orientation, causal, 2u8)
            == (Ok::<(), crate::DecodeError>(()), Part1LegacyFrame {
                statistics: crate::tier1::Tier1PassStatistics {
                    coefficients_scanned: (frame.statistics.coefficients_scanned + rows as u32) as u32,
                    ..frame.statistics
                },
                ..frame
            }),
{
    let fw = w + 2;
    let f = flags[fast_flag_idx(fw, x as int, s as int)];
    let row_mask: u64 = if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 };
    let rowsu: u64 = rows as u64;
    assert(4 * s + rows <= 4096);
    reveal(part1_legacy_cleanup_cell);
    reveal_with_fuel(part1_legacy_rows, 5);
    assert((f & (1u64 << 0u64)) != 0u64 || (f & (1u64 << 4u64)) != 0u64) by (bit_vector)
        requires 1u64 <= rowsu, rowsu <= 4u64,
            row_mask == (if rowsu == 4u64 { 0xfu64 } else if rowsu == 3u64 { 0x7u64 } else if rowsu == 2u64 { 0x3u64 } else { 0x1u64 }),
            (!(f | (f >> 4u64)) & row_mask) == 0u64;
    assert((4 * s + 0) * w + x < w * h) by (nonlinear_arith) requires x < w, 4 * s + rows <= h, rows >= 1;
    let _c0 = frame.plane.coefficients[(4 * s + 0) * w + x];
    let _v0 = frame.state.significance_visited[(4 * s + 0) * w + x];
    assert(tier1_raw_plane_index(frame.plane, x as u16, (4 * s + 0) as u16) == Ok(((4 * s + 0) * w + x) as usize));
    if rows > 1 {
        assert((f & (1u64 << 1u64)) != 0u64 || (f & (1u64 << 5u64)) != 0u64) by (bit_vector)
            requires 2u64 <= rowsu, rowsu <= 4u64,
                row_mask == (if rowsu == 4u64 { 0xfu64 } else if rowsu == 3u64 { 0x7u64 } else { 0x3u64 }),
                (!(f | (f >> 4u64)) & row_mask) == 0u64;
        assert((4 * s + 1) * w + x < w * h) by (nonlinear_arith) requires x < w, 4 * s + rows <= h, rows > 1;
        let _c1 = frame.plane.coefficients[(4 * s + 1) * w + x];
        let _v1 = frame.state.significance_visited[(4 * s + 1) * w + x];
        assert(tier1_raw_plane_index(frame.plane, x as u16, (4 * s + 1) as u16) == Ok(((4 * s + 1) * w + x) as usize));
    }
    if rows > 2 {
        assert((f & (1u64 << 2u64)) != 0u64 || (f & (1u64 << 6u64)) != 0u64) by (bit_vector)
            requires 3u64 <= rowsu, rowsu <= 4u64,
                row_mask == (if rowsu == 4u64 { 0xfu64 } else { 0x7u64 }),
                (!(f | (f >> 4u64)) & row_mask) == 0u64;
        assert((4 * s + 2) * w + x < w * h) by (nonlinear_arith) requires x < w, 4 * s + rows <= h, rows > 2;
        let _c2 = frame.plane.coefficients[(4 * s + 2) * w + x];
        let _v2 = frame.state.significance_visited[(4 * s + 2) * w + x];
        assert(tier1_raw_plane_index(frame.plane, x as u16, (4 * s + 2) as u16) == Ok(((4 * s + 2) * w + x) as usize));
    }
    if rows > 3 {
        assert((f & (1u64 << 3u64)) != 0u64 || (f & (1u64 << 7u64)) != 0u64) by (bit_vector)
            requires rowsu == 4u64, row_mask == 0xfu64,
                (!(f | (f >> 4u64)) & row_mask) == 0u64;
        assert((4 * s + 3) * w + x < w * h) by (nonlinear_arith) requires x < w, 4 * s + rows <= h, rows > 3;
        let _c3 = frame.plane.coefficients[(4 * s + 3) * w + x];
        let _v3 = frame.state.significance_visited[(4 * s + 3) * w + x];
        assert(tier1_raw_plane_index(frame.plane, x as u16, (4 * s + 3) as u16) == Ok(((4 * s + 3) * w + x) as usize));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_magref_cell_preserves_plane(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    flags_after: Seq<u64>,
    mag_before: Seq<u32>,
    mag_after: Seq<u32>,
    plane_before: Tier1RawPlane,
    x: usize,
    s: usize,
    r: usize,
    bp: u16,
    bit: bool,
)
    requires
        fast_flags_match_plane(w, h, flags_before, mag_before, plane_before),
        x < w,
        r < 4,
        4 * s + r < h,
        bp < 30u16,
        plane_before.coefficients[(4 * s + r) * w + x].significant,
        plane_before.coefficients[(4 * s + r) * w + x].legacy_bitplane == Some((bp + 1) as u16),
        ({
            let fw = w + 2;
            let idx = (s + 1) * fw + (x + 1);
            flags_after == flags_before.update(idx as int, flags_before[idx as int] | (1u64 << ((8 + r) as u64)))
        }),
        ({
            let y = 4 * s + r;
            let half: u32 = 1u32 << (bp as u32);
            let old_m = mag_before[(y * w + x) as int];
            let new_m = if bit { old_m.wrapping_add(half) } else { old_m.wrapping_sub(half) };
            mag_after == mag_before.update((y * w + x) as int, new_m)
        }),
    ensures
        ({
            let y = 4 * s + r;
            let refined = part1_legacy_refine(plane_before, x as u16, y as u16, bp, bit);
            refined.0 == Ok::<(), crate::DecodeError>(())
                && fast_flags_match_plane(w, h, flags_after, mag_after, refined.1)
                && (forall|tx: int, ts: int| 0 <= tx < w && 0 <= ts < (h + 3) / 4 ==>
                    (#[trigger] flags_after[fast_flag_idx(w + 2, tx, ts)] & 0xf0u64)
                    == (flags_before[fast_flag_idx(w + 2, tx, ts)] & 0xf0u64))
        }),
{
    let sh = (h + 3) / 4;
    let fw = w + 2;
    let fh = sh + 2;
    let y = 4 * s + r;
    fast_idx_bounds(w, h, x, s);
    let idx = (s + 1) * fw + (x + 1);
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let c = plane_before.coefficients[y * w + x];
    let old_m = mag_before[(y * w + x) as int];
    fast_magref_mag_ok(old_m, c, bp, bit);
    let new_mag = (c.limbs[0] + if bit { 1u64 << (bp as u64) } else { 0u64 }) as u64;
    let c_next = Tier1RawCoefficient {
        limbs: seq![new_mag, 0u64, 0u64, 0u64, 0u64, 0u64],
        refined: true,
        legacy_bitplane: Some(bp),
        ..c
    };
    crate::proofs::production_impl::production_tier1_value_limbs(c_next.limbs);
    crate::proofs::production_impl::production_magnitude_value_bound(c_next.limbs);
    let refined = part1_legacy_refine(plane_before, x as u16, y as u16, bp, bit);
    assert(tier1_raw_plane_index(plane_before, x as u16, y as u16) == Ok((y * w + x) as usize));
    assert(refined.0 == Ok::<(), crate::DecodeError>(()));
    assert(refined.1.coefficients =~= plane_before.coefficients.update((y * w + x) as int, c_next)) by {
        if !bit {
            assert(c.limbs =~= c_next.limbs);
        }
    }
    let fb = flags_before[idx as int];
    let fa = flags_after[idx as int];
    let ru: u64 = r as u64;
    assert(
        (fa >> 48u64) == 0u64
        && (fa & 0xf0u64) == (fb & 0xf0u64)
        && (fa & 0x0000_ffff_ffff_f0ffu64) == (fb & 0x0000_ffff_ffff_f0ffu64)
        && (fa & (1u64 << (8u64 + ru))) != 0u64
    ) by (bit_vector)
        requires ru < 4u64, (fb >> 48u64) == 0u64, fa == (fb | (1u64 << (8u64 + ru)));
    assert forall|px: int, ps: int| 0 <= px < fw && 0 <= ps < fh
        && (px == 0 || px == w + 1 || ps == 0 || ps == sh + 1)
        implies (#[trigger] flags_after[ps * (fw as int) + px] & 0xffffu64) == 0u64 by {
        let tidx = ps * (fw as int) + px;
        if tidx == idx as int {
            compact_coordinate_injective(fw as usize, px, ps, x as int + 1, s as int + 1);
            assert(false);
        }
    }
    assert forall|tx: int, ts: int| 0 <= tx < w && 0 <= ts < sh
        implies {
            let f = #[trigger] flags_after[fast_flag_idx(fw, tx, ts)];
            forall|tr: int| 0 <= tr < 4 && 4 * ts + tr >= h ==>
                !fast_sig_bit(f, tr) && !fast_vis_bit(f, tr) && !fast_ref_bit(f, tr) && !fast_sign_bit(f, tr)
        } by {
        let tidx = fast_flag_idx(fw, tx, ts);
        if tidx == idx as int {
            compact_coordinate_injective(fw as usize, tx + 1, ts + 1, x as int + 1, s as int + 1);
            assert forall|tr: int| 0 <= tr < 4 && 4 * ts + tr >= h implies
                !fast_sig_bit(fa, tr) && !fast_vis_bit(fa, tr) && !fast_ref_bit(fa, tr) && !fast_sign_bit(fa, tr) by {
                assert(tr != r as int);
                let _fb = flags_before[fast_flag_idx(fw, tx, ts)];
                assert(!fast_sig_bit(fb, tr) && !fast_vis_bit(fb, tr) && !fast_ref_bit(fb, tr) && !fast_sign_bit(fb, tr));
                let tru: u64 = tr as u64;
                assert(
                    (fa & (1u64 << tru)) == 0u64
                    && (fa & (1u64 << (4u64 + tru))) == 0u64
                    && (fa & (1u64 << (8u64 + tru))) == 0u64
                    && (fa & (1u64 << (12u64 + tru))) == 0u64
                ) by (bit_vector)
                    requires ru < 4u64, tru < 4u64, tru != ru, fa == (fb | (1u64 << (8u64 + ru))),
                        (fb & (1u64 << tru)) == 0u64, (fb & (1u64 << (4u64 + tru))) == 0u64,
                        (fb & (1u64 << (8u64 + tru))) == 0u64, (fb & (1u64 << (12u64 + tru))) == 0u64;
            }
        }
    }
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags_after[fast_flag_idx(fw, tx, ts)];
        let cc = #[trigger] refined.1.coefficients[ty * (w as int) + tx];
        fast_sig_bit(f, tr) == cc.significant
            && fast_ref_bit(f, tr) == cc.refined
            && fast_sign_bit(f, tr) == (cc.significant && cc.negative)
            && fast_cell_mag_ok(mag_after[ty * (w as int) + tx], cc)
            && (forall|d: u32| d < 8u32 ==>
                (((fast_zc_mask(f, tr) >> (d as u8)) & 1u8) != 0u8)
                == match #[trigger] compact_neighbor_index(w, h, tx, ty, d) {
                    None => false,
                    Some(j) => refined.1.coefficients[j].significant,
                })
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        let tidx = fast_flag_idx(fw, tx, ts);
        let cell_i = ty * (w as int) + tx;
        assert(0 <= cell_i < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h, cell_i == ty * (w as int) + tx;
        let tru: u64 = tr as u64;
        if tidx == idx as int {
            compact_coordinate_injective(fw as usize, tx + 1, ts + 1, x as int + 1, s as int + 1);
            assert(
                ((fa & (1u64 << tru)) != 0u64) == ((fb & (1u64 << tru)) != 0u64)
                && ((fa & (1u64 << (12u64 + tru))) != 0u64) == ((fb & (1u64 << (12u64 + tru))) != 0u64)
                && ((fa >> (16u64 + 8u64 * tru)) & 0xffu64) == ((fb >> (16u64 + 8u64 * tru)) & 0xffu64)
                && (tru != ru ==> ((fa & (1u64 << (8u64 + tru))) != 0u64) == ((fb & (1u64 << (8u64 + tru))) != 0u64))
            ) by (bit_vector)
                requires ru < 4u64, tru < 4u64, fa == (fb | (1u64 << (8u64 + ru)));
        }
        if cell_i == (y * w + x) as int {
            compact_coordinate_injective(w, tx, ty, x as int, y as int);
        }
        assert forall|d: u32| d < 8u32 implies
            (((fast_zc_mask(flags_after[tidx], tr) >> (d as u8)) & 1u8) != 0u8)
            == match #[trigger] compact_neighbor_index(w, h, tx, ty, d) {
                None => false,
                Some(j) => refined.1.coefficients[j].significant,
            } by {
            match compact_neighbor_index(w, h, tx, ty, d) {
                None => {}
                Some(j) => {
                    assert(refined.1.coefficients[j].significant == plane_before.coefficients[j].significant);
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_set_vis_preserves_plane(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    flags_after: Seq<u64>,
    mag: Seq<u32>,
    plane: Tier1RawPlane,
    state_before: Part1LegacyBitplane,
    x: usize,
    s: usize,
    r: usize,
)
    requires
        fast_flags_match_plane(w, h, flags_before, mag, plane),
        fast_vis_match_state(w, h, flags_before, plane, state_before),
        x < w,
        r < 4,
        4 * s + r < h,
        !plane.coefficients[(4 * s + r) * w + x].significant,
        ({
            let fw = w + 2;
            let idx = (s + 1) * fw + (x + 1);
            flags_after == flags_before.update(idx as int, flags_before[idx as int] | (1u64 << ((4 + r) as u64)))
        }),
    ensures
        ({
            let y = 4 * s + r;
            let state_after = Part1LegacyBitplane {
                significance_visited: state_before.significance_visited.update((y * w + x) as int, true),
                ..state_before
            };
            fast_flags_match_plane(w, h, flags_after, mag, plane)
                && fast_vis_match_state(w, h, flags_after, plane, state_after)
        }),
{
    let sh = (h + 3) / 4;
    let fw = w + 2;
    let fh = sh + 2;
    let y = 4 * s + r;
    fast_idx_bounds(w, h, x, s);
    let idx = (s + 1) * fw + (x + 1);
    let fb = flags_before[idx as int];
    let fa = flags_after[idx as int];
    let ru: u64 = r as u64;
    assert(
        (fa >> 48u64) == 0u64
        && (fa & 0x0000_ffff_ffff_ff0fu64) == (fb & 0x0000_ffff_ffff_ff0fu64)
        && (fa & (1u64 << (4u64 + ru))) != 0u64
    ) by (bit_vector)
        requires ru < 4u64, (fb >> 48u64) == 0u64, fa == (fb | (1u64 << (4u64 + ru)));
    assert forall|px: int, ps: int| 0 <= px < fw && 0 <= ps < fh
        && (px == 0 || px == w + 1 || ps == 0 || ps == sh + 1)
        implies (#[trigger] flags_after[ps * (fw as int) + px] & 0xffffu64) == 0u64 by {
        if ps * (fw as int) + px == idx as int {
            compact_coordinate_injective(fw as usize, px, ps, x as int + 1, s as int + 1);
            assert(false);
        }
    }
    assert forall|tx: int, ts: int| 0 <= tx < w && 0 <= ts < sh
        implies {
            let f = #[trigger] flags_after[fast_flag_idx(fw, tx, ts)];
            forall|tr: int| 0 <= tr < 4 && 4 * ts + tr >= h ==>
                !fast_sig_bit(f, tr) && !fast_vis_bit(f, tr) && !fast_ref_bit(f, tr) && !fast_sign_bit(f, tr)
        } by {
        let tidx = fast_flag_idx(fw, tx, ts);
        if tidx == idx as int {
            compact_coordinate_injective(fw as usize, tx + 1, ts + 1, x as int + 1, s as int + 1);
            assert forall|tr: int| 0 <= tr < 4 && 4 * ts + tr >= h implies
                !fast_sig_bit(fa, tr) && !fast_vis_bit(fa, tr) && !fast_ref_bit(fa, tr) && !fast_sign_bit(fa, tr) by {
                assert(tr != r as int);
                let _fb = flags_before[fast_flag_idx(fw, tx, ts)];
                assert(!fast_sig_bit(fb, tr) && !fast_vis_bit(fb, tr) && !fast_ref_bit(fb, tr) && !fast_sign_bit(fb, tr));
                let tru: u64 = tr as u64;
                assert(
                    (fa & (1u64 << tru)) == 0u64
                    && (fa & (1u64 << (4u64 + tru))) == 0u64
                    && (fa & (1u64 << (8u64 + tru))) == 0u64
                    && (fa & (1u64 << (12u64 + tru))) == 0u64
                ) by (bit_vector)
                    requires ru < 4u64, tru < 4u64, tru != ru, fa == (fb | (1u64 << (4u64 + ru))),
                        (fb & (1u64 << tru)) == 0u64, (fb & (1u64 << (4u64 + tru))) == 0u64,
                        (fb & (1u64 << (8u64 + tru))) == 0u64, (fb & (1u64 << (12u64 + tru))) == 0u64;
            }
        }
    }
    let state_after = Part1LegacyBitplane {
        significance_visited: state_before.significance_visited.update((y * w + x) as int, true),
        ..state_before
    };
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags_after[fast_flag_idx(fw, tx, ts)];
        let c = #[trigger] plane.coefficients[ty * (w as int) + tx];
        fast_sig_bit(f, tr) == c.significant
            && fast_ref_bit(f, tr) == c.refined
            && fast_sign_bit(f, tr) == (c.significant && c.negative)
            && fast_cell_mag_ok(mag[ty * (w as int) + tx], c)
            && (forall|d: u32| d < 8u32 ==>
                (((fast_zc_mask(f, tr) >> (d as u8)) & 1u8) != 0u8)
                == match #[trigger] compact_neighbor_index(w, h, tx, ty, d) {
                    None => false,
                    Some(j) => plane.coefficients[j].significant,
                })
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        let tidx = fast_flag_idx(fw, tx, ts);
        if tidx == idx as int {
            let tru: u64 = tr as u64;
            assert(
                ((fa & (1u64 << tru)) != 0u64) == ((fb & (1u64 << tru)) != 0u64)
                && ((fa & (1u64 << (8u64 + tru))) != 0u64) == ((fb & (1u64 << (8u64 + tru))) != 0u64)
                && ((fa & (1u64 << (12u64 + tru))) != 0u64) == ((fb & (1u64 << (12u64 + tru))) != 0u64)
                && ((fa >> (16u64 + 8u64 * tru)) & 0xffu64) == ((fb >> (16u64 + 8u64 * tru)) & 0xffu64)
            ) by (bit_vector)
                requires ru < 4u64, tru < 4u64, fa == (fb | (1u64 << (4u64 + ru)));
        }
    }
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let f = flags_after[fast_flag_idx(fw, tx, ty / 4)];
        let tr = ty % 4;
        fast_vis_bit(f, tr) == #[trigger] state_after.significance_visited[ty * (w as int) + tx]
            && state_after.significant_before[ty * (w as int) + tx]
                == (plane.coefficients[ty * (w as int) + tx].significant && !state_after.significance_visited[ty * (w as int) + tx])
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        let tidx = fast_flag_idx(fw, tx, ts);
        let cell_i = ty * (w as int) + tx;
        assert(0 <= cell_i < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h, cell_i == ty * (w as int) + tx;
        let _v = state_before.significance_visited[cell_i];
        let _c = plane.coefficients[cell_i];
        if cell_i == (y * w + x) as int {
            compact_coordinate_injective(w, tx, ty, x as int, y as int);
        } else if tidx == idx as int {
            compact_coordinate_injective(fw as usize, tx + 1, ts + 1, x as int + 1, s as int + 1);
            assert(tr != r as int);
            let tru: u64 = tr as u64;
            assert(((fa & (1u64 << (4u64 + tru))) != 0u64) == ((fb & (1u64 << (4u64 + tru))) != 0u64)) by (bit_vector)
                requires ru < 4u64, tru < 4u64, tru != ru, fa == (fb | (1u64 << (4u64 + ru)));
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_clear_vis_col_preserves_plane(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    flags_after: Seq<u64>,
    mag: Seq<u32>,
    plane: Tier1RawPlane,
    state: Part1LegacyBitplane,
    x: usize,
    s: usize,
)
    requires
        fast_flags_match_plane(w, h, flags_before, mag, plane),
        fast_vis_match_cleanup(w, h, flags_before, state, s as int, x as int),
        x < w,
        s < (h + 3) / 4,
        ({
            let fw = w + 2;
            let idx = (s + 1) * fw + (x + 1);
            flags_after == flags_before.update(idx as int, flags_before[idx as int] & 0xffff_ffff_ffff_ff0fu64)
        }),
    ensures
        fast_flags_match_plane(w, h, flags_after, mag, plane),
        fast_vis_match_cleanup(w, h, flags_after, state, s as int, (x + 1) as int),
{
    let sh = (h + 3) / 4;
    let fw = w + 2;
    let fh = sh + 2;
    fast_idx_bounds(w, h, x, s);
    let idx = (s + 1) * fw + (x + 1);
    let fb = flags_before[idx as int];
    let fa = flags_after[idx as int];
    assert(
        (fa >> 48u64) == 0u64
        && (fa & 0xf0u64) == 0u64
        && (fa & 0x0000_ffff_ffff_ff0fu64) == (fb & 0x0000_ffff_ffff_ff0fu64)
    ) by (bit_vector)
        requires (fb >> 48u64) == 0u64, fa == (fb & 0xffff_ffff_ffff_ff0fu64);
    assert forall|px: int, ps: int| 0 <= px < fw && 0 <= ps < fh
        && (px == 0 || px == w + 1 || ps == 0 || ps == sh + 1)
        implies (#[trigger] flags_after[ps * (fw as int) + px] & 0xffffu64) == 0u64 by {
        if ps * (fw as int) + px == idx as int {
            compact_coordinate_injective(fw as usize, px, ps, x as int + 1, s as int + 1);
            assert(false);
        }
    }
    assert forall|tx: int, ts: int| 0 <= tx < w && 0 <= ts < sh
        implies {
            let f = #[trigger] flags_after[fast_flag_idx(fw, tx, ts)];
            forall|tr: int| 0 <= tr < 4 && 4 * ts + tr >= h ==>
                !fast_sig_bit(f, tr) && !fast_vis_bit(f, tr) && !fast_ref_bit(f, tr) && !fast_sign_bit(f, tr)
        } by {
        let tidx = fast_flag_idx(fw, tx, ts);
        if tidx == idx as int {
            compact_coordinate_injective(fw as usize, tx + 1, ts + 1, x as int + 1, s as int + 1);
            let _fb = flags_before[fast_flag_idx(fw, tx, ts)];
            assert forall|tr: int| 0 <= tr < 4 && 4 * ts + tr >= h implies
                !fast_sig_bit(fa, tr) && !fast_vis_bit(fa, tr) && !fast_ref_bit(fa, tr) && !fast_sign_bit(fa, tr) by {
                assert(!fast_sig_bit(fb, tr) && !fast_vis_bit(fb, tr) && !fast_ref_bit(fb, tr) && !fast_sign_bit(fb, tr));
                let tru: u64 = tr as u64;
                assert(
                    (fa & (1u64 << tru)) == 0u64
                    && (fa & (1u64 << (4u64 + tru))) == 0u64
                    && (fa & (1u64 << (8u64 + tru))) == 0u64
                    && (fa & (1u64 << (12u64 + tru))) == 0u64
                ) by (bit_vector)
                    requires tru < 4u64, fa == (fb & 0xffff_ffff_ffff_ff0fu64),
                        (fb & (1u64 << tru)) == 0u64, (fb & (1u64 << (8u64 + tru))) == 0u64,
                        (fb & (1u64 << (12u64 + tru))) == 0u64;
            }
        }
    }
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags_after[fast_flag_idx(fw, tx, ts)];
        let c = #[trigger] plane.coefficients[ty * (w as int) + tx];
        fast_sig_bit(f, tr) == c.significant
            && fast_ref_bit(f, tr) == c.refined
            && fast_sign_bit(f, tr) == (c.significant && c.negative)
            && fast_cell_mag_ok(mag[ty * (w as int) + tx], c)
            && (forall|d: u32| d < 8u32 ==>
                (((fast_zc_mask(f, tr) >> (d as u8)) & 1u8) != 0u8)
                == match #[trigger] compact_neighbor_index(w, h, tx, ty, d) {
                    None => false,
                    Some(j) => plane.coefficients[j].significant,
                })
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        let tidx = fast_flag_idx(fw, tx, ts);
        if tidx == idx as int {
            let tru: u64 = tr as u64;
            assert(
                ((fa & (1u64 << tru)) != 0u64) == ((fb & (1u64 << tru)) != 0u64)
                && ((fa & (1u64 << (8u64 + tru))) != 0u64) == ((fb & (1u64 << (8u64 + tru))) != 0u64)
                && ((fa & (1u64 << (12u64 + tru))) != 0u64) == ((fb & (1u64 << (12u64 + tru))) != 0u64)
                && ((fa >> (16u64 + 8u64 * tru)) & 0xffu64) == ((fb >> (16u64 + 8u64 * tru)) & 0xffu64)
            ) by (bit_vector)
                requires tru < 4u64, fa == (fb & 0xffff_ffff_ffff_ff0fu64);
        }
    }
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags_after[fast_flag_idx(fw, tx, ts)];
        let _v = #[trigger] state.significance_visited[ty * (w as int) + tx];
        if ts < s as int || (ts == s as int && tx < x as int + 1) {
            !fast_vis_bit(f, tr)
        } else {
            fast_vis_bit(f, tr) == state.significance_visited[ty * (w as int) + tx]
        }
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        let tidx = fast_flag_idx(fw, tx, ts);
        let _v = state.significance_visited[ty * (w as int) + tx];
        if tidx == idx as int {
            compact_coordinate_injective(fw as usize, tx + 1, ts + 1, x as int + 1, s as int + 1);
            assert(tx == x as int && ts == s as int);
            let tru: u64 = tr as u64;
            assert(((4 + tr) as u64) == 4u64 + tru);
            assert((fa & (1u64 << (4u64 + tru))) == 0u64) by (bit_vector)
                requires tru < 4u64, fa == (fb & 0xffff_ffff_ffff_ff0fu64);
            assert(!fast_vis_bit(fa, tr));
        } else {
            assert(flags_after[tidx] == flags_before[tidx]);
            assert(!(ts == s as int && tx == x as int));
        }
    }
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies
        (ty / 4 < s as int || (ty / 4 == s as int && tx < x as int + 1)) ==>
            !#[trigger] fast_vis_bit(flags_after[fast_flag_idx(fw, tx, ty / 4)], ty % 4) by {
        let _v = state.significance_visited[ty * (w as int) + tx];
    }
}

// =========================================================================
// Legacy-bitplane (`legacy_bitplane == Some(bp)`) preservation across passes
// =========================================================================

pub(crate) open spec fn fast_lbp_mag_progress(
    plane: Tier1RawPlane,
    state: Part1LegacyBitplane,
    stripe: nat,
    rows: nat,
    x: nat,
    row: nat,
) -> bool {
    let w = plane.width as int;
    let h = plane.height as int;
    plane.coefficients.len() == w * h
        && state.significant_before.len() == w * h
        && (forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
            && (#[trigger] plane.coefficients[ty * w + tx]).significant ==> {
                let done = (ty < stripe as int)
                    || (stripe as int <= ty && ty < (stripe + rows) as int
                        && (tx < x as int || (tx == x as int && ty < (stripe + row) as int)));
                plane.coefficients[ty * w + tx].legacy_bitplane == Some(
                    if state.significant_before[ty * w + tx] && !done {
                        (state.bitplane + 1) as u16
                    } else {
                        state.bitplane
                    }
                )
            })
}

#[verifier::spinoff_prover]
proof fn fast_lbp_sig_cell(
    frame: Part1LegacyFrame,
    x: u16,
    y: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        frame.plane.coefficients.len() == frame.plane.width as nat * frame.plane.height as nat,
        frame.state.significant_before.len() == frame.plane.coefficients.len(),
        frame.state.significance_visited.len() == frame.plane.coefficients.len(),
        fast_lbp_sigprop(frame.plane, frame.state),
        forall|i: int| 0 <= i < frame.plane.coefficients.len() && frame.state.significant_before[i]
            ==> frame.plane.coefficients[i].significant,
        part1_legacy_cell(frame, x, y, orientation, causal, 0u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_cell(frame, x, y, orientation, causal, 0u8).1;
            next.plane.width == frame.plane.width
                && next.plane.height == frame.plane.height
                && next.plane.coefficients.len() == frame.plane.coefficients.len()
                && next.state.bitplane == frame.state.bitplane
                && next.state.significant_before == frame.state.significant_before
                && next.state.significance_visited.len() == frame.state.significance_visited.len()
                && fast_lbp_sigprop(next.plane, next.state)
                && (forall|i: int| 0 <= i < next.plane.coefficients.len() && next.state.significant_before[i]
                    ==> next.plane.coefficients[i].significant)
        }),
{
    reveal(part1_legacy_sig_cell);
    reveal(part1_legacy_sign_mark_stat);
    reveal(part1_legacy_sign_mark);
    reveal(part1_legacy_mark);
    let next = part1_legacy_cell(frame, x, y, orientation, causal, 0u8).1;
    assert forall|i: int| 0 <= i < next.plane.coefficients.len() && (#[trigger] next.plane.coefficients[i]).significant implies
        next.plane.coefficients[i].legacy_bitplane == Some(
            if next.state.significant_before[i] { (next.state.bitplane + 1) as u16 } else { next.state.bitplane }
        ) by {
        let _old = frame.plane.coefficients[i];
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_sig_rows(
    frame: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    row: nat,
    rows: nat,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        frame.plane.coefficients.len() == frame.plane.width as nat * frame.plane.height as nat,
        frame.state.significant_before.len() == frame.plane.coefficients.len(),
        frame.state.significance_visited.len() == frame.plane.coefficients.len(),
        fast_lbp_sigprop(frame.plane, frame.state),
        forall|i: int| 0 <= i < frame.plane.coefficients.len() && frame.state.significant_before[i]
            ==> frame.plane.coefficients[i].significant,
        part1_legacy_rows(frame, x, stripe, row, rows, orientation, causal, 0u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_rows(frame, x, stripe, row, rows, orientation, causal, 0u8).1;
            next.plane.width == frame.plane.width
                && next.plane.height == frame.plane.height
                && next.plane.coefficients.len() == frame.plane.coefficients.len()
                && next.state.bitplane == frame.state.bitplane
                && next.state.significant_before == frame.state.significant_before
                && next.state.significance_visited.len() == frame.state.significance_visited.len()
                && fast_lbp_sigprop(next.plane, next.state)
                && (forall|i: int| 0 <= i < next.plane.coefficients.len() && next.state.significant_before[i]
                    ==> next.plane.coefficients[i].significant)
        }),
    decreases rows - row,
{
    if row < rows {
        fast_lbp_sig_cell(frame, x, (stripe as nat + row) as u16, orientation, causal);
        let step = part1_legacy_cell(frame, x, (stripe as nat + row) as u16, orientation, causal, 0u8);
        fast_lbp_sig_rows(step.1, x, stripe, row + 1, rows, orientation, causal);
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_sig_columns(
    frame: Part1LegacyFrame,
    x: nat,
    stripe: u16,
    rows: nat,
    width: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        frame.plane.coefficients.len() == frame.plane.width as nat * frame.plane.height as nat,
        frame.state.significant_before.len() == frame.plane.coefficients.len(),
        frame.state.significance_visited.len() == frame.plane.coefficients.len(),
        fast_lbp_sigprop(frame.plane, frame.state),
        forall|i: int| 0 <= i < frame.plane.coefficients.len() && frame.state.significant_before[i]
            ==> frame.plane.coefficients[i].significant,
        part1_legacy_columns(frame, x, stripe, rows, width, orientation, causal, 0u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_columns(frame, x, stripe, rows, width, orientation, causal, 0u8).1;
            next.plane.width == frame.plane.width
                && next.plane.height == frame.plane.height
                && next.plane.coefficients.len() == frame.plane.coefficients.len()
                && next.state.bitplane == frame.state.bitplane
                && next.state.significant_before == frame.state.significant_before
                && next.state.significance_visited.len() == frame.state.significance_visited.len()
                && fast_lbp_sigprop(next.plane, next.state)
                && (forall|i: int| 0 <= i < next.plane.coefficients.len() && next.state.significant_before[i]
                    ==> next.plane.coefficients[i].significant)
        }),
    decreases width - x,
{
    if x < width {
        fast_lbp_sig_rows(frame, x as u16, stripe, 0, rows, orientation, causal);
        let step = part1_legacy_rows(frame, x as u16, stripe, 0, rows, orientation, causal, 0u8);
        fast_lbp_sig_columns(step.1, x + 1, stripe, rows, width, orientation, causal);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_lbp_sig_stripes(
    frame: Part1LegacyFrame,
    stripe: nat,
    width: u16,
    height: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        frame.plane.coefficients.len() == frame.plane.width as nat * frame.plane.height as nat,
        frame.state.significant_before.len() == frame.plane.coefficients.len(),
        frame.state.significance_visited.len() == frame.plane.coefficients.len(),
        fast_lbp_sigprop(frame.plane, frame.state),
        forall|i: int| 0 <= i < frame.plane.coefficients.len() && frame.state.significant_before[i]
            ==> frame.plane.coefficients[i].significant,
        part1_legacy_stripes(frame, stripe, width, height, orientation, causal, 0u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_stripes(frame, stripe, width, height, orientation, causal, 0u8).1;
            next.plane.width == frame.plane.width
                && next.plane.height == frame.plane.height
                && next.plane.coefficients.len() == frame.plane.coefficients.len()
                && next.state.bitplane == frame.state.bitplane
                && next.state.significant_before == frame.state.significant_before
                && fast_lbp_sigprop(next.plane, next.state)
                && (forall|i: int| 0 <= i < next.plane.coefficients.len() && next.state.significant_before[i]
                    ==> next.plane.coefficients[i].significant)
        }),
    decreases height - stripe,
{
    if stripe < height {
        let rows = if height - stripe < 4 { (height - stripe) as nat } else { 4nat };
        fast_lbp_sig_columns(frame, 0, stripe as u16, rows, width, orientation, causal);
        let step = part1_legacy_columns(frame, 0, stripe as u16, rows, width, orientation, causal, 0u8);
        fast_lbp_sig_stripes(step.1, stripe + rows, width, height, orientation, causal);
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_mag_cell(
    frame: Part1LegacyFrame,
    stripe: nat,
    rows: nat,
    x: nat,
    row: nat,
    causal: bool,
)
    requires
        x < frame.plane.width,
        row < rows && stripe + rows <= frame.plane.height,
        frame.plane.width <= 4096 && frame.plane.height <= 4096,
        fast_lbp_mag_progress(frame.plane, frame.state, stripe, rows, x, row),
        part1_legacy_cell(frame, x as u16, (stripe + row) as u16, crate::tier1::SubbandOrientation::Ll, causal, 1u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_cell(frame, x as u16, (stripe + row) as u16, crate::tier1::SubbandOrientation::Ll, causal, 1u8).1;
            next.plane.width == frame.plane.width
                && next.plane.height == frame.plane.height
                && next.state == frame.state
                && fast_lbp_mag_progress(next.plane, next.state, stripe, rows, x, row + 1)
        }),
{
    reveal(part1_legacy_mag_cell);
    reveal(part1_legacy_refine);
    let w = frame.plane.width as int;
    let h = frame.plane.height as int;
    let y = (stripe + row) as int;
    let next = part1_legacy_cell(frame, x as u16, (stripe + row) as u16, crate::tier1::SubbandOrientation::Ll, causal, 1u8).1;
    assert(y * w + x < w * h) by (nonlinear_arith) requires 0 <= x < w, 0 <= y < h;
    let _c0 = frame.plane.coefficients[y * w + x];
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
        && (#[trigger] next.plane.coefficients[ty * w + tx]).significant implies {
            let done = (ty < stripe as int)
                || (stripe as int <= ty && ty < (stripe + rows) as int
                    && (tx < x as int || (tx == x as int && ty < (stripe + row + 1) as int)));
            next.plane.coefficients[ty * w + tx].legacy_bitplane == Some(
                if next.state.significant_before[ty * w + tx] && !done {
                    (next.state.bitplane + 1) as u16
                } else {
                    next.state.bitplane
                }
            )
        } by {
        assert(ty * w + tx < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h;
        let _old = frame.plane.coefficients[ty * w + tx];
        if ty * w + tx == y * w + x {
            compact_coordinate_injective(w as usize, tx, ty, x as int, y);
        }
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_mag_rows(
    frame: Part1LegacyFrame,
    stripe: nat,
    rows: nat,
    x: nat,
    row: nat,
    causal: bool,
)
    requires
        x < frame.plane.width,
        row <= rows && stripe + rows <= frame.plane.height,
        frame.plane.width <= 4096 && frame.plane.height <= 4096,
        fast_lbp_mag_progress(frame.plane, frame.state, stripe, rows, x, row),
        part1_legacy_rows(frame, x as u16, stripe as u16, row, rows, crate::tier1::SubbandOrientation::Ll, causal, 1u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_rows(frame, x as u16, stripe as u16, row, rows, crate::tier1::SubbandOrientation::Ll, causal, 1u8).1;
            next.plane.width == frame.plane.width
                && next.plane.height == frame.plane.height
                && next.state == frame.state
                && fast_lbp_mag_progress(next.plane, next.state, stripe, rows, x + 1, 0)
        }),
    decreases rows - row,
{
    if row < rows {
        fast_lbp_mag_cell(frame, stripe, rows, x, row, causal);
        let step = part1_legacy_cell(frame, x as u16, (stripe + row) as u16, crate::tier1::SubbandOrientation::Ll, causal, 1u8);
        fast_lbp_mag_rows(step.1, stripe, rows, x, row + 1, causal);
    } else {
        let w = frame.plane.width as int;
        let h = frame.plane.height as int;
        assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
            && (#[trigger] frame.plane.coefficients[ty * w + tx]).significant implies {
                let done = (ty < stripe as int)
                    || (stripe as int <= ty && ty < (stripe + rows) as int
                        && (tx < (x + 1) as int || (tx == (x + 1) as int && ty < stripe as int)));
                frame.plane.coefficients[ty * w + tx].legacy_bitplane == Some(
                    if frame.state.significant_before[ty * w + tx] && !done {
                        (frame.state.bitplane + 1) as u16
                    } else {
                        frame.state.bitplane
                    }
                )
            } by {
            let _c = frame.plane.coefficients[ty * w + tx];
        }
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_mag_columns(
    frame: Part1LegacyFrame,
    stripe: nat,
    rows: nat,
    x: nat,
    width: u16,
    causal: bool,
)
    requires
        width == frame.plane.width,
        x <= width && stripe + rows <= frame.plane.height,
        frame.plane.width <= 4096 && frame.plane.height <= 4096,
        fast_lbp_mag_progress(frame.plane, frame.state, stripe, rows, x, 0),
        part1_legacy_columns(frame, x, stripe as u16, rows, width, crate::tier1::SubbandOrientation::Ll, causal, 1u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_columns(frame, x, stripe as u16, rows, width, crate::tier1::SubbandOrientation::Ll, causal, 1u8).1;
            next.plane.width == frame.plane.width
                && next.plane.height == frame.plane.height
                && next.state == frame.state
                && fast_lbp_mag_progress(next.plane, next.state, stripe + rows, 0, 0, 0)
        }),
    decreases width - x,
{
    if x < width {
        fast_lbp_mag_rows(frame, stripe, rows, x, 0, causal);
        let step = part1_legacy_rows(frame, x as u16, stripe as u16, 0, rows, crate::tier1::SubbandOrientation::Ll, causal, 1u8);
        fast_lbp_mag_columns(step.1, stripe, rows, x + 1, width, causal);
    } else {
        let w = frame.plane.width as int;
        let h = frame.plane.height as int;
        assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
            && (#[trigger] frame.plane.coefficients[ty * w + tx]).significant implies {
                let done = ty < (stripe + rows) as int;
                frame.plane.coefficients[ty * w + tx].legacy_bitplane == Some(
                    if frame.state.significant_before[ty * w + tx] && !done {
                        (frame.state.bitplane + 1) as u16
                    } else {
                        frame.state.bitplane
                    }
                )
            } by {
            let _c = frame.plane.coefficients[ty * w + tx];
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_lbp_mag_stripes(
    frame: Part1LegacyFrame,
    stripe: nat,
    width: u16,
    height: u16,
    causal: bool,
)
    requires
        width == frame.plane.width && height == frame.plane.height,
        width > 0 && height > 0,
        stripe <= height,
        width <= 4096 && height <= 4096,
        fast_lbp_mag_progress(frame.plane, frame.state, stripe, 0, 0, 0),
        part1_legacy_stripes(frame, stripe, width, height, crate::tier1::SubbandOrientation::Ll, causal, 1u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_stripes(frame, stripe, width, height, crate::tier1::SubbandOrientation::Ll, causal, 1u8).1;
            next.plane.width == frame.plane.width
                && next.plane.height == frame.plane.height
                && next.plane.coefficients.len() == frame.plane.coefficients.len()
                && next.state == frame.state
                && fast_lbp_exact(next.plane, frame.state.bitplane)
        }),
    decreases height - stripe,
{
    if stripe < height {
        let rows = if height - stripe < 4 { (height - stripe) as nat } else { 4nat };
        let w = frame.plane.width as int;
        let h = frame.plane.height as int;
        assert(fast_lbp_mag_progress(frame.plane, frame.state, stripe, rows, 0, 0)) by {
            assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
                && (#[trigger] frame.plane.coefficients[ty * w + tx]).significant implies {
                    let done = (ty < stripe as int)
                        || (stripe as int <= ty && ty < (stripe + rows) as int
                            && (tx < 0 || (tx == 0 && ty < stripe as int)));
                    frame.plane.coefficients[ty * w + tx].legacy_bitplane == Some(
                        if frame.state.significant_before[ty * w + tx] && !done {
                            (frame.state.bitplane + 1) as u16
                        } else {
                            frame.state.bitplane
                        }
                    )
                } by {
                let _c = frame.plane.coefficients[ty * w + tx];
            }
        }
        fast_lbp_mag_columns(frame, stripe, rows, 0, width, causal);
        let step = part1_legacy_columns(frame, 0, stripe as u16, rows, width, crate::tier1::SubbandOrientation::Ll, causal, 1u8);
        fast_lbp_mag_stripes(step.1, stripe + rows, width, height, causal);
    } else {
        let w = frame.plane.width as int;
        let h = frame.plane.height as int;
        assert forall|i: int| 0 <= i < frame.plane.coefficients.len() && (#[trigger] frame.plane.coefficients[i]).significant implies
            frame.plane.coefficients[i].legacy_bitplane == Some(frame.state.bitplane) by {
            let ty = i / w;
            let tx = i % w;
            assert(0 <= tx < w && 0 <= ty < h && ty * w + tx == i) by (nonlinear_arith)
                requires w > 0, h > 0, 0 <= i < w * h, ty == i / w, tx == i % w;
            let _c = frame.plane.coefficients[ty * w + tx];
        }
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_cleanup_cell_ok(
    frame: Part1LegacyFrame,
    x: u16,
    y: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        fast_lbp_exact(frame.plane, frame.state.bitplane),
        part1_legacy_cleanup_cell(frame, x, y, orientation, causal).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_cleanup_cell(frame, x, y, orientation, causal).1;
            next.state == frame.state
                && fast_lbp_exact(next.plane, frame.state.bitplane)
        }),
{
    reveal(part1_legacy_cleanup_cell);
    reveal(part1_legacy_sign_mark_stat);
    reveal(part1_legacy_sign_mark);
    reveal(part1_legacy_mark);
    let next = part1_legacy_cleanup_cell(frame, x, y, orientation, causal).1;
    assert forall|i: int| 0 <= i < next.plane.coefficients.len() && (#[trigger] next.plane.coefficients[i]).significant implies
        next.plane.coefficients[i].legacy_bitplane == Some(frame.state.bitplane) by {
        let _old = frame.plane.coefficients[i];
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_cleanup_rows_ok(
    frame: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    row: nat,
    rows: nat,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        fast_lbp_exact(frame.plane, frame.state.bitplane),
        part1_legacy_cleanup_rows(frame, x, stripe, row, rows, orientation, causal).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_cleanup_rows(frame, x, stripe, row, rows, orientation, causal).1;
            next.state == frame.state
                && fast_lbp_exact(next.plane, frame.state.bitplane)
        }),
    decreases rows - row,
{
    if row < rows {
        fast_lbp_cleanup_cell_ok(frame, x, (stripe as nat + row) as u16, orientation, causal);
        let step = part1_legacy_cleanup_cell(frame, x, (stripe as nat + row) as u16, orientation, causal);
        fast_lbp_cleanup_rows_ok(step.1, x, stripe, row + 1, rows, orientation, causal);
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_cleanup_plain_rows(
    frame: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    row: nat,
    rows: nat,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        fast_lbp_exact(frame.plane, frame.state.bitplane),
        part1_legacy_rows(frame, x, stripe, row, rows, orientation, causal, 2u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_rows(frame, x, stripe, row, rows, orientation, causal, 2u8).1;
            next.state == frame.state
                && fast_lbp_exact(next.plane, frame.state.bitplane)
        }),
    decreases rows - row,
{
    if row < rows {
        let scanned = part1_legacy_stat(frame, 0, 1);
        fast_lbp_cleanup_cell_ok(scanned.1, x, (stripe as nat + row) as u16, orientation, causal);
        let step = part1_legacy_cell(frame, x, (stripe as nat + row) as u16, orientation, causal, 2u8);
        fast_lbp_cleanup_plain_rows(step.1, x, stripe, row + 1, rows, orientation, causal);
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_cleanup_column(
    frame: Part1LegacyFrame,
    x: u16,
    stripe: u16,
    rows: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        fast_lbp_exact(frame.plane, frame.state.bitplane),
        part1_legacy_cleanup_column(frame, x, stripe, rows, orientation, causal).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_cleanup_column(frame, x, stripe, rows, orientation, causal).1;
            next.state == frame.state
                && fast_lbp_exact(next.plane, frame.state.bitplane)
        }),
{
    reveal(part1_legacy_cleanup_column);
    reveal(part1_legacy_cleanup_interrupt);
    reveal(part1_legacy_sign_mark_stat);
    reveal(part1_legacy_sign_mark);
    reveal(part1_legacy_mark);
    match part1_legacy_cleanup_run(frame.plane, frame.state, x, stripe, rows, causal) {
        Err(_) => {}
        Ok(false) => {
            fast_lbp_cleanup_plain_rows(frame, x, stripe, 0, rows as nat, orientation, causal);
        }
        Ok(true) => {
            let counted = part1_legacy_stat_then(part1_legacy_stat(frame, 0, 4), 4, 1);
            let s1 = counted.1;
            let intr = part1_legacy_symbol(s1.symbols, 17);
            let s2 = Part1LegacyFrame { symbols: intr.1, ..s1 };
            let c2 = part1_legacy_stat(s2, 1, 1);
            if intr.0.get_Ok_0() {
                let s3 = c2.1;
                let hi = part1_legacy_symbol(s3.symbols, 18);
                let s4 = Part1LegacyFrame { symbols: hi.1, ..s3 };
                let lo = part1_legacy_symbol(s4.symbols, 18);
                let s5 = Part1LegacyFrame { symbols: lo.1, ..s4 };
                let c3 = part1_legacy_stat(s5, 1, 2);
                let s6 = c3.1;
                let run: nat = if hi.0.get_Ok_0() { if lo.0.get_Ok_0() { 3nat } else { 2nat } } else if lo.0.get_Ok_0() { 1nat } else { 0nat };
                let y = (stripe as nat + run) as u16;
                let nb = ht_neighbors(s6.plane, x, y, causal).get_Ok_0();
                let marked = part1_legacy_sign_mark_stat(s6, x, y, nb);
                assert forall|i: int| 0 <= i < marked.1.plane.coefficients.len() && (#[trigger] marked.1.plane.coefficients[i]).significant implies
                    marked.1.plane.coefficients[i].legacy_bitplane == Some(frame.state.bitplane) by {
                    let _old = frame.plane.coefficients[i];
                }
                fast_lbp_cleanup_rows_ok(marked.1, x, stripe, run + 1, 4, orientation, causal);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn fast_lbp_cleanup_columns(
    frame: Part1LegacyFrame,
    x: nat,
    stripe: u16,
    rows: nat,
    width: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        fast_lbp_exact(frame.plane, frame.state.bitplane),
        part1_legacy_columns(frame, x, stripe, rows, width, orientation, causal, 2u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_columns(frame, x, stripe, rows, width, orientation, causal, 2u8).1;
            next.state == frame.state
                && fast_lbp_exact(next.plane, frame.state.bitplane)
        }),
    decreases width - x,
{
    if x < width {
        fast_lbp_cleanup_column(frame, x as u16, stripe, rows as u16, orientation, causal);
        let step = part1_legacy_cleanup_column(frame, x as u16, stripe, rows as u16, orientation, causal);
        fast_lbp_cleanup_columns(step.1, x + 1, stripe, rows, width, orientation, causal);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_lbp_cleanup_stripes(
    frame: Part1LegacyFrame,
    stripe: nat,
    width: u16,
    height: u16,
    orientation: crate::tier1::SubbandOrientation,
    causal: bool,
)
    requires
        fast_lbp_exact(frame.plane, frame.state.bitplane),
        part1_legacy_stripes(frame, stripe, width, height, orientation, causal, 2u8).0.is_ok(),
    ensures
        ({
            let next = part1_legacy_stripes(frame, stripe, width, height, orientation, causal, 2u8).1;
            next.state == frame.state
                && fast_lbp_exact(next.plane, frame.state.bitplane)
        }),
    decreases height - stripe,
{
    if stripe < height {
        let rows = if height - stripe < 4 { (height - stripe) as nat } else { 4nat };
        fast_lbp_cleanup_columns(frame, 0, stripe as u16, rows, width, orientation, causal);
        let step = part1_legacy_columns(frame, 0, stripe as u16, rows, width, orientation, causal, 2u8);
        fast_lbp_cleanup_stripes(step.1, stripe + rows, width, height, orientation, causal);
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_cell_mag_narrow_equiv(m: u32, c: Tier1RawCoefficient)
    requires
        c.significant,
        fast_cell_mag_ok(m, c),
    ensures
        ({
            let raw = (m >> 1u32) as u64;
            1u64 <= raw && raw < 0x8000_0000u64
                && part2_narrow_magnitude(c) == Some(raw)
                && part1_maxshift_restore(raw, 0u8) == raw
        }),
{
    let lbp = c.legacy_bitplane.get_Some_0();
    let limbs0 = c.limbs[0];
    let mp: u64 = if lbp == 0u16 { 0u64 } else { 1u64 << ((lbp - 1u16) as u64) };
    assert(part1_tier1_midpoint_delta(lbp) == mp);
    assert(
        ((m >> 1u32) as u64) == limbs0 + mp
        && 1u64 <= ((m >> 1u32) as u64)
        && ((m >> 1u32) as u64) < 0x8000_0000u64
        && (1u64 << 0u8) == 1u64
        && (((m >> 1u32) as u64) >> 0u8) == ((m >> 1u32) as u64)
    ) by (bit_vector)
        requires
            lbp < 31u16,
            limbs0 < 0x8000_0000u64,
            limbs0 != 0u64,
            (limbs0 & (((1u64 << (lbp as u64)) - 1u64) as u64)) == 0u64,
            (m as u64) == ((limbs0 << 1u64) | (1u64 << (lbp as u64))),
            mp == (if lbp == 0u16 { 0u64 } else { 1u64 << ((lbp - 1u16) as u64) });
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_direct_empty_sample_equiv(
    c: Tier1RawCoefficient,
    step: i64,
    reversible: bool,
)
    requires
        !c.significant,
        fast_cell_mag_ok(0u32, c),
        step >= 0,
    ensures
        part2_narrow_magnitude(c) == Some(0u64),
        part1_maxshift_restore(0u64, 0u8) == 0u64,
        part1_maxshift_restore(0u64, 0u8) <= part2_fused_maximum(step, reversible),
        part2_fused_sample(c, 0u8, step, reversible) == 0i64,
{
    assert((1u64 << 0u8) == 1u64) by (bit_vector);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_direct_5_3_sample_equiv(m: u32, c: Tier1RawCoefficient, neg: bool)
    requires
        c.significant,
        fast_cell_mag_ok(m, c),
        neg == c.negative,
        (m >> 1u32) <= 134_217_728u32,
    ensures
        ({
            let raw = m >> 1u32;
            let sample: i32 = if neg { (-(raw as i32)) as i32 } else { raw as i32 };
            1u32 <= raw && raw <= 134_217_728u32
                && part2_narrow_magnitude(c) == Some(raw as u64)
                && part1_maxshift_restore(raw as u64, 0u8) <= part2_fused_maximum(1i64, true)
                && part2_fused_sample(c, 0u8, 1i64, true) == sample as i64
                && -134_217_728i64 <= part2_fused_sample(c, 0u8, 1i64, true)
                && part2_fused_sample(c, 0u8, 1i64, true) <= 134_217_728i64
                && sample != 0i32
        }),
{
    fast_cell_mag_narrow_equiv(m, c);
}

#[verifier::spinoff_prover]
pub(crate) proof fn fast_direct_9_7_sample_equiv(
    m: u32,
    c: Tier1RawCoefficient,
    neg: bool,
    step: i64,
    half_step: i64,
    eff_max: u32,
)
    requires
        c.significant,
        fast_cell_mag_ok(m, c),
        neg == c.negative,
        step > 0i64,
        half_step == (step >> 1i64),
        eff_max == if half_step > 67_108_864i64 {
            0u32
        } else {
            ((67_108_864int - half_step as int) / (step as int)) as u32
        },
        (m >> 1u32) <= eff_max,
    ensures
        ({
            let raw = m >> 1u32;
            let q: i32 = ((raw as i32) * (step as i32) + (half_step as i32)) as i32;
            let sample: i32 = if neg { (-q) as i32 } else { q };
            1u32 <= raw && raw <= eff_max && eff_max <= 67_108_864u32
                && 1i64 <= step && step <= 67_108_864i64
                && 0i64 <= half_step && half_step <= 33_554_432i64
                && 1 <= (raw as int) * (step as int) + (half_step as int)
                && (raw as int) * (step as int) + (half_step as int) <= 67_108_864
                && part2_narrow_magnitude(c) == Some(raw as u64)
                && part1_maxshift_restore(raw as u64, 0u8) <= part2_fused_maximum(step, false)
                && part2_fused_sample(c, 0u8, step, false) == sample as i64
                && -67_108_864i64 <= part2_fused_sample(c, 0u8, step, false)
                && part2_fused_sample(c, 0u8, step, false) <= 67_108_864i64
                && sample != 0i32
        }),
{
    fast_cell_mag_narrow_equiv(m, c);
    let raw = m >> 1u32;
    assert(half_step == step / 2 && step == 2 * half_step + (step % 2)
        && (step % 2 == 0 || step % 2 == 1)) by (bit_vector)
        requires step > 0i64, half_step == (step >> 1i64);
    assert(eff_max >= 1u32);
    assert(half_step <= 67_108_864i64);
    let rem_cap: int = 67_108_864int - half_step as int;
    lemma_fundamental_div_mod(rem_cap, step as int);
    lemma_mod_bound(rem_cap, step as int);
    let q_eff: int = rem_cap / (step as int);
    assert(0 <= q_eff && q_eff <= 67_108_864int && q_eff * (step as int) <= rem_cap) by (nonlinear_arith)
        requires
            rem_cap == 67_108_864int - half_step as int,
            0 <= half_step as int <= 67_108_864int,
            step > 0i64,
            rem_cap == (step as int) * q_eff + rem_cap % (step as int),
            0 <= rem_cap % (step as int) < step as int;
    assert(eff_max as int == q_eff);
    let prod: int = (raw as int) * (step as int) + (half_step as int);
    assert(
        1i64 <= step && step <= 67_108_864i64
        && 0i64 <= half_step && half_step <= 33_554_432i64
        && 1 <= prod && prod <= 67_108_864int
        && (2 * (raw as int) + 1) * (step as int) == 2 * prod + (step as int) % 2
        && (2 * (raw as int) + 1) * (step as int) <= 134_217_729int
        && ((2 * (raw as int) + 1) * (step as int)) / 2 == prod
    ) by (nonlinear_arith)
        requires
            1 <= raw as int <= q_eff,
            1 <= q_eff <= 67_108_864int,
            q_eff * (step as int) <= 67_108_864int - half_step as int,
            step > 0i64,
            step as int == 2 * (half_step as int) + (step as int) % 2,
            (step as int) % 2 == 0 || (step as int) % 2 == 1,
            prod == (raw as int) * (step as int) + (half_step as int);
    lemma_fundamental_div_mod(i64::MAX as int, step as int);
    lemma_mod_bound(i64::MAX as int, step as int);
    let q_max: int = (i64::MAX as int) / (step as int);
    assert(2 * (raw as int) + 1 <= q_max && raw as int <= (q_max - 1) / 2) by (nonlinear_arith)
        requires
            (2 * (raw as int) + 1) * (step as int) <= 134_217_729int,
            i64::MAX as int == (step as int) * q_max + (i64::MAX as int) % (step as int),
            0 <= (i64::MAX as int) % (step as int) < step as int,
            step > 0i64;
}

}
