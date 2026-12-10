use super::*;
use vstd::arithmetic::power2::{
    lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma2_to64, lemma2_to64_rest,
    pow2,
};
use vstd::prelude::*;

verus! {

// ============================================================================
// 1. Prefix-free property of 7-bit HT VLC lookup tables
// ============================================================================

pub open spec fn vlc_table_entry_prefix_ok(table: Seq<u16>, ctx: nat, a: nat) -> bool
    recommends table.len() == 1024, ctx < 8, a < 128,
{
    let w = table[(ctx * 128 + a) as int];
    let len = (w & 7u16) as nat;
    1 <= len <= 7
        && (len <= 1 ==> table[(ctx * 128 + (((a as u8) ^ 2u8) as nat)) as int] == w)
        && (len <= 2 ==> table[(ctx * 128 + (((a as u8) ^ 4u8) as nat)) as int] == w)
        && (len <= 3 ==> table[(ctx * 128 + (((a as u8) ^ 8u8) as nat)) as int] == w)
        && (len <= 4 ==> table[(ctx * 128 + (((a as u8) ^ 16u8) as nat)) as int] == w)
        && (len <= 5 ==> table[(ctx * 128 + (((a as u8) ^ 32u8) as nat)) as int] == w)
        && (len <= 6 ==> table[(ctx * 128 + (((a as u8) ^ 64u8) as nat)) as int] == w)
}

pub open spec fn vlc_table_ctx_ok_from(table: Seq<u16>, ctx: nat, a: nat) -> bool
    decreases 128nat - a,
{
    if a >= 128 {
        true
    } else {
        vlc_table_entry_prefix_ok(table, ctx, a) && vlc_table_ctx_ok_from(table, ctx, a + 1)
    }
}

#[verifier::opaque]
pub open spec fn vlc_table_all_ok(table: Seq<u16>) -> bool {
    table.len() == 1024
        && vlc_table_ctx_ok_from(table, 0, 0)
        && vlc_table_ctx_ok_from(table, 1, 0)
        && vlc_table_ctx_ok_from(table, 2, 0)
        && vlc_table_ctx_ok_from(table, 3, 0)
        && vlc_table_ctx_ok_from(table, 4, 0)
        && vlc_table_ctx_ok_from(table, 5, 0)
        && vlc_table_ctx_ok_from(table, 6, 0)
        && vlc_table_ctx_ok_from(table, 7, 0)
}

pub proof fn vlc_table_all_ok_lookup(table: Seq<u16>, ctx: nat, a: nat)
    requires
        vlc_table_all_ok(table),
        ctx < 8,
        a < 128,
    ensures
        table.len() == 1024,
        vlc_table_entry_prefix_ok(table, ctx, a),
{
    reveal(vlc_table_all_ok);
    vlc_table_ctx_lookup(table, ctx, 0, a);
}

pub proof fn vlc_table_ctx_lookup(table: Seq<u16>, ctx: nat, start: nat, a: nat)
    requires
        table.len() == 1024,
        ctx < 8,
        start <= a < 128,
        vlc_table_ctx_ok_from(table, ctx, start),
    ensures
        vlc_table_entry_prefix_ok(table, ctx, a),
    decreases a - start,
{
    if start < a {
        vlc_table_ctx_lookup(table, ctx, start + 1, a);
    }
}

#[verifier::spinoff_prover]
pub proof fn vlc_table_prefix_free(table: Seq<u16>, ctx: u8, a: u8, b: u8)
    requires
        vlc_table_all_ok(table),
        ctx < 8,
        a < 128,
        b < 128,
        ({
            let len = (table[(ctx as nat * 128 + a as nat) as int] & 7u16) as u8;
            let mask = (0x7fu8 >> (7u8 - len)) as u8;
            1 <= len <= 7 ==> (a & mask) == (b & mask)
        }),
    ensures
        ({
            let w = table[(ctx as nat * 128 + a as nat) as int];
            let len = (w & 7u16) as u8;
            1 <= len <= 7
                && ht_vlc_word_valid(w as nat, len as nat)
                && table[(ctx as nat * 128 + b as nat) as int] == w
        }),
{
    reveal(vlc_table_all_ok);
    vlc_table_ctx_lookup(table, ctx as nat, 0, a as nat);
    let w = table[(ctx as nat * 128 + a as nat) as int];
    let len = (w & 7u16) as u8;
    let mask = (0x7fu8 >> (7u8 - len)) as u8;
    assert(1 <= len <= 7);
    assert((a & mask) == (b & mask));
    assert(ht_vlc_word_valid(w as nat, len as nat));

    // Flip each bit k in [len, 7) where a and b differ.
    let mut cur: u8 = a;
    if (cur & 2u8) != (b & 2u8) {
        assert(len <= 1) by (bit_vector)
            requires 1 <= len <= 7, mask == 0x7fu8 >> sub(7u8, len),
                (a & mask) == (b & mask), (cur & 2u8) != (b & 2u8), cur == a;
        vlc_table_ctx_lookup(table, ctx as nat, 0, cur as nat);
        let next = cur ^ 2u8;
        assert(next < 128) by (bit_vector) requires cur < 128, next == cur ^ 2u8;
        assert(table[(ctx as nat * 128 + next as nat) as int] == w);
        cur = next;
    }
    let c1 = cur;
    assert(
        c1 < 128u8
            && (c1 & 1u8) == (a & 1u8) && (c1 & 2u8) == (b & 2u8)
            && (c1 & 4u8) == (a & 4u8) && (c1 & 8u8) == (a & 8u8)
            && (c1 & 16u8) == (a & 16u8) && (c1 & 32u8) == (a & 32u8)
            && (c1 & 64u8) == (a & 64u8)
    ) by (bit_vector)
        requires a < 128u8, b < 128u8,
            c1 == if (a & 2u8) != (b & 2u8) { a ^ 2u8 } else { a };
    if (cur & 4u8) != (b & 4u8) {
        assert(len <= 2) by (bit_vector)
            requires 1 <= len <= 7, mask == 0x7fu8 >> sub(7u8, len),
                (a & mask) == (b & mask),
                (c1 & 4u8) == (a & 4u8), (c1 & 4u8) != (b & 4u8);
        vlc_table_ctx_lookup(table, ctx as nat, 0, cur as nat);
        let next = cur ^ 4u8;
        assert(next < 128) by (bit_vector) requires cur < 128, next == cur ^ 4u8;
        assert(table[(ctx as nat * 128 + next as nat) as int] == w);
        cur = next;
    }
    let c2 = cur;
    assert(
        c2 < 128u8
            && (c2 & 1u8) == (a & 1u8) && (c2 & 2u8) == (b & 2u8)
            && (c2 & 4u8) == (b & 4u8) && (c2 & 8u8) == (a & 8u8)
            && (c2 & 16u8) == (a & 16u8) && (c2 & 32u8) == (a & 32u8)
            && (c2 & 64u8) == (a & 64u8)
    ) by (bit_vector)
        requires a < 128u8, b < 128u8, c1 < 128u8,
            (c1 & 1u8) == (a & 1u8), (c1 & 2u8) == (b & 2u8),
            (c1 & 4u8) == (a & 4u8), (c1 & 8u8) == (a & 8u8),
            (c1 & 16u8) == (a & 16u8), (c1 & 32u8) == (a & 32u8),
            (c1 & 64u8) == (a & 64u8),
            c2 == if (c1 & 4u8) != (b & 4u8) { c1 ^ 4u8 } else { c1 };
    if (cur & 8u8) != (b & 8u8) {
        assert(len <= 3) by (bit_vector)
            requires 1 <= len <= 7, mask == 0x7fu8 >> sub(7u8, len),
                (a & mask) == (b & mask),
                (c2 & 8u8) == (a & 8u8), (c2 & 8u8) != (b & 8u8);
        vlc_table_ctx_lookup(table, ctx as nat, 0, cur as nat);
        let next = cur ^ 8u8;
        assert(next < 128) by (bit_vector) requires cur < 128, next == cur ^ 8u8;
        assert(table[(ctx as nat * 128 + next as nat) as int] == w);
        cur = next;
    }
    let c3 = cur;
    assert(
        c3 < 128u8
            && (c3 & 1u8) == (a & 1u8) && (c3 & 2u8) == (b & 2u8)
            && (c3 & 4u8) == (b & 4u8) && (c3 & 8u8) == (b & 8u8)
            && (c3 & 16u8) == (a & 16u8) && (c3 & 32u8) == (a & 32u8)
            && (c3 & 64u8) == (a & 64u8)
    ) by (bit_vector)
        requires a < 128u8, b < 128u8, c2 < 128u8,
            (c2 & 1u8) == (a & 1u8), (c2 & 2u8) == (b & 2u8),
            (c2 & 4u8) == (b & 4u8), (c2 & 8u8) == (a & 8u8),
            (c2 & 16u8) == (a & 16u8), (c2 & 32u8) == (a & 32u8),
            (c2 & 64u8) == (a & 64u8),
            c3 == if (c2 & 8u8) != (b & 8u8) { c2 ^ 8u8 } else { c2 };
    if (cur & 16u8) != (b & 16u8) {
        assert(len <= 4) by (bit_vector)
            requires 1 <= len <= 7, mask == 0x7fu8 >> sub(7u8, len),
                (a & mask) == (b & mask),
                (c3 & 16u8) == (a & 16u8), (c3 & 16u8) != (b & 16u8);
        vlc_table_ctx_lookup(table, ctx as nat, 0, cur as nat);
        let next = cur ^ 16u8;
        assert(next < 128) by (bit_vector) requires cur < 128, next == cur ^ 16u8;
        assert(table[(ctx as nat * 128 + next as nat) as int] == w);
        cur = next;
    }
    let c4 = cur;
    assert(
        c4 < 128u8
            && (c4 & 1u8) == (a & 1u8) && (c4 & 2u8) == (b & 2u8)
            && (c4 & 4u8) == (b & 4u8) && (c4 & 8u8) == (b & 8u8)
            && (c4 & 16u8) == (b & 16u8) && (c4 & 32u8) == (a & 32u8)
            && (c4 & 64u8) == (a & 64u8)
    ) by (bit_vector)
        requires a < 128u8, b < 128u8, c3 < 128u8,
            (c3 & 1u8) == (a & 1u8), (c3 & 2u8) == (b & 2u8),
            (c3 & 4u8) == (b & 4u8), (c3 & 8u8) == (b & 8u8),
            (c3 & 16u8) == (a & 16u8), (c3 & 32u8) == (a & 32u8),
            (c3 & 64u8) == (a & 64u8),
            c4 == if (c3 & 16u8) != (b & 16u8) { c3 ^ 16u8 } else { c3 };
    if (cur & 32u8) != (b & 32u8) {
        assert(len <= 5) by (bit_vector)
            requires 1 <= len <= 7, mask == 0x7fu8 >> sub(7u8, len),
                (a & mask) == (b & mask),
                (c4 & 32u8) == (a & 32u8), (c4 & 32u8) != (b & 32u8);
        vlc_table_ctx_lookup(table, ctx as nat, 0, cur as nat);
        let next = cur ^ 32u8;
        assert(next < 128) by (bit_vector) requires cur < 128, next == cur ^ 32u8;
        assert(table[(ctx as nat * 128 + next as nat) as int] == w);
        cur = next;
    }
    let c5 = cur;
    assert(
        c5 < 128u8
            && (c5 & 1u8) == (a & 1u8) && (c5 & 2u8) == (b & 2u8)
            && (c5 & 4u8) == (b & 4u8) && (c5 & 8u8) == (b & 8u8)
            && (c5 & 16u8) == (b & 16u8) && (c5 & 32u8) == (b & 32u8)
            && (c5 & 64u8) == (a & 64u8)
    ) by (bit_vector)
        requires a < 128u8, b < 128u8, c4 < 128u8,
            (c4 & 1u8) == (a & 1u8), (c4 & 2u8) == (b & 2u8),
            (c4 & 4u8) == (b & 4u8), (c4 & 8u8) == (b & 8u8),
            (c4 & 16u8) == (b & 16u8), (c4 & 32u8) == (a & 32u8),
            (c4 & 64u8) == (a & 64u8),
            c5 == if (c4 & 32u8) != (b & 32u8) { c4 ^ 32u8 } else { c4 };
    if (cur & 64u8) != (b & 64u8) {
        assert(len <= 6) by (bit_vector)
            requires 1 <= len <= 7, mask == 0x7fu8 >> sub(7u8, len),
                (a & mask) == (b & mask),
                (c5 & 64u8) == (a & 64u8), (c5 & 64u8) != (b & 64u8);
        vlc_table_ctx_lookup(table, ctx as nat, 0, cur as nat);
        let next = cur ^ 64u8;
        assert(next < 128) by (bit_vector) requires cur < 128, next == cur ^ 64u8;
        assert(table[(ctx as nat * 128 + next as nat) as int] == w);
        cur = next;
    }
    assert(cur == b) by (bit_vector)
        requires
            a < 128u8, b < 128u8, c5 < 128u8,
            1 <= len <= 7, mask == 0x7fu8 >> sub(7u8, len),
            (a & mask) == (b & mask),
            (c5 & 1u8) == (a & 1u8), (c5 & 2u8) == (b & 2u8),
            (c5 & 4u8) == (b & 4u8), (c5 & 8u8) == (b & 8u8),
            (c5 & 16u8) == (b & 16u8), (c5 & 32u8) == (b & 32u8),
            (c5 & 64u8) == (a & 64u8),
            cur == if (c5 & 64u8) != (b & 64u8) { c5 ^ 64u8 } else { c5 };
}

// ============================================================================
// 2. Single-pass plane prefix independence
// ============================================================================

pub proof fn ht_plane_quads_prefix_indep(
    start: HtPlaneState,
    quads1: Seq<crate::tier1::HtQuadMetadata>,
    quads2: Seq<crate::tier1::HtQuadMetadata>,
    width: u16,
    height: u16,
    maximum_u: u8,
    bitplanes: u16,
    quads_per_row: nat,
    count: nat,
)
    requires
        count <= quads1.len(),
        count <= quads2.len(),
        forall|i: int| 0 <= i < count ==> quads1[i] == quads2[i],
    ensures
        ht_plane_quads(start, quads1, width, height, maximum_u, bitplanes, quads_per_row, count)
            == ht_plane_quads(
                start, quads2, width, height, maximum_u, bitplanes, quads_per_row, count,
            ),
    decreases count,
{
    reveal_with_fuel(ht_plane_quads, 1);
    if count > 0 {
        ht_plane_quads_prefix_indep(
            start, quads1, quads2, width, height, maximum_u, bitplanes, quads_per_row,
            (count - 1) as nat,
        );
    }
}

// ============================================================================
// 3. Reverse VLC 64-bit buffer model & byte-bit accounting
// ============================================================================

pub open spec fn vlc_byte_later_gt_8f(input: Seq<u8>, idx: nat) -> bool
    recommends input.len() >= 2, idx <= input.len() - 2,
{
    if idx >= input.len() - 2 {
        false
    } else if idx + 1 == input.len() - 2 {
        (input[(idx + 1) as int] | 0x0fu8) > 0x8fu8
    } else {
        input[(idx + 1) as int] > 0x8fu8
    }
}

pub open spec fn vlc_byte_bits(input: Seq<u8>, idx: nat) -> nat
    recommends input.len() >= 2, idx <= input.len() - 2,
{
    if idx == input.len() - 2 {
        if (input[idx as int] >> 4u8) & 7u8 == 7u8 { 3nat } else { 4nat }
    } else {
        ht_reverse_data_bits(vlc_byte_later_gt_8f(input, idx), input[idx as int])
    }
}

pub open spec fn vlc_total_bits_from(input: Seq<u8>, from: nat) -> nat
    recommends input.len() >= 2,
    decreases if from + 1 < input.len() { (input.len() - 1 - from) as nat } else { 0nat },
{
    if input.len() < 2 || from > input.len() - 2 {
        0nat
    } else {
        vlc_byte_bits(input, from) + vlc_total_bits_from(input, from + 1)
    }
}

pub proof fn vlc_total_bits_bound(input: Seq<u8>, from: nat)
    requires
        input.len() >= 2,
        from <= input.len() - 1,
    ensures
        vlc_total_bits_from(input, from) <= (input.len() - 1 - from) * 8,
    decreases input.len() - 1 - from,
{
    if from <= input.len() - 2 {
        vlc_total_bits_bound(input, from + 1);
    }
}

pub open spec fn vlc_at_boundary(s: HtReverseVlcState, remaining: usize) -> bool {
    2 <= s.input.len() <= 4079
        && remaining <= s.input.len() - 2
        && if remaining == 0 {
            !s.has_byte
        } else {
            let idx = (remaining - 1) as usize;
            let val = s.input[idx as int];
            s.has_byte
                && s.current_byte == idx
                && s.value == val
                && s.next_bit == 0
                && s.last_bit == (vlc_byte_bits(s.input, idx as nat) - 1) as u8
                && s.later_byte_requires_unstuffing == (val > 0x8fu8)
        }
}

pub open spec fn vlc_raw_read_bits(s: HtReverseVlcState, n: nat)
    -> (Result<u64, crate::DecodeError>, HtReverseVlcState)
    decreases n,
{
    if n == 0 {
        (Ok(0u64), s)
    } else {
        let r = ht_reverse_vlc_read(s);
        match r.0 {
            Err(e) => (Err(e), r.1),
            Ok(bit) => {
                let rest = vlc_raw_read_bits(r.1, (n - 1) as nat);
                match rest.0 {
                    Err(e) => (Err(e), rest.1),
                    Ok(hi) => (Ok((hi << 1u64) | if bit { 1u64 } else { 0u64 }), rest.1),
                }
            },
        }
    }
}

pub open spec fn low_mask_u64(n: u8) -> u64 {
    if n == 0 {
        0u64
    } else if n >= 64 {
        u64::MAX
    } else {
        u64::MAX >> ((64u8 - n) as u64)
    }
}

#[verifier::spinoff_prover]
pub proof fn vlc_raw_read_bits_props(s: HtReverseVlcState, n: nat)
    requires
        n <= 64,
        vlc_raw_read_bits(s, n).0.is_ok(),
    ensures
        ({
            let (res, end) = vlc_raw_read_bits(s, n);
            let val = res.get_Ok_0();
            end.input == s.input
                && end.maximum_work_units == s.maximum_work_units
                && end.bits_read == s.bits_read + n
                && (n < 64 ==> (val >> (n as u64)) == 0u64)
        }),
    decreases n,
{
    if n == 0 {
        assert((0u64 >> 0u64) == 0u64) by (bit_vector);
    } else {
        let r = ht_reverse_vlc_read(s);
        vlc_raw_read_bits_props(r.1, (n - 1) as nat);
        let bit = r.0.get_Ok_0();
        let hi = vlc_raw_read_bits(r.1, (n - 1) as nat).0.get_Ok_0();
        let val = (hi << 1u64) | if bit { 1u64 } else { 0u64 };
        if n < 64 {
            let nm1 = (n - 1) as u64;
            let nu = n as u64;
            assert((val >> nu) == 0u64) by (bit_vector)
                requires
                    nu < 64u64,
                    nu > 0u64,
                    nm1 == sub(nu, 1u64),
                    (hi >> nm1) == 0u64,
                    val == ((hi << 1u64) | if bit { 1u64 } else { 0u64 });
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn vlc_raw_read_bits_concat(s: HtReverseVlcState, a: nat, b: nat)
    requires
        a + b <= 64,
        vlc_raw_read_bits(s, a).0.is_ok(),
        vlc_raw_read_bits(vlc_raw_read_bits(s, a).1, b).0.is_ok(),
    ensures
        ({
            let (r1, mid) = vlc_raw_read_bits(s, a);
            let (r2, end) = vlc_raw_read_bits(mid, b);
            let lo = r1.get_Ok_0();
            let hi = r2.get_Ok_0();
            let combined = if a == 64 { lo } else { lo | (hi << (a as u64)) };
            vlc_raw_read_bits(s, a + b) == (Ok::<u64, crate::DecodeError>(combined), end)
        }),
    decreases a,
{
    if a == 0 {
        let hi = vlc_raw_read_bits(s, b).0.get_Ok_0();
        assert((0u64 | (hi << 0u64)) == hi) by (bit_vector);
    } else {
        let r = ht_reverse_vlc_read(s);
        let bit = r.0.get_Ok_0();
        let bbit: u64 = if bit { 1u64 } else { 0u64 };
        vlc_raw_read_bits_props(r.1, (a - 1) as nat);
        vlc_raw_read_bits_concat(r.1, (a - 1) as nat, b);
        let lo_rest = vlc_raw_read_bits(r.1, (a - 1) as nat).0.get_Ok_0();
        let mid = vlc_raw_read_bits(r.1, (a - 1) as nat).1;
        let hi = vlc_raw_read_bits(mid, b).0.get_Ok_0();
        if a == 64 {
            assert(b == 0);
            assert(hi == 0u64);
            let lo = (lo_rest << 1u64) | bbit;
            assert((((lo_rest | (0u64 << 63u64)) << 1u64) | bbit) == lo) by (bit_vector)
                requires lo == ((lo_rest << 1u64) | bbit);
        } else {
            let am1 = (a - 1) as u64;
            let au = a as u64;
            let lo = (lo_rest << 1u64) | bbit;
            assert((((lo_rest | (hi << am1)) << 1u64) | bbit) == (lo | (hi << au))) by (bit_vector)
                requires
                    1u64 <= au < 64u64,
                    am1 == sub(au, 1u64),
                    bbit <= 1u64,
                    lo == ((lo_rest << 1u64) | bbit);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn vlc_raw_read_bits_split(s: HtReverseVlcState, a: nat, b: nat)
    requires
        a + b <= 64,
        vlc_raw_read_bits(s, a + b).0.is_ok(),
    ensures
        ({
            let (full_r, end) = vlc_raw_read_bits(s, a + b);
            let full = full_r.get_Ok_0();
            let lo = full & low_mask_u64(a as u8);
            let hi = if a == 64 { 0u64 } else { full >> (a as u64) };
            let (r1, mid) = vlc_raw_read_bits(s, a);
            r1 == Ok::<u64, crate::DecodeError>(lo)
                && vlc_raw_read_bits(mid, b) == (Ok::<u64, crate::DecodeError>(hi), end)
        }),
    decreases a,
{
    if a == 0 {
        let full = vlc_raw_read_bits(s, b).0.get_Ok_0();
        assert((full & 0u64) == 0u64 && (full >> 0u64) == full) by (bit_vector);
    } else {
        let r = ht_reverse_vlc_read(s);
        let bit = r.0.get_Ok_0();
        let bbit: u64 = if bit { 1u64 } else { 0u64 };
        vlc_raw_read_bits_split(r.1, (a - 1) as nat, b);
        let tail = vlc_raw_read_bits(r.1, ((a - 1) + b) as nat).0.get_Ok_0();
        let full = (tail << 1u64) | bbit;
        if a == 64 {
            assert(b == 0);
            assert(vlc_raw_read_bits(r.1, 63).0.is_ok());
            vlc_raw_read_bits_props(r.1, 63);
            let m63 = low_mask_u64(63);
            assert(((tail & m63) << 1u64 | bbit) == (full & u64::MAX)) by (bit_vector)
                requires
                    m63 == u64::MAX >> 1u64,
                    (tail >> 63u64) == 0u64,
                    bbit <= 1u64,
                    full == ((tail << 1u64) | bbit);
        } else {
            vlc_raw_read_bits_props(r.1, ((a - 1) + b) as nat);
            let abm1 = ((a - 1) + b) as u64;
            assert((tail >> 63u64) == 0u64) by (bit_vector)
                requires abm1 <= 63u64, (tail >> abm1) == 0u64;
            let am1 = (a - 1) as u64;
            let au = a as u64;
            let ma = low_mask_u64(a as u8);
            let mam1 = low_mask_u64((a - 1) as u8);
            assert(
                (((tail & mam1) << 1u64) | bbit) == (full & ma)
                    && (tail >> am1) == (full >> au)
            ) by (bit_vector)
                requires
                    1u64 <= au < 64u64,
                    am1 == sub(au, 1u64),
                    bbit <= 1u64,
                    (tail >> 63u64) == 0u64,
                    full == ((tail << 1u64) | bbit),
                    ma == u64::MAX >> sub(64u64, au),
                    mam1 == if am1 == 0u64 { 0u64 } else { u64::MAX >> sub(64u64, am1) };
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn vlc_read_initial_byte(input: Seq<u8>, max_work: u64)
    requires
        2 <= input.len() <= 4079,
        max_work >= 4,
    ensures
        ({
            let init = ht_reverse_vlc_initial(input, max_work);
            let term = (input.len() - 2) as usize;
            let n0 = vlc_byte_bits(input, term as nat);
            let nib = (input[term as int] >> 4u8) & if n0 == 3 { 7u8 } else { 15u8 };
            let res = vlc_raw_read_bits(init.get_Ok_0(), n0);
            init.is_ok()
                && res.0 == Ok::<u64, crate::DecodeError>(nib as u64)
                && vlc_at_boundary(res.1, term)
        }),
{
    reveal_with_fuel(vlc_raw_read_bits, 5);
    let init = ht_reverse_vlc_initial(input, max_work).get_Ok_0();
    let term = (input.len() - 2) as usize;
    let val = input[term as int];
    let n0 = vlc_byte_bits(input, term as nat);
    let b0 = (val >> 4u8) & 1u8 != 0;
    let b1 = (val >> 5u8) & 1u8 != 0;
    let b2 = (val >> 6u8) & 1u8 != 0;
    let b3 = (val >> 7u8) & 1u8 != 0;
    let s1 = ht_reverse_vlc_read(init).1;
    let s2 = ht_reverse_vlc_read(s1).1;
    let s3 = ht_reverse_vlc_read(s2).1;
    if n0 == 3 {
        let nib = (val >> 4u8) & 7u8;
        let v3 = ((((0u64 << 1u64) | if b2 { 1u64 } else { 0u64 }) << 1u64)
            | if b1 { 1u64 } else { 0u64 }) << 1u64 | if b0 { 1u64 } else { 0u64 };
        assert(v3 == nib as u64) by (bit_vector)
            requires
                nib == ((val >> 4u8) & 7u8),
                b0 == (((val >> 4u8) & 1u8) != 0),
                b1 == (((val >> 5u8) & 1u8) != 0),
                b2 == (((val >> 6u8) & 1u8) != 0),
                v3 == ((((((0u64 << 1u64) | if b2 { 1u64 } else { 0u64 }) << 1u64)
                    | if b1 { 1u64 } else { 0u64 }) << 1u64) | if b0 { 1u64 } else { 0u64 });
        assert(vlc_raw_read_bits(init, 3) == (Ok::<u64, crate::DecodeError>(nib as u64), s3));
        assert(vlc_at_boundary(s3, term));
    } else {
        let s4 = ht_reverse_vlc_read(s3).1;
        let nib = (val >> 4u8) & 15u8;
        let v4 = (((((((0u64 << 1u64) | if b3 { 1u64 } else { 0u64 }) << 1u64)
            | if b2 { 1u64 } else { 0u64 }) << 1u64) | if b1 { 1u64 } else { 0u64 }) << 1u64)
            | if b0 { 1u64 } else { 0u64 };
        assert(v4 == nib as u64) by (bit_vector)
            requires
                nib == ((val >> 4u8) & 15u8),
                b0 == (((val >> 4u8) & 1u8) != 0),
                b1 == (((val >> 5u8) & 1u8) != 0),
                b2 == (((val >> 6u8) & 1u8) != 0),
                b3 == (((val >> 7u8) & 1u8) != 0),
                v4 == (((((((0u64 << 1u64) | if b3 { 1u64 } else { 0u64 }) << 1u64)
                    | if b2 { 1u64 } else { 0u64 }) << 1u64) | if b1 { 1u64 } else { 0u64 })
                    << 1u64) | if b0 { 1u64 } else { 0u64 };
        assert(vlc_raw_read_bits(init, 4) == (Ok::<u64, crate::DecodeError>(nib as u64), s4));
        assert(vlc_at_boundary(s4, term));
    }
}

#[verifier::spinoff_prover]
pub proof fn vlc_read_full_byte(s: HtReverseVlcState, remaining: usize)
    requires
        remaining > 0,
        vlc_at_boundary(s, remaining),
        s.bits_read + 8 <= s.maximum_work_units,
    ensures
        ({
            let idx = (remaining - 1) as usize;
            let nb = vlc_byte_bits(s.input, idx as nat);
            let val = s.input[idx as int];
            let chunk: u64 = if nb == 7 { (val & 0x7fu8) as u64 } else { val as u64 };
            let res = vlc_raw_read_bits(s, nb);
            res.0 == Ok::<u64, crate::DecodeError>(chunk)
                && vlc_at_boundary(res.1, idx)
        }),
{
    reveal_with_fuel(vlc_raw_read_bits, 9);
    let idx = (remaining - 1) as usize;
    let nb = vlc_byte_bits(s.input, idx as nat);
    let val = s.input[idx as int];
    let b0 = (val >> 0u8) & 1u8 != 0;
    let b1 = (val >> 1u8) & 1u8 != 0;
    let b2 = (val >> 2u8) & 1u8 != 0;
    let b3 = (val >> 3u8) & 1u8 != 0;
    let b4 = (val >> 4u8) & 1u8 != 0;
    let b5 = (val >> 5u8) & 1u8 != 0;
    let b6 = (val >> 6u8) & 1u8 != 0;
    let b7 = (val >> 7u8) & 1u8 != 0;
    let s1 = ht_reverse_vlc_read(s).1;
    let s2 = ht_reverse_vlc_read(s1).1;
    let s3 = ht_reverse_vlc_read(s2).1;
    let s4 = ht_reverse_vlc_read(s3).1;
    let s5 = ht_reverse_vlc_read(s4).1;
    let s6 = ht_reverse_vlc_read(s5).1;
    let s7 = ht_reverse_vlc_read(s6).1;
    if nb == 7 {
        let v7 = ((((((((((((0u64 << 1u64) | if b6 { 1u64 } else { 0u64 }) << 1u64)
            | if b5 { 1u64 } else { 0u64 }) << 1u64) | if b4 { 1u64 } else { 0u64 }) << 1u64)
            | if b3 { 1u64 } else { 0u64 }) << 1u64) | if b2 { 1u64 } else { 0u64 }) << 1u64)
            | if b1 { 1u64 } else { 0u64 }) << 1u64 | if b0 { 1u64 } else { 0u64 };
        assert(v7 == (val & 0x7fu8) as u64) by (bit_vector)
            requires
                b0 == (((val >> 0u8) & 1u8) != 0),
                b1 == (((val >> 1u8) & 1u8) != 0),
                b2 == (((val >> 2u8) & 1u8) != 0),
                b3 == (((val >> 3u8) & 1u8) != 0),
                b4 == (((val >> 4u8) & 1u8) != 0),
                b5 == (((val >> 5u8) & 1u8) != 0),
                b6 == (((val >> 6u8) & 1u8) != 0),
                v7 == (((((((((((((0u64 << 1u64) | if b6 { 1u64 } else { 0u64 }) << 1u64)
                    | if b5 { 1u64 } else { 0u64 }) << 1u64) | if b4 { 1u64 } else { 0u64 })
                    << 1u64) | if b3 { 1u64 } else { 0u64 }) << 1u64)
                    | if b2 { 1u64 } else { 0u64 }) << 1u64) | if b1 { 1u64 } else { 0u64 })
                    << 1u64) | if b0 { 1u64 } else { 0u64 };
        assert(vlc_raw_read_bits(s, 7) == (Ok::<u64, crate::DecodeError>((val & 0x7fu8) as u64), s7));
        assert(vlc_at_boundary(s7, idx));
    } else {
        let s8 = ht_reverse_vlc_read(s7).1;
        let v8 = ((((((((((((((0u64 << 1u64) | if b7 { 1u64 } else { 0u64 }) << 1u64)
            | if b6 { 1u64 } else { 0u64 }) << 1u64) | if b5 { 1u64 } else { 0u64 }) << 1u64)
            | if b4 { 1u64 } else { 0u64 }) << 1u64) | if b3 { 1u64 } else { 0u64 }) << 1u64)
            | if b2 { 1u64 } else { 0u64 }) << 1u64) | if b1 { 1u64 } else { 0u64 }) << 1u64
            | if b0 { 1u64 } else { 0u64 };
        assert(v8 == val as u64) by (bit_vector)
            requires
                b0 == (((val >> 0u8) & 1u8) != 0),
                b1 == (((val >> 1u8) & 1u8) != 0),
                b2 == (((val >> 2u8) & 1u8) != 0),
                b3 == (((val >> 3u8) & 1u8) != 0),
                b4 == (((val >> 4u8) & 1u8) != 0),
                b5 == (((val >> 5u8) & 1u8) != 0),
                b6 == (((val >> 6u8) & 1u8) != 0),
                b7 == (((val >> 7u8) & 1u8) != 0),
                v8 == (((((((((((((((0u64 << 1u64) | if b7 { 1u64 } else { 0u64 }) << 1u64)
                    | if b6 { 1u64 } else { 0u64 }) << 1u64) | if b5 { 1u64 } else { 0u64 })
                    << 1u64) | if b4 { 1u64 } else { 0u64 }) << 1u64)
                    | if b3 { 1u64 } else { 0u64 }) << 1u64) | if b2 { 1u64 } else { 0u64 })
                    << 1u64) | if b1 { 1u64 } else { 0u64 }) << 1u64)
                    | if b0 { 1u64 } else { 0u64 };
        assert(vlc_raw_read_bits(s, 8) == (Ok::<u64, crate::DecodeError>(val as u64), s8));
        assert(vlc_at_boundary(s8, idx));
    }
}

#[verifier::spinoff_prover]
pub proof fn vlc_read_four_bytes_swar(s: HtReverseVlcState, remaining: usize)
    requires
        remaining >= 4,
        vlc_at_boundary(s, remaining),
        s.bits_read + 32 <= s.maximum_work_units,
        ({
            let b0 = s.input[(remaining - 1) as int];
            let b1 = s.input[(remaining - 2) as int];
            let b2 = s.input[(remaining - 3) as int];
            let b3 = s.input[(remaining - 4) as int];
            let w: u32 = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
            let z: u32 = (!w) & 0x7f7f_7f7fu32;
            (z.wrapping_sub(0x0101_0101u32) & 0x8080_8080u32) == 0u32
        }),
    ensures
        ({
            let b0 = s.input[(remaining - 1) as int];
            let b1 = s.input[(remaining - 2) as int];
            let b2 = s.input[(remaining - 3) as int];
            let b3 = s.input[(remaining - 4) as int];
            let w: u32 = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
            let res = vlc_raw_read_bits(s, 32);
            res.0 == Ok::<u64, crate::DecodeError>(w as u64)
                && vlc_at_boundary(res.1, (remaining - 4) as usize)
                && vlc_byte_bits(s.input, (remaining - 1) as nat) == 8
                && vlc_byte_bits(s.input, (remaining - 2) as nat) == 8
                && vlc_byte_bits(s.input, (remaining - 3) as nat) == 8
                && vlc_byte_bits(s.input, (remaining - 4) as nat) == 8
        }),
{
    let b0 = s.input[(remaining - 1) as int];
    let b1 = s.input[(remaining - 2) as int];
    let b2 = s.input[(remaining - 3) as int];
    let b3 = s.input[(remaining - 4) as int];
    let w: u32 = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
    let z: u32 = (!w) & 0x7f7f_7f7fu32;
    assert(
        (b0 % 128u8) != 127u8 && (b1 % 128u8) != 127u8
            && (b2 % 128u8) != 127u8 && (b3 % 128u8) != 127u8
    ) by (bit_vector)
        requires
            w == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)),
            z == ((!w) & 0x7f7f_7f7fu32),
            (z.wrapping_sub(0x0101_0101u32) & 0x8080_8080u32) == 0u32;

    vlc_read_full_byte(s, remaining);
    let s1 = vlc_raw_read_bits(s, 8).1;
    vlc_raw_read_bits_props(s, 8);
    vlc_read_full_byte(s1, (remaining - 1) as usize);
    let s2 = vlc_raw_read_bits(s1, 8).1;
    vlc_raw_read_bits_props(s1, 8);
    vlc_read_full_byte(s2, (remaining - 2) as usize);
    let s3 = vlc_raw_read_bits(s2, 8).1;
    vlc_raw_read_bits_props(s2, 8);
    vlc_read_full_byte(s3, (remaining - 3) as usize);

    vlc_raw_read_bits_concat(s, 8, 8);
    vlc_raw_read_bits_concat(s, 16, 8);
    vlc_raw_read_bits_concat(s, 24, 8);
    let c16 = (b0 as u64) | ((b1 as u64) << 8u64);
    let c24 = c16 | ((b2 as u64) << 16u64);
    let c32 = c24 | ((b3 as u64) << 24u64);
    assert(c32 == w as u64) by (bit_vector)
        requires
            w == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)),
            c16 == ((b0 as u64) | ((b1 as u64) << 8u64)),
            c24 == (c16 | ((b2 as u64) << 16u64)),
            c32 == (c24 | ((b3 as u64) << 24u64));
}

// ============================================================================
// 4. Forward MagSgn 64-bit buffer model, SWAR refill, centering, and finish
// ============================================================================

pub open spec fn magsgn_at_boundary(s: HtMagSgnState, pos: usize, prev_ff: bool) -> bool {
    s.input.len() <= 65534
        && pos <= s.input.len()
        && s.next_byte == pos
        && s.previous_was_ff == prev_ff
        && (s.has_byte ==> s.last_bit < 8)
        && ((s.has_byte && s.current_is_physical) ==> s.next_byte >= 1)
        && ((s.has_byte && !s.current_is_physical) ==> s.next_byte == s.input.len())
        && (!s.has_byte || s.next_bit > s.last_bit)
}

pub open spec fn magsgn_read_bits_spec(s: HtMagSgnState, n: nat)
    -> (Result<u64, crate::DecodeError>, HtMagSgnState)
    decreases n,
{
    if n == 0 {
        (Ok(0u64), s)
    } else {
        let r = ht_magsgn_read(s);
        match r.0 {
            Err(e) => (Err(e), r.1),
            Ok(bit) => {
                let rest = magsgn_read_bits_spec(r.1, (n - 1) as nat);
                match rest.0 {
                    Err(e) => (Err(e), rest.1),
                    Ok(hi) => (Ok((hi << 1u64) | if bit { 1u64 } else { 0u64 }), rest.1),
                }
            },
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn magsgn_read_bits_hi_zero(s: HtMagSgnState, n: nat)
    requires
        n <= 64,
        magsgn_read_bits_spec(s, n).0.is_ok(),
    ensures
        ({
            let (res, end) = magsgn_read_bits_spec(s, n);
            let val = res.get_Ok_0();
            end.input == s.input
                && end.maximum_work_units == s.maximum_work_units
                && end.work_units == s.work_units + n
                && end.physical_bits_read + end.fill_bits_read
                    == s.physical_bits_read + s.fill_bits_read + n
                && end.physical_bits_read >= s.physical_bits_read
                && end.fill_bits_read >= s.fill_bits_read
                && (n < 64 ==> (val >> (n as u64)) == 0u64)
        }),
    decreases n,
{
    if n == 0 {
        assert((0u64 >> 0u64) == 0u64) by (bit_vector);
    } else {
        let r = ht_magsgn_read(s);
        magsgn_read_bits_hi_zero(r.1, (n - 1) as nat);
        let bit = r.0.get_Ok_0();
        let hi = magsgn_read_bits_spec(r.1, (n - 1) as nat).0.get_Ok_0();
        let val = (hi << 1u64) | if bit { 1u64 } else { 0u64 };
        if n < 64 {
            let nm1 = (n - 1) as u64;
            let nu = n as u64;
            assert((val >> nu) == 0u64) by (bit_vector)
                requires
                    nu < 64u64,
                    nu > 0u64,
                    nm1 == sub(nu, 1u64),
                    (hi >> nm1) == 0u64,
                    val == ((hi << 1u64) | if bit { 1u64 } else { 0u64 });
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn magsgn_read_bits_props(s: HtMagSgnState, n: nat)
    requires
        n <= 64,
        s.next_byte <= s.input.len(),
        s.has_byte ==> s.last_bit < 8,
        (s.has_byte && s.current_is_physical) ==> s.next_byte >= 1,
        (s.has_byte && !s.current_is_physical) ==> s.next_byte == s.input.len(),
        magsgn_read_bits_spec(s, n).0.is_ok(),
    ensures
        ({
            let (res, end) = magsgn_read_bits_spec(s, n);
            let val = res.get_Ok_0();
            end.input == s.input
                && end.next_byte <= end.input.len()
                && (end.has_byte ==> end.last_bit < 8)
                && ((end.has_byte && end.current_is_physical) ==> end.next_byte >= 1)
                && ((end.has_byte && !end.current_is_physical) ==> end.next_byte == end.input.len())
                && end.maximum_work_units == s.maximum_work_units
                && end.work_units == s.work_units + n
                && end.physical_bits_read + end.fill_bits_read
                    == s.physical_bits_read + s.fill_bits_read + n
                && end.physical_bits_read >= s.physical_bits_read
                && end.fill_bits_read >= s.fill_bits_read
                && (n < 64 ==> (val >> (n as u64)) == 0u64)
        }),
    decreases n,
{
    if n == 0 {
        assert((0u64 >> 0u64) == 0u64) by (bit_vector);
    } else {
        let r = ht_magsgn_read(s);
        magsgn_read_bits_props(r.1, (n - 1) as nat);
        let bit = r.0.get_Ok_0();
        let hi = magsgn_read_bits_spec(r.1, (n - 1) as nat).0.get_Ok_0();
        let val = (hi << 1u64) | if bit { 1u64 } else { 0u64 };
        if n < 64 {
            let nm1 = (n - 1) as u64;
            let nu = n as u64;
            assert((val >> nu) == 0u64) by (bit_vector)
                requires
                    nu < 64u64,
                    nu > 0u64,
                    nm1 == sub(nu, 1u64),
                    (hi >> nm1) == 0u64,
                    val == ((hi << 1u64) | if bit { 1u64 } else { 0u64 });
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn magsgn_read_bits_concat(s: HtMagSgnState, a: nat, b: nat)
    requires
        a + b <= 64,
        magsgn_read_bits_spec(s, a).0.is_ok(),
        magsgn_read_bits_spec(magsgn_read_bits_spec(s, a).1, b).0.is_ok(),
    ensures
        ({
            let (r1, mid) = magsgn_read_bits_spec(s, a);
            let (r2, end) = magsgn_read_bits_spec(mid, b);
            let lo = r1.get_Ok_0();
            let hi = r2.get_Ok_0();
            let combined = if a == 64 { lo } else { lo | (hi << (a as u64)) };
            magsgn_read_bits_spec(s, a + b) == (Ok::<u64, crate::DecodeError>(combined), end)
        }),
    decreases a,
{
    if a == 0 {
        let hi = magsgn_read_bits_spec(s, b).0.get_Ok_0();
        assert((0u64 | (hi << 0u64)) == hi) by (bit_vector);
    } else {
        let r = ht_magsgn_read(s);
        let bit = r.0.get_Ok_0();
        let bbit: u64 = if bit { 1u64 } else { 0u64 };
        magsgn_read_bits_hi_zero(r.1, (a - 1) as nat);
        magsgn_read_bits_concat(r.1, (a - 1) as nat, b);
        let lo_rest = magsgn_read_bits_spec(r.1, (a - 1) as nat).0.get_Ok_0();
        let mid = magsgn_read_bits_spec(r.1, (a - 1) as nat).1;
        let hi = magsgn_read_bits_spec(mid, b).0.get_Ok_0();
        if a == 64 {
            assert(b == 0);
            assert(hi == 0u64);
            let lo = (lo_rest << 1u64) | bbit;
            assert((((lo_rest | (0u64 << 63u64)) << 1u64) | bbit) == lo) by (bit_vector)
                requires lo == ((lo_rest << 1u64) | bbit);
        } else {
            let am1 = (a - 1) as u64;
            let au = a as u64;
            let lo = (lo_rest << 1u64) | bbit;
            assert((((lo_rest | (hi << am1)) << 1u64) | bbit) == (lo | (hi << au))) by (bit_vector)
                requires
                    1u64 <= au < 64u64,
                    am1 == sub(au, 1u64),
                    bbit <= 1u64,
                    lo == ((lo_rest << 1u64) | bbit);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn magsgn_read_bits_split(s: HtMagSgnState, a: nat, b: nat)
    requires
        a + b <= 64,
        magsgn_read_bits_spec(s, a + b).0.is_ok(),
    ensures
        ({
            let (full_r, end) = magsgn_read_bits_spec(s, a + b);
            let full = full_r.get_Ok_0();
            let lo = full & low_mask_u64(a as u8);
            let hi = if a == 64 { 0u64 } else { full >> (a as u64) };
            let (r1, mid) = magsgn_read_bits_spec(s, a);
            r1 == Ok::<u64, crate::DecodeError>(lo)
                && magsgn_read_bits_spec(mid, b) == (Ok::<u64, crate::DecodeError>(hi), end)
        }),
    decreases a,
{
    if a == 0 {
        let full = magsgn_read_bits_spec(s, b).0.get_Ok_0();
        assert((full & 0u64) == 0u64 && (full >> 0u64) == full) by (bit_vector);
    } else {
        let r = ht_magsgn_read(s);
        let bit = r.0.get_Ok_0();
        let bbit: u64 = if bit { 1u64 } else { 0u64 };
        magsgn_read_bits_split(r.1, (a - 1) as nat, b);
        let tail = magsgn_read_bits_spec(r.1, ((a - 1) + b) as nat).0.get_Ok_0();
        let full = (tail << 1u64) | bbit;
        if a == 64 {
            assert(b == 0);
            magsgn_read_bits_hi_zero(r.1, 63);
            let m63 = low_mask_u64(63);
            assert((((tail & m63) << 1u64) | bbit) == (full & u64::MAX)) by (bit_vector)
                requires
                    m63 == u64::MAX >> 1u64,
                    (tail >> 63u64) == 0u64,
                    bbit <= 1u64,
                    full == ((tail << 1u64) | bbit);
        } else {
            magsgn_read_bits_hi_zero(r.1, ((a - 1) + b) as nat);
            let abm1 = ((a - 1) + b) as u64;
            assert((tail >> 63u64) == 0u64) by (bit_vector)
                requires abm1 <= 63u64, (tail >> abm1) == 0u64;
            let am1 = (a - 1) as u64;
            let au = a as u64;
            let ma = low_mask_u64(a as u8);
            let mam1 = low_mask_u64((a - 1) as u8);
            assert(
                (((tail & mam1) << 1u64) | bbit) == (full & ma)
                    && (tail >> am1) == (full >> au)
            ) by (bit_vector)
                requires
                    1u64 <= au < 64u64,
                    am1 == sub(au, 1u64),
                    bbit <= 1u64,
                    (tail >> 63u64) == 0u64,
                    full == ((tail << 1u64) | bbit),
                    ma == u64::MAX >> sub(64u64, au),
                    mam1 == if am1 == 0u64 { 0u64 } else { u64::MAX >> sub(64u64, am1) };
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn magsgn_read_full_byte(s: HtMagSgnState, pos: usize, prev_ff: bool)
    requires
        magsgn_at_boundary(s, pos, prev_ff),
        s.work_units + 8 <= s.maximum_work_units,
        s.physical_bits_read + 8 <= u64::MAX,
        s.fill_bits_read + 8 <= u64::MAX,
        pos < s.input.len() ==> (!prev_ff || s.input[pos as int] < 128u8),
    ensures
        ({
            let nb: nat = if prev_ff { 7nat } else { 8nat };
            let val: u8 = if pos < s.input.len() { s.input[pos as int] } else { 0xffu8 };
            let chunk: u64 = if pos < s.input.len() {
                val as u64
            } else if prev_ff {
                0x7fu64
            } else {
                0xffu64
            };
            let next_pos: usize = if pos < s.input.len() { (pos + 1) as usize } else { pos };
            let next_ff: bool = val == 0xffu8;
            let res = magsgn_read_bits_spec(s, nb);
            res.0 == Ok::<u64, crate::DecodeError>(chunk)
                && magsgn_at_boundary(res.1, next_pos, next_ff)
        }),
{
    reveal_with_fuel(magsgn_read_bits_spec, 9);
    let phys = pos < s.input.len();
    let val: u8 = if phys { s.input[pos as int] } else { 0xffu8 };
    let b0 = (val >> 0u8) & 1u8 != 0;
    let b1 = (val >> 1u8) & 1u8 != 0;
    let b2 = (val >> 2u8) & 1u8 != 0;
    let b3 = (val >> 3u8) & 1u8 != 0;
    let b4 = (val >> 4u8) & 1u8 != 0;
    let b5 = (val >> 5u8) & 1u8 != 0;
    let b6 = (val >> 6u8) & 1u8 != 0;
    let b7 = (val >> 7u8) & 1u8 != 0;
    let s1 = ht_magsgn_read(s).1;
    let s2 = ht_magsgn_read(s1).1;
    let s3 = ht_magsgn_read(s2).1;
    let s4 = ht_magsgn_read(s3).1;
    let s5 = ht_magsgn_read(s4).1;
    let s6 = ht_magsgn_read(s5).1;
    let s7 = ht_magsgn_read(s6).1;
    let next_pos: usize = if phys { (pos + 1) as usize } else { pos };
    let next_ff: bool = val == 0xffu8;
    if prev_ff {
        let v7 = ((((((((((((0u64 << 1u64) | if b6 { 1u64 } else { 0u64 }) << 1u64)
            | if b5 { 1u64 } else { 0u64 }) << 1u64) | if b4 { 1u64 } else { 0u64 }) << 1u64)
            | if b3 { 1u64 } else { 0u64 }) << 1u64) | if b2 { 1u64 } else { 0u64 }) << 1u64)
            | if b1 { 1u64 } else { 0u64 }) << 1u64 | if b0 { 1u64 } else { 0u64 };
        let expected: u64 = if phys { val as u64 } else { 0x7fu64 };
        assert(v7 == expected) by (bit_vector)
            requires
                (phys ==> val < 128u8),
                (!phys ==> val == 0xffu8),
                expected == if phys { val as u64 } else { 0x7fu64 },
                b0 == (((val >> 0u8) & 1u8) != 0),
                b1 == (((val >> 1u8) & 1u8) != 0),
                b2 == (((val >> 2u8) & 1u8) != 0),
                b3 == (((val >> 3u8) & 1u8) != 0),
                b4 == (((val >> 4u8) & 1u8) != 0),
                b5 == (((val >> 5u8) & 1u8) != 0),
                b6 == (((val >> 6u8) & 1u8) != 0),
                v7 == (((((((((((((0u64 << 1u64) | if b6 { 1u64 } else { 0u64 }) << 1u64)
                    | if b5 { 1u64 } else { 0u64 }) << 1u64) | if b4 { 1u64 } else { 0u64 })
                    << 1u64) | if b3 { 1u64 } else { 0u64 }) << 1u64)
                    | if b2 { 1u64 } else { 0u64 }) << 1u64) | if b1 { 1u64 } else { 0u64 })
                    << 1u64) | if b0 { 1u64 } else { 0u64 };
        assert(magsgn_read_bits_spec(s, 7) == (Ok::<u64, crate::DecodeError>(expected), s7));
        assert(magsgn_at_boundary(s7, next_pos, next_ff));
    } else {
        let s8 = ht_magsgn_read(s7).1;
        let v8 = ((((((((((((((0u64 << 1u64) | if b7 { 1u64 } else { 0u64 }) << 1u64)
            | if b6 { 1u64 } else { 0u64 }) << 1u64) | if b5 { 1u64 } else { 0u64 }) << 1u64)
            | if b4 { 1u64 } else { 0u64 }) << 1u64) | if b3 { 1u64 } else { 0u64 }) << 1u64)
            | if b2 { 1u64 } else { 0u64 }) << 1u64) | if b1 { 1u64 } else { 0u64 }) << 1u64
            | if b0 { 1u64 } else { 0u64 };
        assert(v8 == val as u64) by (bit_vector)
            requires
                b0 == (((val >> 0u8) & 1u8) != 0),
                b1 == (((val >> 1u8) & 1u8) != 0),
                b2 == (((val >> 2u8) & 1u8) != 0),
                b3 == (((val >> 3u8) & 1u8) != 0),
                b4 == (((val >> 4u8) & 1u8) != 0),
                b5 == (((val >> 5u8) & 1u8) != 0),
                b6 == (((val >> 6u8) & 1u8) != 0),
                b7 == (((val >> 7u8) & 1u8) != 0),
                v8 == (((((((((((((((0u64 << 1u64) | if b7 { 1u64 } else { 0u64 }) << 1u64)
                    | if b6 { 1u64 } else { 0u64 }) << 1u64) | if b5 { 1u64 } else { 0u64 })
                    << 1u64) | if b4 { 1u64 } else { 0u64 }) << 1u64)
                    | if b3 { 1u64 } else { 0u64 }) << 1u64) | if b2 { 1u64 } else { 0u64 })
                    << 1u64) | if b1 { 1u64 } else { 0u64 }) << 1u64)
                    | if b0 { 1u64 } else { 0u64 };
        assert(magsgn_read_bits_spec(s, 8) == (Ok::<u64, crate::DecodeError>(val as u64), s8));
        assert(magsgn_at_boundary(s8, next_pos, next_ff));
    }
}

#[verifier::spinoff_prover]
pub proof fn magsgn_read_four_bytes_swar(s: HtMagSgnState, pos: usize)
    requires
        magsgn_at_boundary(s, pos, false),
        pos + 4 <= s.input.len(),
        s.work_units + 32 <= s.maximum_work_units,
        s.physical_bits_read + 32 <= u64::MAX,
        s.fill_bits_read + 32 <= u64::MAX,
        ({
            let b0 = s.input[pos as int];
            let b1 = s.input[(pos + 1) as int];
            let b2 = s.input[(pos + 2) as int];
            let b3 = s.input[(pos + 3) as int];
            let w: u32 = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
            ((!w).wrapping_sub(0x0101_0101u32) & w & 0x8080_8080u32) == 0u32
        }),
    ensures
        ({
            let b0 = s.input[pos as int];
            let b1 = s.input[(pos + 1) as int];
            let b2 = s.input[(pos + 2) as int];
            let b3 = s.input[(pos + 3) as int];
            let w: u32 = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
            let res = magsgn_read_bits_spec(s, 32);
            res.0 == Ok::<u64, crate::DecodeError>(w as u64)
                && magsgn_at_boundary(res.1, (pos + 4) as usize, false)
        }),
{
    let b0 = s.input[pos as int];
    let b1 = s.input[(pos + 1) as int];
    let b2 = s.input[(pos + 2) as int];
    let b3 = s.input[(pos + 3) as int];
    let w: u32 = (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32);
    assert(b0 != 0xffu8 && b1 != 0xffu8 && b2 != 0xffu8 && b3 != 0xffu8) by (bit_vector)
        requires
            w == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)),
            ((!w).wrapping_sub(0x0101_0101u32) & w & 0x8080_8080u32) == 0u32;

    magsgn_read_full_byte(s, pos, false);
    let s1 = magsgn_read_bits_spec(s, 8).1;
    magsgn_read_bits_props(s, 8);
    magsgn_read_full_byte(s1, (pos + 1) as usize, false);
    let s2 = magsgn_read_bits_spec(s1, 8).1;
    magsgn_read_bits_props(s1, 8);
    magsgn_read_full_byte(s2, (pos + 2) as usize, false);
    let s3 = magsgn_read_bits_spec(s2, 8).1;
    magsgn_read_bits_props(s2, 8);
    magsgn_read_full_byte(s3, (pos + 3) as usize, false);

    magsgn_read_bits_concat(s, 8, 8);
    magsgn_read_bits_concat(s, 16, 8);
    magsgn_read_bits_concat(s, 24, 8);
    let c16 = (b0 as u64) | ((b1 as u64) << 8u64);
    let c24 = c16 | ((b2 as u64) << 16u64);
    let c32 = c24 | ((b3 as u64) << 24u64);
    assert(c32 == w as u64) by (bit_vector)
        requires
            w == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)),
            c16 == ((b0 as u64) | ((b1 as u64) << 8u64)),
            c24 == (c16 | ((b2 as u64) << 16u64)),
            c32 == (c24 | ((b3 as u64) << 24u64));
}

#[verifier::spinoff_prover]
pub proof fn magsgn_read_two_bytes_swar(s: HtMagSgnState, pos: usize)
    requires
        magsgn_at_boundary(s, pos, false),
        pos + 2 <= s.input.len(),
        s.work_units + 16 <= s.maximum_work_units,
        s.physical_bits_read + 16 <= u64::MAX,
        s.fill_bits_read + 16 <= u64::MAX,
        s.input[pos as int] != 0xffu8,
        s.input[(pos + 1) as int] != 0xffu8,
    ensures
        ({
            let b0 = s.input[pos as int];
            let b1 = s.input[(pos + 1) as int];
            let w: u64 = (b0 as u64) | ((b1 as u64) << 8u64);
            let res = magsgn_read_bits_spec(s, 16);
            res.0 == Ok::<u64, crate::DecodeError>(w)
                && magsgn_at_boundary(res.1, (pos + 2) as usize, false)
        }),
{
    magsgn_read_full_byte(s, pos, false);
    let s1 = magsgn_read_bits_spec(s, 8).1;
    magsgn_read_bits_props(s, 8);
    magsgn_read_full_byte(s1, (pos + 1) as usize, false);
    magsgn_read_bits_concat(s, 8, 8);
}

pub open spec fn magsgn_rem_physical_bits(s: HtMagSgnState) -> nat {
    let cur = if s.has_byte && s.current_is_physical && s.next_bit <= s.last_bit && s.last_bit < 8 {
        (s.last_bit - s.next_bit + 1) as nat
    } else {
        0nat
    };
    let tail = if s.next_byte <= s.input.len() {
        ((s.input.len() - s.next_byte) * 8) as nat
    } else {
        0nat
    };
    cur + tail
}

#[verifier::spinoff_prover]
pub proof fn magsgn_finish_from_all_ones_prefix(
    s: HtMagSgnState,
    k: u8,
    rem_fuel: nat,
)
    requires
        k <= 64,
        s.input.len() <= 65534,
        s.next_byte <= s.input.len(),
        s.has_byte ==> s.last_bit < 8,
        (s.has_byte && !s.current_is_physical) ==> s.next_byte == s.input.len(),
        magsgn_read_bits_spec(s, k as nat).0 == Ok::<u64, crate::DecodeError>(low_mask_u64(k)),
        magsgn_rem_physical_bits(s) <= rem_fuel,
        ht_magsgn_finish_run(
            magsgn_read_bits_spec(s, k as nat).1,
            magsgn_rem_physical_bits(magsgn_read_bits_spec(s, k as nat).1),
        ).0.is_ok(),
    ensures
        ht_magsgn_finish_run(s, rem_fuel).0.is_ok(),
    decreases k,
{
    reveal_with_fuel(ht_magsgn_finish_run, 1);
    if !ht_magsgn_pending(s) {
        return;
    }
    if k == 0 {
        let end = s;
        // ht_magsgn_finish_run is monotone in fuel when it succeeds.
        magsgn_finish_run_fuel_mono(end, magsgn_rem_physical_bits(end), rem_fuel);
    } else {
        let r = ht_magsgn_read(s);
        let bit = r.0.get_Ok_0();
        let rest = magsgn_read_bits_spec(r.1, (k - 1) as nat).0.get_Ok_0();
        let mask_k = low_mask_u64(k);
        let mask_km1 = low_mask_u64((k - 1) as u8);
        magsgn_read_bits_hi_zero(r.1, (k - 1) as nat);
        assert(bit && rest == mask_km1) by (bit_vector)
            requires
                1u8 <= k <= 64u8,
                mask_k == if k == 64u8 { u64::MAX } else { u64::MAX >> sub(64u64, k as u64) },
                mask_km1 == if k == 1u8 { 0u64 } else { u64::MAX >> sub(64u64, sub(k as u64, 1u64)) },
                ((rest << 1u64) | if bit { 1u64 } else { 0u64 }) == mask_k,
                (rest >> sub(k as u64, 1u64)) == 0u64;
        assert(magsgn_rem_physical_bits(r.1) < magsgn_rem_physical_bits(s));
        assert(rem_fuel >= 1);
        magsgn_finish_from_all_ones_prefix(r.1, (k - 1) as u8, (rem_fuel - 1) as nat);
    }
}

#[verifier::spinoff_prover]
pub proof fn magsgn_finish_run_fuel_mono(s: HtMagSgnState, fuel1: nat, fuel2: nat)
    requires
        fuel1 <= fuel2,
        ht_magsgn_finish_run(s, fuel1).0.is_ok(),
    ensures
        ht_magsgn_finish_run(s, fuel2) == ht_magsgn_finish_run(s, fuel1),
    decreases fuel1,
{
    reveal_with_fuel(ht_magsgn_finish_run, 1);
    if ht_magsgn_pending(s) {
        let r = ht_magsgn_read(s);
        magsgn_finish_run_fuel_mono(r.1, (fuel1 - 1) as nat, (fuel2 - 1) as nat);
    }
}

#[verifier::spinoff_prover]
pub proof fn magsgn_finish_boundary_tail_step(s: HtMagSgnState, pos: usize, prev_ff: bool)
    requires
        magsgn_at_boundary(s, pos, prev_ff),
        pos < s.input.len(),
        s.input[pos as int] == if prev_ff { 0x7fu8 } else { 0xffu8 },
        s.work_units + 8 <= s.maximum_work_units,
        s.physical_bits_read + 8 <= u64::MAX,
        s.fill_bits_read + 8 <= u64::MAX,
    ensures
        ({
            let nb: u8 = if prev_ff { 7u8 } else { 8u8 };
            let next = magsgn_read_bits_spec(s, nb as nat).1;
            magsgn_read_bits_spec(s, nb as nat).0 == Ok::<u64, crate::DecodeError>(low_mask_u64(nb))
                && magsgn_at_boundary(next, (pos + 1) as usize, !prev_ff)
                && (ht_magsgn_finish_run(next, magsgn_rem_physical_bits(next)).0.is_ok()
                    ==> ht_magsgn_finish_run(s, magsgn_rem_physical_bits(s)).0.is_ok())
        }),
{
    let nb: u8 = if prev_ff { 7u8 } else { 8u8 };
    magsgn_read_full_byte(s, pos, prev_ff);
    let m = low_mask_u64(nb);
    assert(m == if prev_ff { 0x7fu64 } else { 0xffu64 }) by (bit_vector)
        requires
            nb == if prev_ff { 7u8 } else { 8u8 },
            m == u64::MAX >> sub(64u64, nb as u64);
    let next = magsgn_read_bits_spec(s, nb as nat).1;
    if ht_magsgn_finish_run(next, magsgn_rem_physical_bits(next)).0.is_ok() {
        magsgn_finish_from_all_ones_prefix(s, nb, magsgn_rem_physical_bits(s));
    }
}

// Link magsgn_read_bits_spec(s, mn) to ht_numeric_payload + ht_numeric_center!
#[verifier::spinoff_prover]
pub proof fn magsgn_read_matches_numeric_payload(
    s: HtMagSgnState,
    mn: u8,
    index: u8,
    word: u64,
    negative: bool,
    exponent: u8,
)
    requires
        mn <= 32,
        index as nat + mn as nat <= 32,
        (word as nat) < pow2(index as nat),
        magsgn_read_bits_spec(s, mn as nat).0.is_ok(),
    ensures
        ({
            let (res, end) = magsgn_read_bits_spec(s, mn as nat);
            let raw = res.get_Ok_0();
            let combined = word | (raw << (index as u64));
            let new_neg = negative || (index == 0 && (raw & 1u64) != 0);
            let new_exp = if raw == 0 {
                exponent
            } else {
                (index as nat + (64 - vstd::std_specs::bits::u64_leading_zeros(raw))) as u8
            };
            (raw as nat) < pow2(mn as nat)
                && ht_numeric_payload(s, mn as nat, index as nat, word as nat, negative, exponent)
                    == (Ok::<(nat, bool, u8), crate::DecodeError>((combined as nat, new_neg, new_exp)), end)
        }),
    decreases mn,
{
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_strictly_increases(64, 384);
    reveal_with_fuel(ht_numeric_payload, 1);
    if mn == 0 {
        assert((word | (0u64 << (index as u64))) == word && (0u64 & 1u64) == 0u64) by (bit_vector)
            requires index <= 32u8;
        assert(pow2(0) == 1);
    } else {
        let r = ht_magsgn_read(s);
        let bit = r.0.get_Ok_0();
        let next_s = r.1;
        let rest_r = magsgn_read_bits_spec(next_s, (mn - 1) as nat);
        let rest = rest_r.0.get_Ok_0();
        let raw = (rest << 1u64) | if bit { 1u64 } else { 0u64 };
        magsgn_read_bits_hi_zero(next_s, (mn - 1) as nat);
        vstd::bits::lemma_u64_pow2_no_overflow(index as nat);
        vstd::bits::lemma_u64_shl_is_mul(1u64, index as u64);
        lemma_pow2_adds(index as nat, 1);
        lemma_pow2_pos(index as nat);
        lemma_pow2_strictly_increases((index + 1) as nat, 64);
        let word1: u64 = if bit { (word as nat + pow2(index as nat)) as u64 } else { word };
        assert(word1 == if bit { word | (1u64 << (index as u64)) } else { word }) by (bit_vector)
            requires
                index < 32u8,
                (word as nat) < (1u64 << (index as u64)) as nat,
                word1 == if bit { add(word, 1u64 << (index as u64)) } else { word };
        let neg1 = negative || (index == 0 && bit);
        let exp1 = if bit { (index + 1) as u8 } else { exponent };
        magsgn_read_matches_numeric_payload(next_s, (mn - 1) as u8, (index + 1) as u8, word1, neg1, exp1);
        lemma_pow2_adds((mn - 1) as nat, 1);
        let mnm1u = (mn - 1) as u64;
        assert((rest >> 31u64) == 0u64) by (bit_vector)
            requires mnm1u <= 31u64, (rest >> mnm1u) == 0u64;
        let mnu = mn as u64;
        let idxu = index as u64;
        let idx1u = (index + 1) as u64;
        assert((word1 | (rest << idx1u)) == (word | (raw << idxu))) by (bit_vector)
            requires
                idxu < 32u64,
                idx1u == add(idxu, 1u64),
                raw == ((rest << 1u64) | if bit { 1u64 } else { 0u64 }),
                word1 == if bit { word | (1u64 << idxu) } else { word },
                (rest >> 31u64) == 0u64;
        assert(((raw & 1u64) != 0) == bit) by (bit_vector)
            requires raw == ((rest << 1u64) | if bit { 1u64 } else { 0u64 });
        assert((raw as nat) == 2 * (rest as nat) + if bit { 1nat } else { 0nat }) by (bit_vector)
            requires
                (rest >> 31u64) == 0u64,
                raw == ((rest << 1u64) | if bit { 1u64 } else { 0u64 });
        vstd::std_specs::bits::axiom_u64_leading_zeros(raw);
        vstd::std_specs::bits::axiom_u64_leading_zeros(rest);
        if rest == 0 {
            if bit {
                assert(raw == 1u64);
                let lz = vstd::std_specs::bits::u64_leading_zeros(1u64) as u32;
                assert(lz == 63u32) by (bit_vector)
                    requires
                        lz <= 64u32,
                        (1u64 >> sub(64u32, lz)) == 0u64,
                        lz < 64u32 ==> ((1u64 >> sub(63u32, lz)) & 1u64) != 0u64;
            }
        } else {
            let lz_raw = vstd::std_specs::bits::u64_leading_zeros(raw) as u32;
            let lz_rest = vstd::std_specs::bits::u64_leading_zeros(rest) as u32;
            assert(lz_raw + 1u32 == lz_rest) by (bit_vector)
                requires
                    rest != 0u64,
                    (rest >> 31u64) == 0u64,
                    raw == ((rest << 1u64) | if bit { 1u64 } else { 0u64 }),
                    lz_raw < 64u32,
                    lz_rest < 64u32,
                    (raw >> sub(64u32, lz_raw)) == 0u64,
                    ((raw >> sub(63u32, lz_raw)) & 1u64) != 0u64,
                    (rest >> sub(64u32, lz_rest)) == 0u64,
                    ((rest >> sub(63u32, lz_rest)) & 1u64) != 0u64;
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn ht_fast_center_matches_spec(
    raw: u64,
    mn: u8,
    embedded_val: bool,
    shift: u8,
)
    requires
        mn <= 32,
        shift <= 30,
        (raw as nat) < pow2(mn as nat),
    ensures
        ({
            let emb: u64 = if embedded_val { 1u64 << (mn as u64) } else { 0u64 };
            let bin: u64 = (raw | emb) | 1u64;
            let mag: u64 = (((bin + 2u64) as u64) << (shift as u64)) >> 1u64;
            let exp: u8 = (64 - vstd::std_specs::bits::u64_leading_zeros(bin)) as u8;
            let raw_exp: u8 = if raw == 0 {
                0u8
            } else {
                (64 - vstd::std_specs::bits::u64_leading_zeros(raw)) as u8
            };
            bin <= 0x1_ffff_ffffu64
                && ((bin + 2u64) as nat) * pow2(shift as nat) <= u64::MAX
                && mag > 0
                && exp <= mn + 1
                && ht_numeric_center(
                    raw as nat, (raw & 1u64) != 0, raw_exp, mn, embedded_val, (shift + 1) as u16,
                ) == Ok::<(nat, bool, u8), crate::DecodeError>((mag as nat, (raw & 1u64) != 0, exp))
        }),
{
    lemma2_to64();
    lemma2_to64_rest();
    lemma_pow2_strictly_increases(64, 384);
    vstd::bits::lemma_u64_pow2_no_overflow(mn as nat);
    vstd::bits::lemma_u64_shl_is_mul(1u64, mn as u64);
    vstd::bits::lemma_u64_pow2_no_overflow(shift as nat);
    vstd::bits::lemma_u64_shl_is_mul(1u64, shift as u64);

    let mnu = mn as u64;
    let shu = shift as u64;
    let emb: u64 = if embedded_val { 1u64 << mnu } else { 0u64 };
    let bin_emb: u64 = raw | emb;
    let bin: u64 = bin_emb | 1u64;

    assert(
        bin_emb == add(raw, emb)
            && bin == if (bin_emb & 1u64) == 0u64 { add(bin_emb, 1u64) } else { bin_emb }
            && bin <= 0x1_ffff_ffffu64
            && bin >= 1u64
            && (bin_emb % 2u64 == 0u64) == ((bin_emb & 1u64) == 0u64)
    ) by (bit_vector)
        requires
            mnu <= 32u64,
            raw < (1u64 << mnu),
            emb == if embedded_val { 1u64 << mnu } else { 0u64 },
            bin_emb == (raw | emb),
            bin == (bin_emb | 1u64);

    let centered = (bin + 2u64) as u64;
    assert(centered <= 0x2_0000_0001u64);
    if shift < 30 {
        lemma_pow2_strictly_increases(shift as nat, 30);
    }
    assert(pow2(shift as nat) <= pow2(30));
    assert((centered as nat) * pow2(shift as nat) <= u64::MAX) by (nonlinear_arith)
        requires centered <= 0x2_0000_0001u64, pow2(shift as nat) <= 1073741824nat;
    vstd::bits::lemma_u64_shl_is_mul(centered, shu);
    let scaled = centered << shu;
    let mag = scaled >> 1u64;
    assert(mag == scaled / 2u64 && mag > 0u64) by (bit_vector)
        requires
            shu <= 30u64,
            3u64 <= centered <= 0x2_0000_0001u64,
            scaled == (centered << shu),
            mag == (scaled >> 1u64);

    // Exponent equivalence: 64 - bin.leading_zeros() == spec exp
    vstd::std_specs::bits::axiom_u64_leading_zeros(bin);
    vstd::std_specs::bits::axiom_u64_leading_zeros(raw);
    let lz_bin = vstd::std_specs::bits::u64_leading_zeros(bin) as u32;
    let lz_raw = vstd::std_specs::bits::u64_leading_zeros(raw) as u32;
    if embedded_val {
        assert(64u32 - lz_bin == (mn as u32) + 1u32) by (bit_vector)
            requires
                mnu <= 32u64,
                mnu == mn as u64,
                raw < (1u64 << mnu),
                bin == ((raw | (1u64 << mnu)) | 1u64),
                lz_bin < 64u32,
                (bin >> sub(64u32, lz_bin)) == 0u64,
                ((bin >> sub(63u32, lz_bin)) & 1u64) != 0u64;
    } else if raw == 0 {
        assert(bin == 1u64);
        assert(lz_bin == 63u32) by (bit_vector)
            requires
                lz_bin < 64u32,
                (1u64 >> sub(64u32, lz_bin)) == 0u64,
                ((1u64 >> sub(63u32, lz_bin)) & 1u64) != 0u64;
    } else {
        assert(lz_bin == lz_raw && 64u32 - lz_raw >= 1u32 && 64u32 - lz_raw <= (mn as u32)) by (bit_vector)
            requires
                mnu <= 32u64,
                mnu == mn as u64,
                raw != 0u64,
                raw < (1u64 << mnu),
                bin == (raw | 1u64),
                lz_bin < 64u32,
                lz_raw < 64u32,
                (bin >> sub(64u32, lz_bin)) == 0u64,
                ((bin >> sub(63u32, lz_bin)) & 1u64) != 0u64,
                (raw >> sub(64u32, lz_raw)) == 0u64,
                ((raw >> sub(63u32, lz_raw)) & 1u64) != 0u64;
    }
}

// ============================================================================
// 5. Claim-free (raw) metadata model & Master Monotonicity Theorem
// ============================================================================

pub open spec fn claims_bounded(
    s: HtCleanupReaderState,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
) -> bool {
    (match (s.mel_last_byte, m_bound) {
        (None, _) => true,
        (Some(m), Some(mf)) => m <= mf,
        (Some(_), None) => false,
    }) && (match (s.vlc_last_byte, v_bound) {
        (None, _) => true,
        (Some(v), Some(vf)) => v >= vf,
        (Some(_), None) => false,
    })
}

pub open spec fn bounds_valid(
    vlc_input: Seq<u8>,
    terminal: u16,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
) -> bool {
    vlc_input.len() >= 2
        && terminal == (vlc_input.len() - 2) as u16
        && match (m_bound, v_bound) {
            (Some(mf), Some(vf)) => mf < vlc_input.len()
                && ht_cleanup_byte_claims_valid(mf as nat, vf as nat, terminal as nat, vlc_input[mf as int]),
            (Some(mf), None) => mf <= terminal,
            (None, Some(vf)) => vf <= terminal,
            (None, None) => true,
        }
}

#[verifier::spinoff_prover]
pub proof fn claims_bounded_implies_can_claim_mel(
    s: HtCleanupReaderState,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
    byte: u16,
)
    requires
        raw_readers_wf(s),
        claims_bounded(s, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
        match m_bound {
            Some(mf) => byte <= mf,
            None => false,
        },
    ensures
        ht_cleanup_reader_can_claim(s, true, byte),
{
    let mf = m_bound.get_Some_0();
    match s.vlc_last_byte {
        None => {},
        Some(v) => {
            let vf = v_bound.get_Some_0();
            assert(v >= vf);
            assert(v <= s.terminal_byte);
            assert(byte <= mf);
            if byte < v {
                assert(ht_cleanup_byte_claims_valid(byte as nat, v as nat, s.terminal_byte as nat, s.vlc.input[byte as int]));
            } else {
                assert(byte == mf && v == vf && mf == vf);
                assert(ht_cleanup_byte_claims_valid(byte as nat, v as nat, s.terminal_byte as nat, s.vlc.input[byte as int]));
            }
        },
    }
}

#[verifier::spinoff_prover]
pub proof fn claims_bounded_implies_can_claim_vlc(
    s: HtCleanupReaderState,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
    byte: u16,
)
    requires
        raw_readers_wf(s),
        claims_bounded(s, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
        byte <= s.terminal_byte,
        match v_bound {
            Some(vf) => byte >= vf,
            None => false,
        },
    ensures
        ht_cleanup_reader_can_claim(s, false, byte),
{
    let vf = v_bound.get_Some_0();
    match s.mel_last_byte {
        None => {},
        Some(m) => {
            let mf = m_bound.get_Some_0();
            assert(m <= mf);
            assert(m <= s.terminal_byte);
            assert(byte >= vf);
            if m < byte {
                assert(ht_cleanup_byte_claims_valid(m as nat, byte as nat, s.terminal_byte as nat, s.vlc.input[byte as int]));
            } else {
                assert(m == mf && byte == vf && mf == vf);
                assert(ht_cleanup_byte_claims_valid(m as nat, byte as nat, s.terminal_byte as nat, s.vlc.input[byte as int]));
            }
        },
    }
}

pub open spec fn raw_reader_read_mel(state: HtCleanupReaderState)
    -> (Result<bool, crate::DecodeError>, HtCleanupReaderState)
{
    let loaded = if ht_mel_position(state.mel).is_none() {
        ht_mel_load(state.mel)
    } else {
        (Ok(()), state.mel)
    };
    let ready = HtCleanupReaderState { mel: loaded.1, ..state };
    match loaded.0 {
        Err(error) => (Err(error), ready),
        Ok(()) => match ht_mel_position(ready.mel) {
            None => (Err(ht_reader_error(crate::MalformedKind::InvalidCodeBlock)), ready),
            Some(position) => {
                let read = ht_mel_read(ready.mel);
                let consumed = HtCleanupReaderState { mel: read.1, ..ready };
                match read.0 {
                    Err(error) => (Err(error), consumed),
                    Ok(bit) => {
                        let claimed = HtCleanupReaderState { mel_last_byte: Some(position.0), ..consumed };
                        let charged = ht_cleanup_reader_tick(claimed);
                        match charged.0 {
                            Err(error) => (Err(error), charged.1),
                            Ok(()) => (Ok(bit), charged.1),
                        }
                    },
                }
            },
        },
    }
}

pub open spec fn raw_reader_read_vlc(state: HtCleanupReaderState)
    -> (Result<bool, crate::DecodeError>, HtCleanupReaderState)
{
    match ht_reverse_vlc_position(state.vlc) {
        None => (Err(ht_reader_error(crate::MalformedKind::InvalidCodeBlock)), state),
        Some(position) => {
            let read = ht_reverse_vlc_read(state.vlc);
            let consumed = HtCleanupReaderState { vlc: read.1, ..state };
            match read.0 {
                Err(error) => (Err(error), consumed),
                Ok(bit) => {
                    let claimed = HtCleanupReaderState { vlc_last_byte: Some(position.0), ..consumed };
                    let charged = ht_cleanup_reader_tick(claimed);
                    match charged.0 {
                        Err(error) => (Err(error), charged.1),
                        Ok(()) => (Ok(bit), charged.1),
                    }
                },
            }
        },
    }
}

pub open spec fn raw_peek_run(copy: HtReverseVlcState, remaining: nat, index: nat, value: u16) -> u16
    decreases remaining,
{
    if remaining == 0 {
        value
    } else {
        match ht_reverse_vlc_position(copy) {
            None => value,
            Some(_) => {
                let read = ht_reverse_vlc_read(copy);
                match read.0 {
                    Err(_) => value,
                    Ok(bit) => if bit && index >= 16 {
                        value
                    } else {
                        raw_peek_run(
                            read.1, (remaining - 1) as nat, index + 1,
                            if bit { value | (1u16 << (index as u8)) } else { value },
                        )
                    },
                }
            },
        }
    }
}

pub open spec fn raw_advance_vlc(state: HtCleanupReaderState, count: nat)
    -> (Result<(), crate::DecodeError>, HtCleanupReaderState)
    decreases count,
{
    if count == 0 {
        (Ok(()), state)
    } else {
        let read = raw_reader_read_vlc(state);
        match read.0 {
            Err(error) => (Err(error), read.1),
            Ok(_) => raw_advance_vlc(read.1, (count - 1) as nat),
        }
    }
}

pub open spec fn raw_mel_suffix(state: HtCleanupReaderState, remaining: nat, suffix: u8)
    -> (Result<u8, crate::DecodeError>, HtCleanupReaderState)
    decreases remaining,
{
    if remaining == 0 {
        (Ok(suffix), state)
    } else {
        let shifted = suffix << 1u8;
        let read = raw_reader_read_mel(state);
        match read.0 {
            Err(error) => (Err(error), read.1),
            Ok(bit) => raw_mel_suffix(
                read.1, (remaining - 1) as nat,
                if bit { shifted | 1u8 } else { shifted },
            ),
        }
    }
}

pub open spec fn raw_mel_event(state: HtCleanupReaderState)
    -> (Result<bool, crate::DecodeError>, HtCleanupReaderState)
{
    if state.mel_zero_events > 0 || state.mel_terminating_one {
        ht_cleanup_mel_emit(state)
    } else if state.mel_state > 12 {
        (Err(ht_reader_error(crate::MalformedKind::InvalidCodeBlock)), state)
    } else {
        let read = raw_reader_read_mel(state);
        match read.0 {
            Err(error) => (Err(error), read.1),
            Ok(true) => ht_cleanup_mel_emit(HtCleanupReaderState {
                mel_zero_events: 1u8 << ht_mel_exponent(state.mel_state as nat) as u8,
                mel_state: ht_mel_next_state(state.mel_state as nat, true) as u8,
                ..read.1
            }),
            Ok(false) => {
                let suf = raw_mel_suffix(read.1, ht_mel_exponent(state.mel_state as nat), 0);
                ht_cleanup_mel_complete_suffix(suf)
            },
        }
    }
}

pub open spec fn raw_quad_word(state: HtCleanupReaderState, table: Seq<u16>, context: u8)
    -> (Result<u16, crate::DecodeError>, HtCleanupReaderState)
{
    if context > 7 {
        (Err(ht_reader_error(crate::MalformedKind::InvalidCodeBlock)), state)
    } else {
        let index = context as nat * 128 + (raw_peek_run(state.vlc, 7, 0, 0) & 0x7fu16) as nat;
        if index >= table.len() {
            (Err(ht_reader_error(crate::MalformedKind::InvalidCodeBlock)), state)
        } else {
            let event = if context == 0 { raw_mel_event(state) } else { (Ok(true), state) };
            match event.0 {
                Err(error) => (Err(error), event.1),
                Ok(keep) => {
                    let word = if keep { table[index as int] } else { 0u16 };
                    let length = (word & 7u16) as u8;
                    if !ht_vlc_word_valid(word as nat, length as nat) {
                        (Err(ht_reader_error(crate::MalformedKind::InvalidCodeBlock)), event.1)
                    } else {
                        let advanced = raw_advance_vlc(event.1, length as nat);
                        match advanced.0 {
                            Err(error) => (Err(error), advanced.1),
                            Ok(()) => {
                                let charged = ht_cleanup_reader_tick(advanced.1);
                                match charged.0 {
                                    Err(error) => (Err(error), charged.1),
                                    Ok(()) => (Ok(word), charged.1),
                                }
                            },
                        }
                    }
                },
            }
        }
    }
}

pub open spec fn raw_uvlc_prefix(state: HtCleanupReaderState)
    -> (Result<(u8, u8, u8), crate::DecodeError>, HtCleanupReaderState)
{
    let first = raw_reader_read_vlc(state);
    match first.0 {
        Err(error) => (Err(error), first.1),
        Ok(true) => (Ok((1, 0, 1)), first.1),
        Ok(false) => {
            let second = raw_reader_read_vlc(first.1);
            match second.0 {
                Err(error) => (Err(error), second.1),
                Ok(true) => (Ok((2, 0, 2)), second.1),
                Ok(false) => {
                    let third = raw_reader_read_vlc(second.1);
                    match third.0 {
                        Err(error) => (Err(error), third.1),
                        Ok(true) => (Ok((3, 1, 3)), third.1),
                        Ok(false) => (Ok((5, 5, 3)), third.1),
                    }
                },
            }
        },
    }
}

pub open spec fn raw_uvlc_suffix_run(
    state: HtCleanupReaderState,
    remaining: nat,
    index: nat,
    value: u8,
) -> (Result<u8, crate::DecodeError>, HtCleanupReaderState)
    decreases remaining,
{
    if remaining == 0 {
        (Ok(value), state)
    } else {
        let read = raw_reader_read_vlc(state);
        match read.0 {
            Err(error) => (Err(error), read.1),
            Ok(bit) => if bit && index >= 8 {
                (Err(ht_reader_error(crate::MalformedKind::InvalidCodeBlock)), read.1)
            } else {
                raw_uvlc_suffix_run(
                    read.1, (remaining - 1) as nat, index + 1,
                    if bit { value | (1u8 << (index as u8)) } else { value },
                )
            },
        }
    }
}

pub open spec fn raw_uvlc_pair_after_first(
    state: HtCleanupReaderState,
    first: (u8, u8, u8),
    bias: u8,
) -> HtUvlcPairResult {
    let second = raw_uvlc_prefix(state);
    match second.0 {
        Err(error) => (Err(error), second.1),
        Ok(second_prefix) => {
            let first_suffix = raw_uvlc_suffix_run(second.1, first.1 as nat, 0, 0);
            match first_suffix.0 {
                Err(error) => (Err(error), first_suffix.1),
                Ok(value) => {
                    let first_value = first.0 + value + bias;
                    if first_value > u8::MAX {
                        (Err(ht_reader_error(crate::MalformedKind::ArithmeticOverflow)), first_suffix.1)
                    } else {
                        let second_suffix = raw_uvlc_suffix_run(first_suffix.1, second_prefix.1 as nat, 0, 0);
                        match second_suffix.0 {
                            Err(error) => (Err(error), second_suffix.1),
                            Ok(value2) => {
                                let second_value = second_prefix.0 + value2 + bias;
                                if second_value > u8::MAX {
                                    (Err(ht_reader_error(crate::MalformedKind::ArithmeticOverflow)), second_suffix.1)
                                } else {
                                    (Ok([first_value as u8, second_value as u8]), second_suffix.1)
                                }
                            },
                        }
                    }
                },
            }
        },
    }
}

pub open spec fn raw_uvlc_single(state: HtCleanupReaderState, first: bool) -> HtUvlcPairResult {
    let prefix = raw_uvlc_prefix(state);
    match prefix.0 {
        Err(error) => (Err(error), prefix.1),
        Ok((base, slen, _)) => {
            let suffix = raw_uvlc_suffix_run(prefix.1, slen as nat, 0, 0);
            match suffix.0 {
                Err(error) => (Err(error), suffix.1),
                Ok(sval) => if base + sval > u8::MAX {
                    (Err(ht_reader_error(crate::MalformedKind::ArithmeticOverflow)), suffix.1)
                } else {
                    let v = (base + sval) as u8;
                    if v == u8::MAX {
                        (Err(ht_reader_error(crate::MalformedKind::ArithmeticOverflow)), suffix.1)
                    } else {
                        (Ok(if first { [(v + 1) as u8, 1u8] } else { [1u8, (v + 1) as u8] }), suffix.1)
                    }
                },
            }
        },
    }
}

pub open spec fn raw_uvlc_initial(state: HtCleanupReaderState, mode: u8) -> HtUvlcPairResult {
    if mode == 0 {
        (Ok([1u8, 1u8]), state)
    } else if mode == 1 || mode == 2 {
        raw_uvlc_single(state, mode == 1)
    } else if mode == 3 || mode == 4 {
        let prefix = raw_uvlc_prefix(state);
        match prefix.0 {
            Err(error) => (Err(error), prefix.1),
            Ok(first) => if mode == 4 || first.2 <= 2 {
                raw_uvlc_pair_after_first(prefix.1, first, if mode == 4 { 3 } else { 1 })
            } else {
                let bit = raw_reader_read_vlc(prefix.1);
                match bit.0 {
                    Err(error) => (Err(error), bit.1),
                    Ok(bit_value) => {
                        let suffix = raw_uvlc_suffix_run(bit.1, first.1 as nat, 0, 0);
                        match suffix.0 {
                            Err(error) => (Err(error), suffix.1),
                            Ok(value) => if first.0 + value + 1 > u8::MAX {
                                (Err(ht_reader_error(crate::MalformedKind::ArithmeticOverflow)), suffix.1)
                            } else {
                                (Ok([(first.0 + value + 1) as u8, if bit_value { 3u8 } else { 2u8 }]), suffix.1)
                            },
                        }
                    },
                }
            },
        }
    } else {
        (Err(ht_reader_error(crate::MalformedKind::InvalidCodeBlock)), state)
    }
}

pub open spec fn raw_uvlc_non_initial(state: HtCleanupReaderState, mode: u8) -> HtUvlcPairResult {
    if mode == 0 {
        (Ok([1u8, 1u8]), state)
    } else if mode == 1 || mode == 2 {
        raw_uvlc_single(state, mode == 1)
    } else if mode == 3 {
        let prefix = raw_uvlc_prefix(state);
        match prefix.0 {
            Err(error) => (Err(error), prefix.1),
            Ok(first) => raw_uvlc_pair_after_first(prefix.1, first, 1),
        }
    } else {
        (Err(ht_reader_error(crate::MalformedKind::InvalidCodeBlock)), state)
    }
}

pub open spec fn raw_metadata_words_run(
    state: HtMetadataWordsState,
    previous: Seq<u8>,
    pair: nat,
    initial: bool,
    member: nat,
) -> (Result<(), crate::DecodeError>, HtMetadataWordsState)
    decreases 2nat - member,
{
    if member >= 2 || pair + member >= previous.len() {
        (Ok(()), state)
    } else {
        let index = pair + member;
        let context = ht_metadata_context(previous, state.left, index, initial);
        let read = raw_quad_word(state.readers, crate::tier1::ht_vlc_table_view(initial), context);
        let consumed = HtMetadataWordsState { readers: read.1, ..state };
        match read.0 {
            Err(error) => (Err(error), consumed),
            Ok(word) => {
                let significance = ((word >> 4u16) & 0x0fu16) as u8;
                raw_metadata_words_run(
                    HtMetadataWordsState {
                        current: state.current.update(index as int, significance),
                        left: ht_metadata_left(significance, initial),
                        words: state.words.update(member as int, word),
                        contexts: state.contexts.update(member as int, context),
                        ..consumed
                    },
                    previous, pair, initial, member + 1,
                )
            },
        }
    }
}

pub open spec fn raw_metadata_words(
    readers: HtCleanupReaderState,
    current: Seq<u8>,
    left: u8,
    previous: Seq<u8>,
    pair: nat,
    initial: bool,
) -> HtMetadataWordsResult {
    ht_metadata_words_finish(raw_metadata_words_run(
        HtMetadataWordsState {
            readers,
            current,
            left,
            words: Seq::new(2, |i: int| 0u16),
            contexts: Seq::new(2, |i: int| 0u8),
        },
        previous, pair, initial, 0,
    ))
}

pub open spec fn raw_metadata_u_values(
    readers: HtCleanupReaderState,
    words: Seq<u16>,
    initial: bool,
) -> HtUvlcPairResult {
    let mode = (if words[0] & 8u16 != 0 { 1u8 } else { 0u8 })
        | (if words[1] & 8u16 != 0 { 2u8 } else { 0u8 });
    let event = if initial && mode == 3 { raw_mel_event(readers) } else { (Ok(false), readers) };
    match event.0 {
        Err(error) => (Err(error), event.1),
        Ok(four) => {
            let selected = if four { 4u8 } else { mode };
            if initial {
                raw_uvlc_initial(event.1, selected)
            } else {
                raw_uvlc_non_initial(event.1, selected)
            }
        },
    }
}

pub open spec fn raw_metadata_pair(
    state: HtMetadataPairState,
    previous: Seq<u8>,
    pair: nat,
    row: nat,
    width: u16,
    height: u16,
    maximum_u: u8,
    initial: bool,
) -> (Result<(), crate::DecodeError>, HtMetadataPairState) {
    let words = raw_metadata_words(state.readers, state.current, state.left, previous, pair, initial);
    let changed = HtMetadataPairState {
        readers: words.1,
        quads: state.quads,
        significant: state.significant,
        current: words.2,
        left: words.3,
    };
    match words.0 {
        Err(error) => (Err(error), changed),
        Ok((cache, contexts)) => {
            let values = raw_metadata_u_values(changed.readers, cache, initial);
            let consumed = HtMetadataPairState { readers: values.1, ..changed };
            match values.0 {
                Err(error) => (Err(error), consumed),
                Ok(values) => ht_metadata_emits_run(
                    consumed, cache, contexts, values, pair, row, width, height, maximum_u, initial, 0,
                ),
            }
        },
    }
}

pub open spec fn raw_metadata_pairs(
    state: HtMetadataPairState,
    previous: Seq<u8>,
    row: nat,
    width: u16,
    height: u16,
    maximum_u: u8,
    count: nat,
) -> (Result<(), crate::DecodeError>, HtMetadataPairState)
    decreases count,
{
    if count == 0 {
        (Ok(()), state)
    } else {
        let prefix = raw_metadata_pairs(state, previous, row, width, height, maximum_u, (count - 1) as nat);
        match prefix.0 {
            Err(error) => (Err(error), prefix.1),
            Ok(()) => raw_metadata_pair(
                prefix.1, previous, 2 * ((count - 1) as nat), row, width, height, maximum_u, row == 0,
            ),
        }
    }
}

pub open spec fn raw_metadata_row(
    state: HtMetadataRowState,
    row: nat,
    width: u16,
    height: u16,
    maximum_u: u8,
) -> (Result<(), crate::DecodeError>, HtMetadataRowState) {
    ht_metadata_row_finish(
        raw_metadata_pairs(
            ht_metadata_row_initial(state),
            state.previous,
            row,
            width,
            height,
            maximum_u,
            (state.previous.len() + 1) / 2,
        ),
        state.previous,
    )
}

pub open spec fn raw_metadata_rows(
    state: HtMetadataRowState,
    width: u16,
    height: u16,
    maximum_u: u8,
    count: nat,
) -> (Result<(), crate::DecodeError>, HtMetadataRowState)
    decreases count,
{
    if count == 0 {
        (Ok(()), state)
    } else {
        let prefix = raw_metadata_rows(state, width, height, maximum_u, (count - 1) as nat);
        match prefix.0 {
            Err(error) => (Err(error), prefix.1),
            Ok(()) => raw_metadata_row(prefix.1, (count - 1) as nat, width, height, maximum_u),
        }
    }
}

// Well-formedness of HtCleanupReaderState (preserved across all raw steps)
pub open spec fn raw_readers_wf(s: HtCleanupReaderState) -> bool {
    2 <= s.vlc.input.len() <= 4079
        && s.terminal_byte == (s.vlc.input.len() - 2) as u16
        && s.mel.input.len() == s.vlc.input.len() - 1
        && s.mel.next_byte <= s.mel.input.len()
        && (s.mel.next_bit >= 0 ==> s.mel.current_byte < s.mel.input.len()
            && s.mel.next_byte == s.mel.current_byte + 1)
        && (s.vlc.has_byte ==> s.vlc.current_byte <= s.terminal_byte)
        && match s.mel_last_byte {
            None => true,
            Some(m) => m <= s.terminal_byte && (s.mel.next_bit >= 0 ==> m <= s.mel.current_byte)
                && (s.mel.next_bit < 0 ==> m < s.mel.next_byte),
        }
        && match s.vlc_last_byte {
            None => true,
            Some(v) => v <= s.terminal_byte && (s.vlc.has_byte ==> s.vlc.current_byte <= v),
        }
}

pub open spec fn readers_mono(before: HtCleanupReaderState, after: HtCleanupReaderState) -> bool {
    after.vlc.input == before.vlc.input
        && after.mel.input == before.mel.input
        && after.terminal_byte == before.terminal_byte
        && after.maximum_work_units == before.maximum_work_units
        && after.vlc.maximum_work_units == before.vlc.maximum_work_units
        && after.vlc.bits_read >= before.vlc.bits_read
        && after.work_units >= before.work_units
        && match (before.mel_last_byte, after.mel_last_byte) {
            (None, _) => true,
            (Some(m1), Some(m2)) => m1 <= m2,
            (Some(_), None) => false,
        }
        && match (before.vlc_last_byte, after.vlc_last_byte) {
            (None, _) => true,
            (Some(v1), Some(v2)) => v2 <= v1,
            (Some(_), None) => false,
        }
}

pub proof fn readers_mono_trans(
    a: HtCleanupReaderState,
    b: HtCleanupReaderState,
    c: HtCleanupReaderState,
)
    requires
        readers_mono(a, b),
        readers_mono(b, c),
    ensures
        readers_mono(a, c),
{
}

pub proof fn claims_bounded_backward(
    before: HtCleanupReaderState,
    after: HtCleanupReaderState,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        readers_mono(before, after),
        claims_bounded(after, m_bound, v_bound),
    ensures
        claims_bounded(before, m_bound, v_bound),
{
}

#[verifier::spinoff_prover]
pub proof fn raw_read_mel_mono_and_matches(
    s: HtCleanupReaderState,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_reader_read_mel(s).0.is_ok(),
        claims_bounded(raw_reader_read_mel(s).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_reader_read_mel(s).1),
        readers_mono(s, raw_reader_read_mel(s).1),
        ht_cleanup_reader_read_mel(s) == raw_reader_read_mel(s),
{
    let loaded = if ht_mel_position(s.mel).is_none() { ht_mel_load(s.mel) } else { (Ok(()), s.mel) };
    let ready = HtCleanupReaderState { mel: loaded.1, ..s };
    let pos = ht_mel_position(ready.mel).get_Some_0();
    let end = raw_reader_read_mel(s).1;
    assert(end.mel_last_byte == Some(pos.0));
    assert(readers_mono(s, end));
    assert(raw_readers_wf(end));
    claims_bounded_backward(s, end, m_bound, v_bound);
    assert(claims_bounded(ready, m_bound, v_bound));
    claims_bounded_implies_can_claim_mel(ready, m_bound, v_bound, pos.0);
}

#[verifier::spinoff_prover]
pub proof fn raw_read_vlc_mono_and_matches(
    s: HtCleanupReaderState,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_reader_read_vlc(s).0.is_ok(),
        claims_bounded(raw_reader_read_vlc(s).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_reader_read_vlc(s).1),
        readers_mono(s, raw_reader_read_vlc(s).1),
        ht_cleanup_reader_read_vlc(s) == raw_reader_read_vlc(s),
{
    let pos = ht_reverse_vlc_position(s.vlc).get_Some_0();
    let end = raw_reader_read_vlc(s).1;
    assert(end.vlc_last_byte == Some(pos.0));
    assert(readers_mono(s, end));
    assert(raw_readers_wf(end));
    claims_bounded_backward(s, end, m_bound, v_bound);
    claims_bounded_implies_can_claim_vlc(s, m_bound, v_bound, pos.0);
}

#[verifier::spinoff_prover]
pub proof fn raw_advance_vlc_mono_and_matches(
    s: HtCleanupReaderState,
    count: nat,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_advance_vlc(s, count).0.is_ok(),
        claims_bounded(raw_advance_vlc(s, count).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_advance_vlc(s, count).1),
        readers_mono(s, raw_advance_vlc(s, count).1),
        ht_cleanup_advance_vlc(s, count) == raw_advance_vlc(s, count),
    decreases count,
{
    reveal_with_fuel(ht_cleanup_advance_vlc, 1);
    if count > 0 {
        let step = raw_reader_read_vlc(s);
        let end = raw_advance_vlc(step.1, (count - 1) as nat).1;
        // First get wf + mono of step.1
        let pos = ht_reverse_vlc_position(s.vlc).get_Some_0();
        assert(raw_readers_wf(step.1));
        assert(readers_mono(s, step.1));
        raw_advance_vlc_mono_and_matches(step.1, (count - 1) as nat, m_bound, v_bound);
        claims_bounded_backward(step.1, end, m_bound, v_bound);
        raw_read_vlc_mono_and_matches(s, m_bound, v_bound);
        readers_mono_trans(s, step.1, end);
    }
}

#[verifier::spinoff_prover]
pub proof fn raw_peek_agrees_on_advance_prefix(
    owner: HtCleanupReaderState,
    copy: HtReverseVlcState,
    remaining: nat,
    index: nat,
    v_raw: u16,
    v_real: u16,
    len: nat,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(owner),
        claims_bounded(owner, m_bound, v_bound),
        bounds_valid(owner.vlc.input, owner.terminal_byte, m_bound, v_bound),
        copy.input == owner.vlc.input,
        copy.maximum_work_units == owner.vlc.maximum_work_units,
        copy.has_byte ==> copy.current_byte <= owner.terminal_byte,
        copy.has_byte && owner.vlc_last_byte.is_some() ==> copy.current_byte <= owner.vlc_last_byte.get_Some_0(),
        len <= remaining,
        index + remaining <= 7,
        ({
            let m = if index == 0 { 0u16 } else { (0x7fu16 >> ((7 - index) as u8)) };
            (v_raw & m) == (v_real & m)
                && (v_raw >> (index as u8)) == 0u16
                && (v_real >> (index as u8)) == 0u16
        }),
        raw_advance_vlc(HtCleanupReaderState { vlc: copy, ..owner }, len).0.is_ok(),
        claims_bounded(raw_advance_vlc(HtCleanupReaderState { vlc: copy, ..owner }, len).1, m_bound, v_bound),
    ensures
        ({
            let a = raw_peek_run(copy, remaining, index, v_raw);
            let b = ht_cleanup_peek_run(owner, copy, remaining, index, v_real);
            let k = (index + len) as u8;
            let mask = if k == 0 { 0u16 } else { 0x7fu16 >> (7u8 - k) };
            a < 128 && b < 128 && (a & mask) == (b & mask)
        }),
    decreases remaining,
{
    reveal_with_fuel(ht_cleanup_peek_run, 1);
    if remaining == 0 {
        let idxu = index as u8;
        assert(v_raw < 128u16 && v_real < 128u16) by (bit_vector)
            requires idxu <= 7u8, (v_raw >> idxu) == 0u16, (v_real >> idxu) == 0u16;
        return;
    }
    if len == 0 {
        raw_peek_run_preserves_low(copy, remaining, index, v_raw);
        ht_cleanup_peek_run_preserves_low(owner, copy, remaining, index, v_real);
        return;
    }
    let s0 = HtCleanupReaderState { vlc: copy, ..owner };
    assert(raw_readers_wf(s0));
    let step = raw_reader_read_vlc(s0);
    let pos = ht_reverse_vlc_position(copy).get_Some_0();
    let adv_end = raw_advance_vlc(s0, len).1;
    assert(raw_readers_wf(step.1));
    assert(readers_mono(s0, step.1));
    raw_advance_vlc_mono_and_matches(step.1, (len - 1) as nat, m_bound, v_bound);
    claims_bounded_backward(step.1, adv_end, m_bound, v_bound);
    claims_bounded_implies_can_claim_vlc(owner, m_bound, v_bound, pos.0);
    let read = ht_reverse_vlc_read(copy);
    let bit = read.0.get_Ok_0();
    let next_raw = if bit { v_raw | (1u16 << (index as u8)) } else { v_raw };
    let next_real = if bit { v_real | (1u16 << (index as u8)) } else { v_real };
    let idxu = index as u8;
    let idx1u = (index + 1) as u8;
    let m0 = if index == 0 { 0u16 } else { 0x7fu16 >> (7u8 - idxu) };
    let m1 = 0x7fu16 >> (7u8 - idx1u);
    assert(
        (next_raw & m1) == (next_real & m1)
            && (next_raw >> idx1u) == 0u16
            && (next_real >> idx1u) == 0u16
    ) by (bit_vector)
        requires
            idxu < 7u8,
            idx1u == add(idxu, 1u8),
            m0 == if idxu == 0u8 { 0u16 } else { 0x7fu16 >> sub(7u8, idxu) },
            m1 == 0x7fu16 >> sub(7u8, idx1u),
            (v_raw & m0) == (v_real & m0),
            (v_raw >> idxu) == 0u16,
            (v_real >> idxu) == 0u16,
            next_raw == if bit { v_raw | (1u16 << idxu) } else { v_raw },
            next_real == if bit { v_real | (1u16 << idxu) } else { v_real };

    let next_s = HtCleanupReaderState { vlc: read.1, ..owner };
    assert(raw_readers_wf(next_s));
    raw_advance_vlc_same_bits_irrel_last(step.1, next_s, (len - 1) as nat, m_bound, v_bound);
    raw_peek_agrees_on_advance_prefix(
        owner, read.1, (remaining - 1) as nat, index + 1, next_raw, next_real,
        (len - 1) as nat, m_bound, v_bound,
    );
}

#[verifier::spinoff_prover]
proof fn raw_advance_vlc_same_bits_irrel_last(
    s1: HtCleanupReaderState,
    s2: HtCleanupReaderState,
    count: nat,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s1),
        raw_readers_wf(s2),
        s1.vlc == s2.vlc,
        s1.terminal_byte == s2.terminal_byte,
        s1.maximum_work_units == s2.maximum_work_units,
        s2.work_units <= s1.work_units,
        s1.mel_last_byte == s2.mel_last_byte,
        claims_bounded(s2, m_bound, v_bound),
        raw_advance_vlc(s1, count).0.is_ok(),
        claims_bounded(raw_advance_vlc(s1, count).1, m_bound, v_bound),
    ensures
        raw_advance_vlc(s2, count).0.is_ok(),
        claims_bounded(raw_advance_vlc(s2, count).1, m_bound, v_bound),
    decreases count,
{
    if count > 0 {
        let r1 = raw_reader_read_vlc(s1);
        let r2 = raw_reader_read_vlc(s2);
        assert(r1.0.is_ok() && r2.0.is_ok());
        assert(r1.1.vlc == r2.1.vlc);
        assert(r2.1.work_units <= r1.1.work_units);
        assert(r2.1.vlc_last_byte == r1.1.vlc_last_byte);
        assert(raw_readers_wf(r1.1) && raw_readers_wf(r2.1));
        raw_advance_vlc_vlc_mono(r1.1, (count - 1) as nat);
        assert(claims_bounded(r2.1, m_bound, v_bound));
        raw_advance_vlc_same_bits_irrel_last(r1.1, r2.1, (count - 1) as nat, m_bound, v_bound);
    }
}

proof fn raw_advance_vlc_vlc_mono(s: HtCleanupReaderState, count: nat)
    requires
        raw_readers_wf(s),
        raw_advance_vlc(s, count).0.is_ok(),
    ensures
        raw_readers_wf(raw_advance_vlc(s, count).1),
        readers_mono(s, raw_advance_vlc(s, count).1),
    decreases count,
{
    if count > 0 {
        let r = raw_reader_read_vlc(s);
        assert(raw_readers_wf(r.1));
        raw_advance_vlc_vlc_mono(r.1, (count - 1) as nat);
        readers_mono_trans(s, r.1, raw_advance_vlc(s, count).1);
    }
}

#[verifier::spinoff_prover]
proof fn raw_peek_run_preserves_low(
    copy: HtReverseVlcState,
    remaining: nat,
    index: nat,
    value: u16,
)
    requires
        index + remaining <= 7,
        (value >> (index as u8)) == 0u16,
    ensures
        ({
            let out = raw_peek_run(copy, remaining, index, value);
            let m = if index == 0 { 0u16 } else { 0x7fu16 >> ((7 - index) as u8) };
            out < 128 && (out & m) == (value & m)
        }),
    decreases remaining,
{
    if remaining == 0 {
        let idxu = index as u8;
        assert(value < 128u16) by (bit_vector)
            requires idxu <= 7u8, (value >> idxu) == 0u16;
    } else {
        match ht_reverse_vlc_position(copy) {
            None => {
                let idxu = index as u8;
                assert(value < 128u16) by (bit_vector)
                    requires idxu <= 7u8, (value >> idxu) == 0u16;
            },
            Some(_) => {
                let read = ht_reverse_vlc_read(copy);
                match read.0 {
                    Err(_) => {
                        let idxu = index as u8;
                        assert(value < 128u16) by (bit_vector)
                            requires idxu <= 7u8, (value >> idxu) == 0u16;
                    },
                    Ok(bit) => {
                        let next_v = if bit { value | (1u16 << (index as u8)) } else { value };
                        let idxu = index as u8;
                        let idx1u = (index + 1) as u8;
                        assert((next_v >> idx1u) == 0u16) by (bit_vector)
                            requires
                                idxu < 7u8, idx1u == add(idxu, 1u8),
                                (value >> idxu) == 0u16,
                                next_v == if bit { value | (1u16 << idxu) } else { value };
                        raw_peek_run_preserves_low(read.1, (remaining - 1) as nat, index + 1, next_v);
                        let out = raw_peek_run(read.1, (remaining - 1) as nat, index + 1, next_v);
                        let m0 = if index == 0 { 0u16 } else { 0x7fu16 >> (7u8 - idxu) };
                        let m1 = 0x7fu16 >> (7u8 - idx1u);
                        assert((out & m0) == (value & m0)) by (bit_vector)
                            requires
                                idxu < 7u8, idx1u == add(idxu, 1u8),
                                m0 == if idxu == 0u8 { 0u16 } else { 0x7fu16 >> sub(7u8, idxu) },
                                m1 == 0x7fu16 >> sub(7u8, idx1u),
                                (out & m1) == (next_v & m1),
                                next_v == if bit { value | (1u16 << idxu) } else { value };
                    },
                }
            },
        }
    }
}

#[verifier::spinoff_prover]
proof fn ht_cleanup_peek_run_preserves_low(
    owner: HtCleanupReaderState,
    copy: HtReverseVlcState,
    remaining: nat,
    index: nat,
    value: u16,
)
    requires
        index + remaining <= 7,
        (value >> (index as u8)) == 0u16,
    ensures
        ({
            let out = ht_cleanup_peek_run(owner, copy, remaining, index, value);
            let m = if index == 0 { 0u16 } else { 0x7fu16 >> ((7 - index) as u8) };
            out < 128 && (out & m) == (value & m)
        }),
    decreases remaining,
{
    reveal_with_fuel(ht_cleanup_peek_run, 1);
    if remaining == 0 {
        let idxu = index as u8;
        assert(value < 128u16) by (bit_vector)
            requires idxu <= 7u8, (value >> idxu) == 0u16;
    } else {
        let avail = match ht_reverse_vlc_position(copy) {
            None => false,
            Some(pos) => ht_cleanup_reader_can_claim(owner, false, pos.0),
        };
        if !avail {
            let idxu = index as u8;
            assert(value < 128u16) by (bit_vector)
                requires idxu <= 7u8, (value >> idxu) == 0u16;
        } else {
            let read = ht_reverse_vlc_read(copy);
            match read.0 {
                Err(_) => {
                    let idxu = index as u8;
                    assert(value < 128u16) by (bit_vector)
                        requires idxu <= 7u8, (value >> idxu) == 0u16;
                },
                Ok(bit) => {
                    let next_v = if bit { value | (1u16 << (index as u8)) } else { value };
                    let idxu = index as u8;
                    let idx1u = (index + 1) as u8;
                    assert((next_v >> idx1u) == 0u16) by (bit_vector)
                        requires
                            idxu < 7u8, idx1u == add(idxu, 1u8),
                            (value >> idxu) == 0u16,
                            next_v == if bit { value | (1u16 << idxu) } else { value };
                    ht_cleanup_peek_run_preserves_low(owner, read.1, (remaining - 1) as nat, index + 1, next_v);
                    let out = ht_cleanup_peek_run(owner, read.1, (remaining - 1) as nat, index + 1, next_v);
                    let m0 = if index == 0 { 0u16 } else { 0x7fu16 >> (7u8 - idxu) };
                    let m1 = 0x7fu16 >> (7u8 - idx1u);
                    assert((out & m0) == (value & m0)) by (bit_vector)
                        requires
                            idxu < 7u8, idx1u == add(idxu, 1u8),
                            m0 == if idxu == 0u8 { 0u16 } else { 0x7fu16 >> sub(7u8, idxu) },
                            m1 == 0x7fu16 >> sub(7u8, idx1u),
                            (out & m1) == (next_v & m1),
                            next_v == if bit { value | (1u16 << idxu) } else { value };
                },
            }
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn raw_mel_suffix_mono_and_matches(
    s: HtCleanupReaderState,
    rem: nat,
    suffix: u8,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_mel_suffix(s, rem, suffix).0.is_ok(),
        claims_bounded(raw_mel_suffix(s, rem, suffix).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_mel_suffix(s, rem, suffix).1),
        readers_mono(s, raw_mel_suffix(s, rem, suffix).1),
        ht_cleanup_mel_suffix(s, rem, suffix) == raw_mel_suffix(s, rem, suffix),
    decreases rem,
{
    reveal_with_fuel(ht_cleanup_mel_suffix, 1);
    if rem > 0 {
        let step = raw_reader_read_mel(s);
        let bit = step.0.get_Ok_0();
        let next_suf = if bit { (suffix << 1u8) | 1u8 } else { suffix << 1u8 };
        let end = raw_mel_suffix(step.1, (rem - 1) as nat, next_suf).1;
        assert(raw_readers_wf(step.1));
        assert(readers_mono(s, step.1));
        raw_mel_suffix_mono_and_matches(step.1, (rem - 1) as nat, next_suf, m_bound, v_bound);
        claims_bounded_backward(step.1, end, m_bound, v_bound);
        raw_read_mel_mono_and_matches(s, m_bound, v_bound);
        readers_mono_trans(s, step.1, end);
    }
}

#[verifier::spinoff_prover]
pub proof fn raw_mel_event_mono_and_matches(
    s: HtCleanupReaderState,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_mel_event(s).0.is_ok(),
        claims_bounded(raw_mel_event(s).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_mel_event(s).1),
        readers_mono(s, raw_mel_event(s).1),
        ht_cleanup_mel_event(s) == raw_mel_event(s),
{
    if s.mel_zero_events > 0 || s.mel_terminating_one {
        return;
    }
    let step = raw_reader_read_mel(s);
    assert(raw_readers_wf(step.1));
    assert(readers_mono(s, step.1));
    if step.0.get_Ok_0() {
        let end = raw_mel_event(s).1;
        claims_bounded_backward(step.1, end, m_bound, v_bound);
        raw_read_mel_mono_and_matches(s, m_bound, v_bound);
    } else {
        let exp = ht_mel_exponent(s.mel_state as nat);
        let suf = raw_mel_suffix(step.1, exp, 0);
        let end = raw_mel_event(s).1;
        assert(end.mel_last_byte == suf.1.mel_last_byte && end.vlc_last_byte == suf.1.vlc_last_byte);
        raw_mel_suffix_mono_and_matches(step.1, exp, 0, m_bound, v_bound);
        claims_bounded_backward(step.1, suf.1, m_bound, v_bound);
        raw_read_mel_mono_and_matches(s, m_bound, v_bound);
        readers_mono_trans(s, step.1, suf.1);
    }
}

#[verifier::spinoff_prover]
pub proof fn raw_quad_word_mono_and_matches(
    s: HtCleanupReaderState,
    table: Seq<u16>,
    context: u8,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        vlc_table_all_ok(table),
        raw_quad_word(s, table, context).0.is_ok(),
        claims_bounded(raw_quad_word(s, table, context).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_quad_word(s, table, context).1),
        readers_mono(s, raw_quad_word(s, table, context).1),
        ht_cleanup_quad_word(s, table, context) == raw_quad_word(s, table, context),
{
    reveal(vlc_table_all_ok);
    assert((0u16 >> 0u8) == 0u16) by (bit_vector);
    let raw_p = raw_peek_run(s.vlc, 7, 0, 0);
    raw_peek_run_preserves_low(s.vlc, 7, 0, 0);
    let real_p = ht_cleanup_peek_vlc(s, 7);
    ht_cleanup_peek_run_preserves_low(s, s.vlc, 7, 0, 0);
    let a = (raw_p & 0x7fu16) as u8;
    let b = (real_p & 0x7fu16) as u8;
    assert(a == raw_p as u8 && b == real_p as u8) by (bit_vector)
        requires raw_p < 128u16, real_p < 128u16,
            a == (raw_p & 0x7fu16) as u8, b == (real_p & 0x7fu16) as u8;

    let ev = if context == 0 { raw_mel_event(s) } else { (Ok(true), s) };
    let keep = ev.0.get_Ok_0();
    let word = if keep { table[(context as nat * 128 + a as nat) as int] } else { 0u16 };
    let length = (word & 7u16) as u8;
    let adv = raw_advance_vlc(ev.1, length as nat);
    let end = raw_quad_word(s, table, context).1;

    // First establish wf/mono of ev.1 and adv.1
    assert(claims_bounded(adv.1, m_bound, v_bound));
    if context == 0 {
        raw_mel_event_mono(s);
        raw_advance_vlc_vlc_mono(ev.1, length as nat);
        claims_bounded_backward(ev.1, adv.1, m_bound, v_bound);
        raw_mel_event_mono_and_matches(s, m_bound, v_bound);
    }
    raw_advance_vlc_mono_and_matches(ev.1, length as nat, m_bound, v_bound);
    readers_mono_trans(s, ev.1, adv.1);
    claims_bounded_backward(s, adv.1, m_bound, v_bound);

    if keep {
        vlc_table_all_ok_lookup(table, context as nat, a as nat);
        assert(1 <= length <= 7);
        // Relate raw_advance_vlc(ev.1, length) to s
        assert(ev.1.work_units >= s.work_units);
        let s_with_ev_mel = HtCleanupReaderState { vlc: s.vlc, ..s };
        assert(s_with_ev_mel == s);
        // `ev.1` may have a different `mel_last_byte` than `s`, so pass `ev.1`'s vlc with `s`'s mel
        raw_advance_vlc_same_bits_irrel_mel(ev.1, s, length as nat, m_bound, v_bound);
        raw_peek_agrees_on_advance_prefix(
            s, s.vlc, 7, 0, 0, 0, length as nat, m_bound, v_bound,
        );
        let mask_u16 = 0x7fu16 >> (7u8 - length);
        let mask_u8 = 0x7fu8 >> (7u8 - length);
        assert((a & mask_u8) == (b & mask_u8)) by (bit_vector)
            requires
                1u8 <= length <= 7u8,
                raw_p < 128u16, real_p < 128u16,
                a == raw_p as u8, b == real_p as u8,
                mask_u16 == 0x7fu16 >> sub(7u8, length),
                mask_u8 == 0x7fu8 >> sub(7u8, length),
                (raw_p & mask_u16) == (real_p & mask_u16);
        vlc_table_prefix_free(table, context, a, b);
        assert(table[(context as nat * 128 + b as nat) as int] == word);
    }
}

proof fn raw_advance_vlc_implies_vlc_raw_read(s: HtCleanupReaderState, count: nat)
    requires
        raw_advance_vlc(s, count).0.is_ok(),
        count <= 64,
    ensures
        vlc_raw_read_bits(s.vlc, count).0.is_ok(),
        vlc_raw_read_bits(s.vlc, count).1 == raw_advance_vlc(s, count).1.vlc,
    decreases count,
{
    if count > 0 {
        let step = raw_reader_read_vlc(s);
        raw_advance_vlc_implies_vlc_raw_read(step.1, (count - 1) as nat);
    }
}

#[verifier::spinoff_prover]
pub proof fn raw_uvlc_prefix_mono_and_matches(
    s: HtCleanupReaderState,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_uvlc_prefix(s).0.is_ok(),
        claims_bounded(raw_uvlc_prefix(s).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_uvlc_prefix(s).1),
        readers_mono(s, raw_uvlc_prefix(s).1),
        ht_uvlc_prefix(s) == raw_uvlc_prefix(s),
{
    reveal(ht_uvlc_prefix);
    let r1 = raw_reader_read_vlc(s);
    if r1.0.get_Ok_0() {
        raw_read_vlc_mono_and_matches(s, m_bound, v_bound);
    } else {
        assert(raw_readers_wf(r1.1) && readers_mono(s, r1.1));
        let r2 = raw_reader_read_vlc(r1.1);
        if r2.0.get_Ok_0() {
            raw_read_vlc_mono_and_matches(r1.1, m_bound, v_bound);
            claims_bounded_backward(r1.1, r2.1, m_bound, v_bound);
            raw_read_vlc_mono_and_matches(s, m_bound, v_bound);
            readers_mono_trans(s, r1.1, r2.1);
        } else {
            assert(raw_readers_wf(r2.1) && readers_mono(r1.1, r2.1));
            let r3 = raw_reader_read_vlc(r2.1);
            raw_read_vlc_mono_and_matches(r2.1, m_bound, v_bound);
            claims_bounded_backward(r2.1, r3.1, m_bound, v_bound);
            raw_read_vlc_mono_and_matches(r1.1, m_bound, v_bound);
            claims_bounded_backward(r1.1, r2.1, m_bound, v_bound);
            raw_read_vlc_mono_and_matches(s, m_bound, v_bound);
            readers_mono_trans(s, r1.1, r2.1);
            readers_mono_trans(s, r2.1, r3.1);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn raw_uvlc_suffix_mono_and_matches(
    s: HtCleanupReaderState,
    rem: nat,
    index: nat,
    val: u8,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_uvlc_suffix_run(s, rem, index, val).0.is_ok(),
        claims_bounded(raw_uvlc_suffix_run(s, rem, index, val).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_uvlc_suffix_run(s, rem, index, val).1),
        readers_mono(s, raw_uvlc_suffix_run(s, rem, index, val).1),
        ht_uvlc_suffix_run(s, rem, index, val) == raw_uvlc_suffix_run(s, rem, index, val),
    decreases rem,
{
    reveal_with_fuel(ht_uvlc_suffix_run, 1);
    if rem > 0 {
        let step = raw_reader_read_vlc(s);
        let bit = step.0.get_Ok_0();
        let next_v = if bit { val | (1u8 << (index as u8)) } else { val };
        let end = raw_uvlc_suffix_run(step.1, (rem - 1) as nat, index + 1, next_v).1;
        assert(raw_readers_wf(step.1) && readers_mono(s, step.1));
        raw_uvlc_suffix_mono_and_matches(step.1, (rem - 1) as nat, index + 1, next_v, m_bound, v_bound);
        claims_bounded_backward(step.1, end, m_bound, v_bound);
        raw_read_vlc_mono_and_matches(s, m_bound, v_bound);
        readers_mono_trans(s, step.1, end);
    }
}

// Helper monotonicity lemmas (without needing bounds yet, for chaining!)
proof fn raw_uvlc_prefix_mono(s: HtCleanupReaderState)
    requires raw_readers_wf(s), raw_uvlc_prefix(s).0.is_ok(),
    ensures raw_readers_wf(raw_uvlc_prefix(s).1), readers_mono(s, raw_uvlc_prefix(s).1),
{
    let r1 = raw_reader_read_vlc(s);
    if !r1.0.get_Ok_0() {
        let r2 = raw_reader_read_vlc(r1.1);
        readers_mono_trans(s, r1.1, r2.1);
        if !r2.0.get_Ok_0() {
            let r3 = raw_reader_read_vlc(r2.1);
            readers_mono_trans(s, r2.1, r3.1);
        }
    }
}

proof fn raw_uvlc_suffix_mono(s: HtCleanupReaderState, rem: nat, index: nat, val: u8)
    requires raw_readers_wf(s), raw_uvlc_suffix_run(s, rem, index, val).0.is_ok(),
    ensures raw_readers_wf(raw_uvlc_suffix_run(s, rem, index, val).1),
        readers_mono(s, raw_uvlc_suffix_run(s, rem, index, val).1),
    decreases rem,
{
    if rem > 0 {
        let step = raw_reader_read_vlc(s);
        let bit = step.0.get_Ok_0();
        let next_v = if bit { val | (1u8 << (index as u8)) } else { val };
        raw_uvlc_suffix_mono(step.1, (rem - 1) as nat, index + 1, next_v);
        readers_mono_trans(s, step.1, raw_uvlc_suffix_run(s, rem, index, val).1);
    }
}

proof fn raw_mel_suffix_mono(s: HtCleanupReaderState, rem: nat, suf: u8)
    requires raw_readers_wf(s), raw_mel_suffix(s, rem, suf).0.is_ok(),
    ensures raw_readers_wf(raw_mel_suffix(s, rem, suf).1),
        readers_mono(s, raw_mel_suffix(s, rem, suf).1),
        raw_mel_suffix(s, rem, suf).1.vlc == s.vlc,
    decreases rem,
{
    if rem > 0 {
        let step = raw_reader_read_mel(s);
        let bit = step.0.get_Ok_0();
        let next_s = if bit { (suf << 1u8) | 1u8 } else { suf << 1u8 };
        raw_mel_suffix_mono(step.1, (rem - 1) as nat, next_s);
        readers_mono_trans(s, step.1, raw_mel_suffix(s, rem, suf).1);
    }
}

proof fn raw_mel_event_mono(s: HtCleanupReaderState)
    requires raw_readers_wf(s), raw_mel_event(s).0.is_ok(),
    ensures raw_readers_wf(raw_mel_event(s).1), readers_mono(s, raw_mel_event(s).1),
        raw_mel_event(s).1.work_units >= s.work_units,
        raw_mel_event(s).1.vlc == s.vlc,
{
    if !(s.mel_zero_events > 0 || s.mel_terminating_one) {
        let step = raw_reader_read_mel(s);
        if !step.0.get_Ok_0() {
            let exp = ht_mel_exponent(s.mel_state as nat);
            raw_mel_suffix_mono(step.1, exp, 0);
            readers_mono_trans(s, step.1, raw_mel_suffix(step.1, exp, 0).1);
        }
    }
}

proof fn raw_quad_word_mono(s: HtCleanupReaderState, table: Seq<u16>, ctx: u8)
    requires raw_readers_wf(s), raw_quad_word(s, table, ctx).0.is_ok(),
    ensures raw_readers_wf(raw_quad_word(s, table, ctx).1),
        readers_mono(s, raw_quad_word(s, table, ctx).1),
{
    let ev = if ctx == 0 { raw_mel_event(s) } else { (Ok(true), s) };
    if ctx == 0 { raw_mel_event_mono(s); }
    let keep = ev.0.get_Ok_0();
    let idx = ctx as nat * 128 + (raw_peek_run(s.vlc, 7, 0, 0) & 0x7fu16) as nat;
    let word = if keep { table[idx as int] } else { 0u16 };
    let length = (word & 7u16) as u8;
    raw_advance_vlc_vlc_mono(ev.1, length as nat);
    readers_mono_trans(s, ev.1, raw_advance_vlc(ev.1, length as nat).1);
}

#[verifier::spinoff_prover]
pub proof fn raw_uvlc_pair_after_first_mono_and_matches(
    s: HtCleanupReaderState,
    first: (u8, u8, u8),
    bias: u8,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_uvlc_pair_after_first(s, first, bias).0.is_ok(),
        claims_bounded(raw_uvlc_pair_after_first(s, first, bias).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_uvlc_pair_after_first(s, first, bias).1),
        readers_mono(s, raw_uvlc_pair_after_first(s, first, bias).1),
        ht_uvlc_pair_after_first(s, first, bias) == raw_uvlc_pair_after_first(s, first, bias),
{
    let p2 = raw_uvlc_prefix(s);
    raw_uvlc_prefix_mono(s);
    let s1 = raw_uvlc_suffix_run(p2.1, first.1 as nat, 0, 0);
    raw_uvlc_suffix_mono(p2.1, first.1 as nat, 0, 0);
    let s2 = raw_uvlc_suffix_run(s1.1, p2.0.get_Ok_0().1 as nat, 0, 0);
    raw_uvlc_suffix_mono(s1.1, p2.0.get_Ok_0().1 as nat, 0, 0);

    raw_uvlc_suffix_mono_and_matches(s1.1, p2.0.get_Ok_0().1 as nat, 0, 0, m_bound, v_bound);
    claims_bounded_backward(s1.1, s2.1, m_bound, v_bound);
    raw_uvlc_suffix_mono_and_matches(p2.1, first.1 as nat, 0, 0, m_bound, v_bound);
    claims_bounded_backward(p2.1, s1.1, m_bound, v_bound);
    raw_uvlc_prefix_mono_and_matches(s, m_bound, v_bound);
    readers_mono_trans(s, p2.1, s1.1);
    readers_mono_trans(s, s1.1, s2.1);
}

#[verifier::spinoff_prover]
pub proof fn raw_uvlc_initial_mono_and_matches(
    s: HtCleanupReaderState,
    mode: u8,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_uvlc_initial(s, mode).0.is_ok(),
        claims_bounded(raw_uvlc_initial(s, mode).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_uvlc_initial(s, mode).1),
        readers_mono(s, raw_uvlc_initial(s, mode).1),
        ht_uvlc_initial(s, mode) == raw_uvlc_initial(s, mode),
{
    reveal(ht_uvlc_prefix_value);
    if mode == 0 {
        return;
    } else if mode == 1 || mode == 2 {
        let p = raw_uvlc_prefix(s);
        raw_uvlc_prefix_mono(s);
        let suf = raw_uvlc_suffix_run(p.1, p.0.get_Ok_0().1 as nat, 0, 0);
        raw_uvlc_suffix_mono_and_matches(p.1, p.0.get_Ok_0().1 as nat, 0, 0, m_bound, v_bound);
        claims_bounded_backward(p.1, suf.1, m_bound, v_bound);
        raw_uvlc_prefix_mono_and_matches(s, m_bound, v_bound);
        readers_mono_trans(s, p.1, suf.1);
    } else {
        let p1 = raw_uvlc_prefix(s);
        raw_uvlc_prefix_mono(s);
        let first = p1.0.get_Ok_0();
        if mode == 4 || first.2 <= 2 {
            let bias: u8 = if mode == 4 { 3 } else { 1 };
            let end = raw_uvlc_pair_after_first(p1.1, first, bias).1;
            raw_uvlc_pair_after_first_mono_and_matches(p1.1, first, bias, m_bound, v_bound);
            claims_bounded_backward(p1.1, end, m_bound, v_bound);
            raw_uvlc_prefix_mono_and_matches(s, m_bound, v_bound);
            readers_mono_trans(s, p1.1, end);
        } else {
            let b = raw_reader_read_vlc(p1.1);
            assert(raw_readers_wf(b.1) && readers_mono(p1.1, b.1));
            let suf = raw_uvlc_suffix_run(b.1, first.1 as nat, 0, 0);
            raw_uvlc_suffix_mono_and_matches(b.1, first.1 as nat, 0, 0, m_bound, v_bound);
            claims_bounded_backward(b.1, suf.1, m_bound, v_bound);
            raw_read_vlc_mono_and_matches(p1.1, m_bound, v_bound);
            claims_bounded_backward(p1.1, b.1, m_bound, v_bound);
            raw_uvlc_prefix_mono_and_matches(s, m_bound, v_bound);
            readers_mono_trans(s, p1.1, b.1);
            readers_mono_trans(s, b.1, suf.1);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn raw_uvlc_non_initial_mono_and_matches(
    s: HtCleanupReaderState,
    mode: u8,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s),
        raw_uvlc_non_initial(s, mode).0.is_ok(),
        claims_bounded(raw_uvlc_non_initial(s, mode).1, m_bound, v_bound),
        bounds_valid(s.vlc.input, s.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(raw_uvlc_non_initial(s, mode).1),
        readers_mono(s, raw_uvlc_non_initial(s, mode).1),
        ht_uvlc_non_initial(s, mode) == raw_uvlc_non_initial(s, mode),
{
    reveal(ht_uvlc_prefix_value);
    if mode == 0 {
        return;
    } else if mode == 1 || mode == 2 {
        let p = raw_uvlc_prefix(s);
        raw_uvlc_prefix_mono(s);
        let suf = raw_uvlc_suffix_run(p.1, p.0.get_Ok_0().1 as nat, 0, 0);
        raw_uvlc_suffix_mono_and_matches(p.1, p.0.get_Ok_0().1 as nat, 0, 0, m_bound, v_bound);
        claims_bounded_backward(p.1, suf.1, m_bound, v_bound);
        raw_uvlc_prefix_mono_and_matches(s, m_bound, v_bound);
        readers_mono_trans(s, p.1, suf.1);
    } else {
        let p1 = raw_uvlc_prefix(s);
        raw_uvlc_prefix_mono(s);
        let first = p1.0.get_Ok_0();
        let end = raw_uvlc_pair_after_first(p1.1, first, 1).1;
        raw_uvlc_pair_after_first_mono_and_matches(p1.1, first, 1, m_bound, v_bound);
        claims_bounded_backward(p1.1, end, m_bound, v_bound);
        raw_uvlc_prefix_mono_and_matches(s, m_bound, v_bound);
        readers_mono_trans(s, p1.1, end);
    }
}

proof fn raw_advance_vlc_same_bits_irrel_mel(
    s1: HtCleanupReaderState,
    s2: HtCleanupReaderState,
    count: nat,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(s1),
        raw_readers_wf(s2),
        s1.vlc == s2.vlc,
        s1.terminal_byte == s2.terminal_byte,
        s1.maximum_work_units == s2.maximum_work_units,
        s2.work_units <= s1.work_units,
        claims_bounded(s2, m_bound, v_bound),
        raw_advance_vlc(s1, count).0.is_ok(),
        claims_bounded(raw_advance_vlc(s1, count).1, m_bound, v_bound),
    ensures
        raw_advance_vlc(s2, count).0.is_ok(),
        claims_bounded(raw_advance_vlc(s2, count).1, m_bound, v_bound),
    decreases count,
{
    if count > 0 {
        let r1 = raw_reader_read_vlc(s1);
        let r2 = raw_reader_read_vlc(s2);
        assert(r1.0.is_ok() && r2.0.is_ok());
        assert(r1.1.vlc == r2.1.vlc);
        assert(r2.1.work_units <= r1.1.work_units);
        assert(r2.1.vlc_last_byte == r1.1.vlc_last_byte);
        assert(raw_readers_wf(r1.1) && raw_readers_wf(r2.1));
        raw_advance_vlc_vlc_mono(r1.1, (count - 1) as nat);
        assert(claims_bounded(r2.1, m_bound, v_bound));
        raw_advance_vlc_same_bits_irrel_mel(r1.1, r2.1, (count - 1) as nat, m_bound, v_bound);
    }
}

proof fn raw_metadata_words_run_mono(
    state: HtMetadataWordsState,
    previous: Seq<u8>,
    pair: nat,
    initial: bool,
    member: nat,
)
    requires
        raw_readers_wf(state.readers),
        raw_metadata_words_run(state, previous, pair, initial, member).0.is_ok(),
    ensures
        ({
            let end = raw_metadata_words_run(state, previous, pair, initial, member).1;
            raw_readers_wf(end.readers)
                && readers_mono(state.readers, end.readers)
                && end.words.len() == state.words.len()
                && end.contexts.len() == state.contexts.len()
        }),
    decreases 2nat - member,
{
    if member < 2 && pair + member < previous.len() {
        let index = pair + member;
        let ctx = ht_metadata_context(previous, state.left, index, initial);
        let read = raw_quad_word(state.readers, crate::tier1::ht_vlc_table_view(initial), ctx);
        raw_quad_word_mono(state.readers, crate::tier1::ht_vlc_table_view(initial), ctx);
        let sig = ((read.0.get_Ok_0() >> 4u16) & 0x0fu16) as u8;
        let next = HtMetadataWordsState {
            readers: read.1,
            current: state.current.update(index as int, sig),
            left: ht_metadata_left(sig, initial),
            words: state.words.update(member as int, read.0.get_Ok_0()),
            contexts: state.contexts.update(member as int, ctx),
        };
        raw_metadata_words_run_mono(next, previous, pair, initial, member + 1);
        readers_mono_trans(state.readers, next.readers, raw_metadata_words_run(next, previous, pair, initial, member + 1).1.readers);
    }
}

#[verifier::spinoff_prover]
proof fn raw_metadata_words_run_matches(
    state: HtMetadataWordsState,
    previous: Seq<u8>,
    pair: nat,
    initial: bool,
    member: nat,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(state.readers),
        vlc_table_all_ok(crate::tier1::ht_vlc_table_view(initial)),
        raw_metadata_words_run(state, previous, pair, initial, member).0.is_ok(),
        claims_bounded(raw_metadata_words_run(state, previous, pair, initial, member).1.readers, m_bound, v_bound),
        bounds_valid(state.readers.vlc.input, state.readers.terminal_byte, m_bound, v_bound),
    ensures
        ht_metadata_words_run(state, previous, pair, initial, member)
            == raw_metadata_words_run(state, previous, pair, initial, member),
    decreases 2nat - member,
{
    reveal_with_fuel(ht_metadata_words_run, 1);
    if member < 2 && pair + member < previous.len() {
        let index = pair + member;
        let ctx = ht_metadata_context(previous, state.left, index, initial);
        let table = crate::tier1::ht_vlc_table_view(initial);
        let read = raw_quad_word(state.readers, table, ctx);
        raw_quad_word_mono(state.readers, table, ctx);
        let sig = ((read.0.get_Ok_0() >> 4u16) & 0x0fu16) as u8;
        let next = HtMetadataWordsState {
            readers: read.1,
            current: state.current.update(index as int, sig),
            left: ht_metadata_left(sig, initial),
            words: state.words.update(member as int, read.0.get_Ok_0()),
            contexts: state.contexts.update(member as int, ctx),
        };
        let end = raw_metadata_words_run(next, previous, pair, initial, member + 1).1;
        raw_metadata_words_run_mono(next, previous, pair, initial, member + 1);
        claims_bounded_backward(next.readers, end.readers, m_bound, v_bound);
        raw_quad_word_mono_and_matches(state.readers, table, ctx, m_bound, v_bound);
        raw_metadata_words_run_matches(next, previous, pair, initial, member + 1, m_bound, v_bound);
    }
}

proof fn ht_metadata_emits_run_mono(
    state: HtMetadataPairState,
    words: Seq<u16>,
    contexts: Seq<u8>,
    values: [u8; 2],
    pair: nat,
    row: nat,
    width: u16,
    height: u16,
    maximum_u: u8,
    initial: bool,
    member: nat,
)
    requires
        raw_readers_wf(state.readers),
        ht_metadata_emits_run(state, words, contexts, values, pair, row, width, height, maximum_u, initial, member).0.is_ok(),
    ensures
        ({
            let end = ht_metadata_emits_run(state, words, contexts, values, pair, row, width, height, maximum_u, initial, member).1;
            raw_readers_wf(end.readers) && readers_mono(state.readers, end.readers)
        }),
    decreases 2nat - member,
{
    reveal_with_fuel(ht_metadata_emits_run, 1);
    if member < 2 && pair + member < state.current.len() {
        let index = pair + member;
        let emit = ht_metadata_emit(state.readers, state.quads, state.significant, HtMetadataQuadInput {
            index: index as usize, row: row as usize, width, height, maximum_u,
            word: words[member as int], context: contexts[member as int],
            significance: state.current[index as int], u_value: values[member as int], initial,
        });
        let changed = HtMetadataPairState { readers: emit.1, quads: emit.2, significant: emit.3, ..state };
        assert(raw_readers_wf(changed.readers) && readers_mono(state.readers, changed.readers));
        ht_metadata_emits_run_mono(changed, words, contexts, values, pair, row, width, height, maximum_u, initial, member + 1);
        readers_mono_trans(
            state.readers,
            changed.readers,
            ht_metadata_emits_run(changed, words, contexts, values, pair, row, width, height, maximum_u, initial, member + 1).1.readers,
        );
    }
}

#[verifier::spinoff_prover]
proof fn raw_metadata_u_values_mono(readers: HtCleanupReaderState, words: Seq<u16>, initial: bool)
    requires
        raw_readers_wf(readers),
        words.len() == 2,
        raw_metadata_u_values(readers, words, initial).0.is_ok(),
    ensures
        raw_readers_wf(raw_metadata_u_values(readers, words, initial).1),
        readers_mono(readers, raw_metadata_u_values(readers, words, initial).1),
{
    let mode = (if words[0] & 8u16 != 0 { 1u8 } else { 0u8 })
        | (if words[1] & 8u16 != 0 { 2u8 } else { 0u8 });
    let ev = if initial && mode == 3 { raw_mel_event(readers) } else { (Ok(false), readers) };
    if initial && mode == 3 { raw_mel_event_mono(readers); }
    let sel = if ev.0.get_Ok_0() { 4u8 } else { mode };
    if initial {
        if sel == 1 || sel == 2 {
            let p = raw_uvlc_prefix(ev.1);
            raw_uvlc_prefix_mono(ev.1);
            raw_uvlc_suffix_mono(p.1, p.0.get_Ok_0().1 as nat, 0, 0);
            readers_mono_trans(ev.1, p.1, raw_uvlc_suffix_run(p.1, p.0.get_Ok_0().1 as nat, 0, 0).1);
        } else if sel == 3 || sel == 4 {
            let p1 = raw_uvlc_prefix(ev.1);
            raw_uvlc_prefix_mono(ev.1);
            let first = p1.0.get_Ok_0();
            if sel == 4 || first.2 <= 2 {
                let p2 = raw_uvlc_prefix(p1.1);
                raw_uvlc_prefix_mono(p1.1);
                let s1 = raw_uvlc_suffix_run(p2.1, first.1 as nat, 0, 0);
                raw_uvlc_suffix_mono(p2.1, first.1 as nat, 0, 0);
                raw_uvlc_suffix_mono(s1.1, p2.0.get_Ok_0().1 as nat, 0, 0);
                readers_mono_trans(ev.1, p1.1, p2.1);
                readers_mono_trans(ev.1, p2.1, s1.1);
                readers_mono_trans(ev.1, s1.1, raw_uvlc_suffix_run(s1.1, p2.0.get_Ok_0().1 as nat, 0, 0).1);
            } else {
                let b = raw_reader_read_vlc(p1.1);
                raw_uvlc_suffix_mono(b.1, first.1 as nat, 0, 0);
                readers_mono_trans(ev.1, p1.1, b.1);
                readers_mono_trans(ev.1, b.1, raw_uvlc_suffix_run(b.1, first.1 as nat, 0, 0).1);
            }
        }
    } else if sel == 1 || sel == 2 {
        let p = raw_uvlc_prefix(ev.1);
        raw_uvlc_prefix_mono(ev.1);
        raw_uvlc_suffix_mono(p.1, p.0.get_Ok_0().1 as nat, 0, 0);
        readers_mono_trans(ev.1, p.1, raw_uvlc_suffix_run(p.1, p.0.get_Ok_0().1 as nat, 0, 0).1);
    } else if sel == 3 {
        let p1 = raw_uvlc_prefix(ev.1);
        raw_uvlc_prefix_mono(ev.1);
        let first = p1.0.get_Ok_0();
        let p2 = raw_uvlc_prefix(p1.1);
        raw_uvlc_prefix_mono(p1.1);
        let s1 = raw_uvlc_suffix_run(p2.1, first.1 as nat, 0, 0);
        raw_uvlc_suffix_mono(p2.1, first.1 as nat, 0, 0);
        raw_uvlc_suffix_mono(s1.1, p2.0.get_Ok_0().1 as nat, 0, 0);
        readers_mono_trans(ev.1, p1.1, p2.1);
        readers_mono_trans(ev.1, p2.1, s1.1);
        readers_mono_trans(ev.1, s1.1, raw_uvlc_suffix_run(s1.1, p2.0.get_Ok_0().1 as nat, 0, 0).1);
    }
    readers_mono_trans(readers, ev.1, raw_metadata_u_values(readers, words, initial).1);
}

#[verifier::spinoff_prover]
proof fn raw_metadata_pair_mono_and_matches(
    state: HtMetadataPairState,
    previous: Seq<u8>,
    pair: nat,
    row: nat,
    width: u16,
    height: u16,
    maximum_u: u8,
    initial: bool,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(state.readers),
        vlc_table_all_ok(crate::tier1::ht_vlc_table_view(initial)),
        raw_metadata_pair(state, previous, pair, row, width, height, maximum_u, initial).0.is_ok(),
        claims_bounded(
            raw_metadata_pair(state, previous, pair, row, width, height, maximum_u, initial).1.readers,
            m_bound,
            v_bound,
        ),
        bounds_valid(state.readers.vlc.input, state.readers.terminal_byte, m_bound, v_bound),
    ensures
        raw_readers_wf(
            raw_metadata_pair(state, previous, pair, row, width, height, maximum_u, initial).1.readers,
        ),
        readers_mono(
            state.readers,
            raw_metadata_pair(state, previous, pair, row, width, height, maximum_u, initial).1.readers,
        ),
        ht_metadata_pair(state, previous, pair, row, width, height, maximum_u, initial)
            == raw_metadata_pair(state, previous, pair, row, width, height, maximum_u, initial),
{
    let w_init = HtMetadataWordsState {
        readers: state.readers,
        current: state.current,
        left: state.left,
        words: Seq::new(2, |i: int| 0u16),
        contexts: Seq::new(2, |i: int| 0u8),
    };
    let w_run = raw_metadata_words_run(w_init, previous, pair, initial, 0);
    raw_metadata_words_run_mono(w_init, previous, pair, initial, 0);
    let words = raw_metadata_words(state.readers, state.current, state.left, previous, pair, initial);
    let (cache, contexts) = words.0.get_Ok_0();
    let changed = HtMetadataPairState {
        readers: words.1, quads: state.quads, significant: state.significant,
        current: words.2, left: words.3,
    };
    let uv = raw_metadata_u_values(changed.readers, cache, initial);
    raw_metadata_u_values_mono(changed.readers, cache, initial);
    let consumed = HtMetadataPairState { readers: uv.1, ..changed };
    let end = ht_metadata_emits_run(
        consumed, cache, contexts, uv.0.get_Ok_0(), pair, row, width, height, maximum_u, initial, 0,
    ).1;
    ht_metadata_emits_run_mono(
        consumed, cache, contexts, uv.0.get_Ok_0(), pair, row, width, height, maximum_u, initial, 0,
    );
    claims_bounded_backward(consumed.readers, end.readers, m_bound, v_bound);
    claims_bounded_backward(changed.readers, consumed.readers, m_bound, v_bound);
    readers_mono_trans(state.readers, changed.readers, consumed.readers);
    readers_mono_trans(state.readers, consumed.readers, end.readers);

    raw_metadata_words_run_matches(w_init, previous, pair, initial, 0, m_bound, v_bound);
    let mode = (if cache[0] & 8u16 != 0 { 1u8 } else { 0u8 })
        | (if cache[1] & 8u16 != 0 { 2u8 } else { 0u8 });
    let ev = if initial && mode == 3 { raw_mel_event(changed.readers) } else { (Ok(false), changed.readers) };
    let sel = if ev.0.get_Ok_0() { 4u8 } else { mode };
    if initial {
        if mode == 3 { raw_mel_event_mono(changed.readers); }
        raw_uvlc_initial_mono_and_matches(ev.1, sel, m_bound, v_bound);
        if mode == 3 {
            claims_bounded_backward(ev.1, consumed.readers, m_bound, v_bound);
            raw_mel_event_mono_and_matches(changed.readers, m_bound, v_bound);
        }
    } else {
        raw_uvlc_non_initial_mono_and_matches(ev.1, sel, m_bound, v_bound);
    }
}

proof fn raw_metadata_pairs_mono(
    state: HtMetadataPairState,
    previous: Seq<u8>,
    row: nat,
    width: u16,
    height: u16,
    maximum_u: u8,
    count: nat,
)
    requires
        raw_readers_wf(state.readers),
        raw_metadata_pairs(state, previous, row, width, height, maximum_u, count).0.is_ok(),
    ensures
        raw_readers_wf(raw_metadata_pairs(state, previous, row, width, height, maximum_u, count).1.readers),
        readers_mono(state.readers, raw_metadata_pairs(state, previous, row, width, height, maximum_u, count).1.readers),
    decreases count,
{
    if count > 0 {
        let prefix = raw_metadata_pairs(state, previous, row, width, height, maximum_u, (count - 1) as nat);
        raw_metadata_pairs_mono(state, previous, row, width, height, maximum_u, (count - 1) as nat);
        let pair = 2 * ((count - 1) as nat);
        let initial = row == 0;
        let p_state = prefix.1;
        let w_init = HtMetadataWordsState {
            readers: p_state.readers, current: p_state.current, left: p_state.left,
            words: Seq::new(2, |i: int| 0u16), contexts: Seq::new(2, |i: int| 0u8),
        };
        raw_metadata_words_run_mono(w_init, previous, pair, initial, 0);
        let words = raw_metadata_words(p_state.readers, p_state.current, p_state.left, previous, pair, initial);
        let (cache, contexts) = words.0.get_Ok_0();
        let changed = HtMetadataPairState {
            readers: words.1, quads: p_state.quads, significant: p_state.significant,
            current: words.2, left: words.3,
        };
        let uv = raw_metadata_u_values(changed.readers, cache, initial);
        raw_metadata_u_values_mono(changed.readers, cache, initial);
        let consumed = HtMetadataPairState { readers: uv.1, ..changed };
        ht_metadata_emits_run_mono(
            consumed, cache, contexts, uv.0.get_Ok_0(), pair, row, width, height, maximum_u, initial, 0,
        );
        let end = raw_metadata_pair(p_state, previous, pair, row, width, height, maximum_u, initial).1;
        readers_mono_trans(p_state.readers, changed.readers, consumed.readers);
        readers_mono_trans(p_state.readers, consumed.readers, end.readers);
        readers_mono_trans(state.readers, p_state.readers, end.readers);
    }
}

#[verifier::spinoff_prover]
proof fn raw_metadata_pairs_matches(
    state: HtMetadataPairState,
    previous: Seq<u8>,
    row: nat,
    width: u16,
    height: u16,
    maximum_u: u8,
    count: nat,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(state.readers),
        vlc_table_all_ok(crate::tier1::ht_vlc_table_view(row == 0)),
        raw_metadata_pairs(state, previous, row, width, height, maximum_u, count).0.is_ok(),
        claims_bounded(
            raw_metadata_pairs(state, previous, row, width, height, maximum_u, count).1.readers,
            m_bound,
            v_bound,
        ),
        bounds_valid(state.readers.vlc.input, state.readers.terminal_byte, m_bound, v_bound),
    ensures
        ht_metadata_pairs(state, previous, row, width, height, maximum_u, count)
            == raw_metadata_pairs(state, previous, row, width, height, maximum_u, count),
    decreases count,
{
    reveal_with_fuel(ht_metadata_pairs, 1);
    if count > 0 {
        let prefix = raw_metadata_pairs(state, previous, row, width, height, maximum_u, (count - 1) as nat);
        raw_metadata_pairs_mono(state, previous, row, width, height, maximum_u, (count - 1) as nat);
        let end = raw_metadata_pairs(state, previous, row, width, height, maximum_u, count).1;
        raw_metadata_pair_mono_and_matches(
            prefix.1, previous, 2 * ((count - 1) as nat), row, width, height, maximum_u, row == 0,
            m_bound, v_bound,
        );
        claims_bounded_backward(prefix.1.readers, end.readers, m_bound, v_bound);
        raw_metadata_pairs_matches(state, previous, row, width, height, maximum_u, (count - 1) as nat, m_bound, v_bound);
    }
}

pub proof fn raw_metadata_rows_mono(
    state: HtMetadataRowState,
    width: u16,
    height: u16,
    maximum_u: u8,
    count: nat,
)
    requires
        raw_readers_wf(state.readers),
        raw_metadata_rows(state, width, height, maximum_u, count).0.is_ok(),
    ensures
        raw_readers_wf(raw_metadata_rows(state, width, height, maximum_u, count).1.readers),
        readers_mono(state.readers, raw_metadata_rows(state, width, height, maximum_u, count).1.readers),
    decreases count,
{
    if count > 0 {
        let prefix = raw_metadata_rows(state, width, height, maximum_u, (count - 1) as nat);
        raw_metadata_rows_mono(state, width, height, maximum_u, (count - 1) as nat);
        let init = ht_metadata_row_initial(prefix.1);
        raw_metadata_pairs_mono(
            init, prefix.1.previous, (count - 1) as nat, width, height, maximum_u,
            (prefix.1.previous.len() + 1) / 2,
        );
        let end = raw_metadata_rows(state, width, height, maximum_u, count).1;
        readers_mono_trans(state.readers, prefix.1.readers, end.readers);
    }
}

#[verifier::spinoff_prover]
pub proof fn raw_metadata_rows_matches_real(
    state: HtMetadataRowState,
    width: u16,
    height: u16,
    maximum_u: u8,
    count: nat,
    m_bound: Option<u16>,
    v_bound: Option<u16>,
)
    requires
        raw_readers_wf(state.readers),
        vlc_table_all_ok(crate::tier1::ht_vlc_table_view(true)),
        vlc_table_all_ok(crate::tier1::ht_vlc_table_view(false)),
        raw_metadata_rows(state, width, height, maximum_u, count).0.is_ok(),
        claims_bounded(
            raw_metadata_rows(state, width, height, maximum_u, count).1.readers,
            m_bound,
            v_bound,
        ),
        bounds_valid(state.readers.vlc.input, state.readers.terminal_byte, m_bound, v_bound),
    ensures
        ht_metadata_rows(state, width, height, maximum_u, count)
            == raw_metadata_rows(state, width, height, maximum_u, count),
    decreases count,
{
    reveal_with_fuel(ht_metadata_rows, 1);
    if count > 0 {
        let prefix = raw_metadata_rows(state, width, height, maximum_u, (count - 1) as nat);
        raw_metadata_rows_mono(state, width, height, maximum_u, (count - 1) as nat);
        let init = ht_metadata_row_initial(prefix.1);
        let row_res = raw_metadata_pairs(
            init, prefix.1.previous, (count - 1) as nat, width, height, maximum_u,
            (prefix.1.previous.len() + 1) / 2,
        );
        raw_metadata_pairs_mono(
            init, prefix.1.previous, (count - 1) as nat, width, height, maximum_u,
            (prefix.1.previous.len() + 1) / 2,
        );
        raw_metadata_pairs_matches(
            init, prefix.1.previous, (count - 1) as nat, width, height, maximum_u,
            (prefix.1.previous.len() + 1) / 2, m_bound, v_bound,
        );
        claims_bounded_backward(prefix.1.readers, row_res.1.readers, m_bound, v_bound);
        raw_metadata_rows_matches_real(state, width, height, maximum_u, (count - 1) as nat, m_bound, v_bound);
    }
}

// ============================================================================
// 6. UVLC LUT spec definitions (verified against const tables via compute)
// ============================================================================

pub open spec fn uvlc_prefix_spec(x: u8) -> (u8, u8, u8) {
    if (x & 1u8) != 0 {
        (1u8, 0u8, 1u8)
    } else if (x & 2u8) != 0 {
        (2u8, 0u8, 2u8)
    } else if (x & 4u8) != 0 {
        (3u8, 1u8, 3u8)
    } else {
        (5u8, 5u8, 3u8)
    }
}

pub open spec fn uvlc_single_entry(x: u8) -> u16 {
    let (base, slen, plen) = uvlc_prefix_spec(x);
    let suf: u8 = if slen == 0 {
        0u8
    } else if slen == 1 {
        (x >> plen) & 1u8
    } else {
        (x >> plen) & 31u8
    };
    let val = (base + suf) as u16;
    let total = (plen + slen) as u16;
    val | (total << 8u16)
}

pub open spec fn uvlc_pair_entry(x: u8) -> u32 {
    let (b0, s0, p0) = uvlc_prefix_spec(x);
    let (b1, s1, p1) = uvlc_prefix_spec(x >> p0);
    let psum = (p0 + p1) as u32;
    let total = (p0 + p1 + s0 + s1) as u32;
    psum
        | ((b0 as u32) << 4u32)
        | ((s0 as u32) << 8u32)
        | ((b1 as u32) << 12u32)
        | ((s1 as u32) << 16u32)
        | (total << 20u32)
}

pub open spec fn uvlc_single_lut_ok_from(lut: Seq<u16>, i: nat) -> bool
    decreases 256nat - i,
{
    if i >= 256 {
        true
    } else {
        lut[i as int] == uvlc_single_entry(i as u8) && uvlc_single_lut_ok_from(lut, i + 1)
    }
}

pub open spec fn uvlc_pair_lut_ok_from(lut: Seq<u32>, i: nat) -> bool
    decreases 64nat - i,
{
    if i >= 64 {
        true
    } else {
        lut[i as int] == uvlc_pair_entry(i as u8) && uvlc_pair_lut_ok_from(lut, i + 1)
    }
}

pub proof fn uvlc_single_lut_lookup(lut: Seq<u16>, start: nat, i: nat)
    requires
        lut.len() == 256,
        start <= i < 256,
        uvlc_single_lut_ok_from(lut, start),
    ensures
        lut[i as int] == uvlc_single_entry(i as u8),
    decreases i - start,
{
    if start < i {
        uvlc_single_lut_lookup(lut, start + 1, i);
    }
}

#[verifier::opaque]
pub open spec fn uvlc_single_lut_all_ok(lut: Seq<u16>) -> bool {
    lut.len() == 256 && uvlc_single_lut_ok_from(lut, 0)
}

#[verifier::opaque]
pub open spec fn uvlc_pair_lut_all_ok(lut: Seq<u32>) -> bool {
    lut.len() == 64 && uvlc_pair_lut_ok_from(lut, 0)
}

pub proof fn uvlc_single_lut_all_lookup(lut: Seq<u16>, i: nat)
    requires
        uvlc_single_lut_all_ok(lut),
        i < 256,
    ensures
        lut[i as int] == uvlc_single_entry(i as u8),
{
    reveal(uvlc_single_lut_all_ok);
    uvlc_single_lut_lookup(lut, 0, i);
}

pub proof fn uvlc_pair_lut_all_lookup(lut: Seq<u32>, i: nat)
    requires
        uvlc_pair_lut_all_ok(lut),
        i < 64,
    ensures
        lut[i as int] == uvlc_pair_entry(i as u8),
{
    reveal(uvlc_pair_lut_all_ok);
    uvlc_pair_lut_lookup(lut, 0, i);
}

pub proof fn uvlc_pair_lut_lookup(lut: Seq<u32>, start: nat, i: nat)
    requires
        lut.len() == 64,
        start <= i < 64,
        uvlc_pair_lut_ok_from(lut, start),
    ensures
        lut[i as int] == uvlc_pair_entry(i as u8),
    decreases i - start,
{
    if start < i {
        uvlc_pair_lut_lookup(lut, start + 1, i);
    }
}

// ============================================================================
// 7. Bridge lemmas from FastRevVlc 64-bit buffer to raw_peek / raw_advance / raw_uvlc / last_byte
// ============================================================================

pub open spec fn vlc_bits_pos_inv(s: HtReverseVlcState) -> bool {
    2 <= s.input.len() <= 4079
        && if !s.has_byte {
            s.bits_read == vlc_total_bits_from(s.input, 0)
        } else {
            s.current_byte <= s.input.len() - 2
                && s.next_bit <= s.last_bit
                && s.last_bit < 8
                && (s.last_bit - s.next_bit + 1) <= vlc_byte_bits(s.input, s.current_byte as nat)
                && s.bits_read + (s.last_bit - s.next_bit + 1)
                    == vlc_total_bits_from(s.input, s.current_byte as nat)
                && s.later_byte_requires_unstuffing == if s.current_byte == s.input.len() - 2 {
                    (s.input[s.current_byte as int] | 0x0fu8) > 0x8fu8
                } else {
                    s.input[s.current_byte as int] > 0x8fu8
                }
        }
}

pub open spec fn vlc_last_byte_inv(s: HtCleanupReaderState) -> bool {
    vlc_bits_pos_inv(s.vlc)
        && match s.vlc_last_byte {
            None => s.vlc.bits_read == 0,
            Some(last) => last <= s.terminal_byte
                && vlc_total_bits_from(s.vlc.input, (last as nat) + 1) < s.vlc.bits_read
                && s.vlc.bits_read <= vlc_total_bits_from(s.vlc.input, last as nat),
        }
}

#[verifier::spinoff_prover]
pub proof fn vlc_last_byte_inv_read_1(s: HtCleanupReaderState)
    requires
        raw_readers_wf(s),
        vlc_last_byte_inv(s),
        raw_reader_read_vlc(s).0.is_ok(),
    ensures
        vlc_last_byte_inv(raw_reader_read_vlc(s).1),
{
    let idx = s.vlc.current_byte;
    let next = raw_reader_read_vlc(s).1;
    assert(next.vlc_last_byte == Some(idx as u16));
    assert(next.vlc.bits_read == s.vlc.bits_read + 1);
    assert(vlc_total_bits_from(s.vlc.input, idx as nat)
        == vlc_byte_bits(s.vlc.input, idx as nat) + vlc_total_bits_from(s.vlc.input, (idx as nat) + 1));
    assert(vlc_total_bits_from(s.vlc.input, (idx as nat) + 1) < next.vlc.bits_read);
    assert(next.vlc.bits_read <= vlc_total_bits_from(s.vlc.input, idx as nat));
    if s.vlc.next_bit == s.vlc.last_bit {
        if idx == 0 {
            assert(!next.vlc.has_byte);
            assert(next.vlc.bits_read == vlc_total_bits_from(s.vlc.input, 0));
        } else {
            let pidx = (idx - 1) as usize;
            assert(next.vlc.has_byte && next.vlc.current_byte == pidx && next.vlc.next_bit == 0);
            assert(vlc_byte_later_gt_8f(s.vlc.input, pidx as nat) == s.vlc.later_byte_requires_unstuffing);
            assert(next.vlc.last_bit == (vlc_byte_bits(s.vlc.input, pidx as nat) - 1) as u8);
            assert(vlc_total_bits_from(s.vlc.input, pidx as nat)
                == vlc_byte_bits(s.vlc.input, pidx as nat) + vlc_total_bits_from(s.vlc.input, idx as nat));
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn vlc_raw_read_bits_1(s: HtReverseVlcState, buf: u64, n: nat)
    requires
        1 <= n <= 64,
        vlc_raw_read_bits(s, n).0 == Ok::<u64, crate::DecodeError>(buf),
    ensures
        ht_reverse_vlc_read(s).0 == Ok::<bool, crate::DecodeError>((buf & 1u64) != 0u64),
        vlc_raw_read_bits(ht_reverse_vlc_read(s).1, (n - 1) as nat)
            == (Ok::<u64, crate::DecodeError>(buf >> 1u64), vlc_raw_read_bits(s, n).1),
{
    reveal_with_fuel(vlc_raw_read_bits, 2);
    vlc_raw_read_bits_split(s, 1, (n - 1) as nat);
    let r = ht_reverse_vlc_read(s);
    let bit = r.0.get_Ok_0();
    let bbit: u64 = if bit { 1u64 } else { 0u64 };
    assert(vlc_raw_read_bits(s, 1).0 == Ok::<u64, crate::DecodeError>((0u64 << 1u64) | bbit));
    assert(low_mask_u64(1u8) == (u64::MAX >> 63u64));
    assert(((0u64 << 1u64) | bbit) == bbit && (u64::MAX >> 63u64) == 1u64
        && (bit == ((buf & 1u64) != 0u64))) by (bit_vector)
        requires
            bbit == if bit { 1u64 } else { 0u64 },
            ((0u64 << 1u64) | bbit) == (buf & (u64::MAX >> 63u64));
}

#[verifier::spinoff_prover]
pub proof fn vlc_raw_peek_matches_buf_aux(
    copy: HtReverseVlcState,
    rem_peek: nat,
    index: nat,
    acc: u16,
    buf_bits: nat,
    buf: u64,
    remaining: usize,
)
    requires
        copy.input.len() <= 4079,
        copy.has_byte ==> copy.current_byte < copy.input.len(),
        index + rem_peek <= 7,
        (acc >> (index as u8)) == 0u16,
        buf_bits <= 64,
        buf_bits < 64 ==> (buf >> (buf_bits as u64)) == 0u64,
        buf_bits >= rem_peek || remaining == 0,
        vlc_raw_read_bits(copy, buf_bits).0 == Ok::<u64, crate::DecodeError>(buf),
        vlc_at_boundary(vlc_raw_read_bits(copy, buf_bits).1, remaining),
    ensures
        raw_peek_run(copy, rem_peek, index, acc)
            == (acc | (((buf & low_mask_u64(rem_peek as u8)) as u16) << (index as u8))),
    decreases rem_peek,
{
    if rem_peek == 0 {
        let idxu = index as u8;
        assert((acc | (((buf & 0u64) as u16) << idxu)) == acc) by (bit_vector)
            requires idxu <= 7u8;
        return;
    }
    if buf_bits == 0 {
        assert(remaining == 0);
        let prod = vlc_raw_read_bits(copy, 0).1;
        assert(prod == copy && !copy.has_byte && buf == 0u64);
        assert(ht_reverse_vlc_position(copy).is_none());
        let rpu = rem_peek as u8;
        let idxu = index as u8;
        let mrp = low_mask_u64(rpu);
        assert((acc | (((0u64 & mrp) as u16) << idxu)) == acc) by (bit_vector)
            requires idxu <= 7u8;
        return;
    }
    vlc_raw_read_bits_1(copy, buf, buf_bits);
    let r = ht_reverse_vlc_read(copy);
    let bit = r.0.get_Ok_0();
    let next_buf = buf >> 1u64;
    let next_acc = if bit { acc | (1u16 << (index as u8)) } else { acc };
    let idxu = index as u8;
    let idx1u = (index + 1) as u8;
    assert((next_acc >> idx1u) == 0u16) by (bit_vector)
        requires idxu < 7u8, idx1u == add(idxu, 1u8), (acc >> idxu) == 0u16,
            next_acc == if bit { acc | (1u16 << idxu) } else { acc };
    vlc_raw_read_bits_props(r.1, (buf_bits - 1) as nat);
    vlc_raw_peek_matches_buf_aux(
        r.1, (rem_peek - 1) as nat, index + 1, next_acc, (buf_bits - 1) as nat, next_buf, remaining,
    );
    let rpu = rem_peek as u8;
    let rpm1 = (rem_peek - 1) as u8;
    let mrp = low_mask_u64(rpu);
    let mrpm1 = low_mask_u64(rpm1);
    assert(
        (next_acc | (((next_buf & mrpm1) as u16) << idx1u))
            == (acc | (((buf & mrp) as u16) << idxu))
    ) by (bit_vector)
        requires
            1u8 <= rpu <= 7u8,
            rpm1 == sub(rpu, 1u8),
            idxu < 7u8,
            idx1u == add(idxu, 1u8),
            (acc >> idxu) == 0u16,
            next_buf == (buf >> 1u64),
            bit == ((buf & 1u64) != 0u64),
            next_acc == if bit { acc | (1u16 << idxu) } else { acc },
            mrp == u64::MAX >> sub(64u64, rpu as u64),
            mrpm1 == if rpm1 == 0u8 { 0u64 } else { u64::MAX >> sub(64u64, rpm1 as u64) };
}

#[verifier::spinoff_prover]
pub proof fn vlc_buf_peek_matches_raw_peek(
    copy: HtReverseVlcState,
    buf_bits: u8,
    buf: u64,
    remaining: usize,
)
    requires
        copy.input.len() <= 4079,
        copy.has_byte ==> copy.current_byte < copy.input.len(),
        buf_bits <= 64,
        buf_bits < 64 ==> (buf >> (buf_bits as u64)) == 0u64,
        buf_bits >= 7 || remaining == 0,
        vlc_raw_read_bits(copy, buf_bits as nat).0 == Ok::<u64, crate::DecodeError>(buf),
        vlc_at_boundary(vlc_raw_read_bits(copy, buf_bits as nat).1, remaining),
    ensures
        raw_peek_run(copy, 7, 0, 0) == (buf & 0x7fu64) as u16,
{
    assert((0u16 >> 0u8) == 0u16) by (bit_vector);
    vlc_raw_peek_matches_buf_aux(copy, 7, 0, 0, buf_bits as nat, buf, remaining);
    let m7 = low_mask_u64(7u8);
    assert((0u16 | (((buf & m7) as u16) << 0u8)) == (buf & 0x7fu64) as u16) by (bit_vector)
        requires m7 == u64::MAX >> 57u64;
}

#[verifier::spinoff_prover]
pub proof fn raw_advance_vlc_from_read_bits(s: HtCleanupReaderState, n: nat)
    requires
        raw_readers_wf(s),
        vlc_last_byte_inv(s),
        n <= 64,
        s.work_units + n <= s.maximum_work_units,
        vlc_raw_read_bits(s.vlc, n).0.is_ok(),
    ensures
        ({
            let adv = raw_advance_vlc(s, n);
            let rd = vlc_raw_read_bits(s.vlc, n);
            adv.0 == Ok::<(), crate::DecodeError>(())
                && adv == (Ok::<(), crate::DecodeError>(()), adv.1)
                && adv.1.vlc == rd.1
                && adv.1.mel == s.mel
                && adv.1.mel_last_byte == s.mel_last_byte
                && adv.1.terminal_byte == s.terminal_byte
                && adv.1.mel_state == s.mel_state
                && adv.1.mel_zero_events == s.mel_zero_events
                && adv.1.mel_terminating_one == s.mel_terminating_one
                && adv.1.mel_events == s.mel_events
                && adv.1.maximum_work_units == s.maximum_work_units
                && adv.1.work_units == s.work_units + n
                && raw_readers_wf(adv.1)
                && vlc_last_byte_inv(adv.1)
        }),
    decreases n,
{
    if n > 0 {
        let step = raw_reader_read_vlc(s);
        assert(step.0.is_ok());
        vlc_last_byte_inv_read_1(s);
        raw_advance_vlc_from_read_bits(step.1, (n - 1) as nat);
    }
}

#[verifier::spinoff_prover]
pub proof fn raw_uvlc_prefix_from_bits(s: HtCleanupReaderState, buf: u64, n: u8)
    requires
        raw_readers_wf(s),
        vlc_last_byte_inv(s),
        n <= 64,
        vlc_raw_read_bits(s.vlc, n as nat).0 == Ok::<u64, crate::DecodeError>(buf),
        ({
            let (_, _, plen) = uvlc_prefix_spec((buf & 0xffu64) as u8);
            plen <= n && s.work_units + plen <= s.maximum_work_units
        }),
    ensures
        ({
            let (base, slen, plen) = uvlc_prefix_spec((buf & 0xffu64) as u8);
            raw_uvlc_prefix(s) == (Ok::<(u8, u8, u8), crate::DecodeError>((base, slen, plen)), raw_advance_vlc(s, plen as nat).1)
        }),
{
    reveal_with_fuel(raw_advance_vlc, 4);
    let x = (buf & 0xffu64) as u8;
    let (base, slen, plen) = uvlc_prefix_spec(x);
    vlc_raw_read_bits_1(s.vlc, buf, n as nat);
    let r1 = raw_reader_read_vlc(s);
    let b0 = r1.0.get_Ok_0();
    assert(b0 == ((x & 1u8) != 0u8)) by (bit_vector)
        requires x == (buf & 0xffu64) as u8, b0 == ((buf & 1u64) != 0u64);
    if b0 {
        assert(plen == 1u8 && base == 1u8 && slen == 0u8);
        assert(raw_advance_vlc(s, 1).1 == r1.1);
        return;
    }
    vlc_last_byte_inv_read_1(s);
    vlc_raw_read_bits_1(r1.1.vlc, buf >> 1u64, (n - 1) as nat);
    let r2 = raw_reader_read_vlc(r1.1);
    let b1 = r2.0.get_Ok_0();
    assert(b1 == ((x & 2u8) != 0u8)) by (bit_vector)
        requires x == (buf & 0xffu64) as u8, b1 == (((buf >> 1u64) & 1u64) != 0u64);
    if b1 {
        assert(plen == 2u8 && base == 2u8 && slen == 0u8);
        assert(raw_advance_vlc(s, 2).1 == r2.1);
        return;
    }
    vlc_last_byte_inv_read_1(r1.1);
    vlc_raw_read_bits_1(r2.1.vlc, (buf >> 1u64) >> 1u64, (n - 2) as nat);
    let r3 = raw_reader_read_vlc(r2.1);
    let b2 = r3.0.get_Ok_0();
    assert(b2 == ((x & 4u8) != 0u8)) by (bit_vector)
        requires x == (buf & 0xffu64) as u8, b2 == ((((buf >> 1u64) >> 1u64) & 1u64) != 0u64);
    assert(plen == 3u8);
    assert(raw_advance_vlc(r1.1, 2).1 == r3.1);
    assert(raw_advance_vlc(s, 3).1 == r3.1);
}

#[verifier::spinoff_prover]
pub proof fn raw_uvlc_suffix_from_bits(
    s: HtCleanupReaderState,
    buf: u64,
    n: u8,
    slen: u8,
    index: u8,
    acc: u8,
)
    requires
        raw_readers_wf(s),
        vlc_last_byte_inv(s),
        n <= 64,
        slen <= n,
        index as nat + slen as nat <= 8,
        (acc >> index) == 0u8,
        s.work_units + slen <= s.maximum_work_units,
        vlc_raw_read_bits(s.vlc, n as nat).0 == Ok::<u64, crate::DecodeError>(buf),
    ensures
        ({
            let field = (buf & low_mask_u64(slen)) as u8;
            raw_uvlc_suffix_run(s, slen as nat, index as nat, acc)
                == (Ok::<u8, crate::DecodeError>(acc | (field << index)), raw_advance_vlc(s, slen as nat).1)
        }),
    decreases slen,
{
    reveal_with_fuel(raw_advance_vlc, 2);
    if slen == 0 {
        assert(((buf & 0u64) as u8) == 0u8 && (acc | (0u8 << index)) == acc) by (bit_vector)
            requires index <= 8u8;
        return;
    }
    vlc_raw_read_bits_1(s.vlc, buf, n as nat);
    let r1 = raw_reader_read_vlc(s);
    assert(r1.0.is_ok());
    let bit = r1.0.get_Ok_0();
    let next_acc = if bit { acc | (1u8 << index) } else { acc };
    let idx1 = (index + 1) as u8;
    assert((next_acc >> idx1) == 0u8) by (bit_vector)
        requires index < 8u8, idx1 == add(index, 1u8), (acc >> index) == 0u8,
            next_acc == if bit { acc | (1u8 << index) } else { acc };
    vlc_last_byte_inv_read_1(s);
    raw_uvlc_suffix_from_bits(r1.1, buf >> 1u64, (n - 1) as u8, (slen - 1) as u8, idx1, next_acc);
    let sm1 = (slen - 1) as u8;
    let m_s = low_mask_u64(slen);
    let m_sm1 = low_mask_u64(sm1);
    let f0 = (buf & m_s) as u8;
    let f1 = ((buf >> 1u64) & m_sm1) as u8;
    assert((next_acc | (f1 << idx1)) == (acc | (f0 << index))) by (bit_vector)
        requires
            1u8 <= slen <= 8u8,
            sm1 == sub(slen, 1u8),
            index < 8u8,
            idx1 == add(index, 1u8),
            add(index, slen) <= 8u8,
            (acc >> index) == 0u8,
            bit == ((buf & 1u64) != 0u64),
            next_acc == if bit { acc | (1u8 << index) } else { acc },
            m_s == u64::MAX >> sub(64u64, slen as u64),
            m_sm1 == if sm1 == 0u8 { 0u64 } else { u64::MAX >> sub(64u64, sm1 as u64) },
            f0 == (buf & m_s) as u8,
            f1 == ((buf >> 1u64) & m_sm1) as u8;
    assert(raw_advance_vlc(s, slen as nat) == raw_advance_vlc(r1.1, (slen - 1) as nat));
    assert(raw_uvlc_suffix_run(s, slen as nat, index as nat, acc)
        == raw_uvlc_suffix_run(r1.1, (slen - 1) as nat, (index + 1) as nat, next_acc));
}

#[verifier::spinoff_prover]
pub proof fn raw_uvlc_single_from_lut(
    s: HtCleanupReaderState,
    buf: u64,
    n: u8,
    first: bool,
)
    requires
        raw_readers_wf(s),
        vlc_last_byte_inv(s),
        n <= 64,
        vlc_raw_read_bits(s.vlc, n as nat).0 == Ok::<u64, crate::DecodeError>(buf),
        ({
            let e = uvlc_single_entry((buf & 0xffu64) as u8);
            let total = (e >> 8u16) as u8;
            total <= n && s.work_units + total <= s.maximum_work_units
        }),
    ensures
        ({
            let e = uvlc_single_entry((buf & 0xffu64) as u8);
            let val = (e & 0xffu16) as u8;
            let total = (e >> 8u16) as u8;
            let out: [u8; 2] = if first { [(val + 1) as u8, 1u8] } else { [1u8, (val + 1) as u8] };
            raw_uvlc_single(s, first) == (Ok::<[u8; 2], crate::DecodeError>(out), raw_advance_vlc(s, total as nat).1)
        }),
{
    let x = (buf & 0xffu64) as u8;
    let (base, slen, plen) = uvlc_prefix_spec(x);
    let suf_u8: u8 = if slen == 0u8 { 0u8 } else if slen == 1u8 { (x >> plen) & 1u8 } else { (x >> plen) & 31u8 };
    let e = uvlc_single_entry(x);
    let val = (e & 0xffu16) as u8;
    let total = (e >> 8u16) as u8;
    assert(suf_u8 <= 31u8) by (bit_vector)
        requires suf_u8 == if slen == 0u8 { 0u8 } else if slen == 1u8 { (x >> plen) & 1u8 } else { (x >> plen) & 31u8 };
    assert(total == plen + slen && val == base + suf_u8) by (bit_vector)
        requires
            suf_u8 <= 31u8,
            (plen == 1u8 && base == 1u8 && slen == 0u8)
                || (plen == 2u8 && base == 2u8 && slen == 0u8)
                || (plen == 3u8 && base == 3u8 && slen == 1u8)
                || (plen == 3u8 && base == 5u8 && slen == 5u8),
            e == (add(base as u16, suf_u8 as u16) | (add(plen as u16, slen as u16) << 8u16)),
            val == (e & 0xffu16) as u8,
            total == (e >> 8u16) as u8;
    vlc_raw_read_bits_split(s.vlc, plen as nat, (n - plen) as nat);
    raw_uvlc_prefix_from_bits(s, buf, n);
    let s1 = raw_advance_vlc(s, plen as nat).1;
    raw_advance_vlc_from_read_bits(s, plen as nat);
    assert((0u8 >> 0u8) == 0u8) by (bit_vector);
    raw_uvlc_suffix_from_bits(s1, buf >> (plen as u64), (n - plen) as u8, slen, 0, 0);
    let suf_bits = ((buf >> (plen as u64)) & low_mask_u64(slen)) as u8;
    assert((0u8 | (suf_bits << 0u8)) == if slen == 0u8 { 0u8 } else if slen == 1u8 { (x >> plen) & 1u8 } else { (x >> plen) & 31u8 }) by (bit_vector)
        requires
            x == (buf & 0xffu64) as u8,
            (plen == 1u8 && slen == 0u8) || (plen == 2u8 && slen == 0u8)
                || (plen == 3u8 && slen == 1u8) || (plen == 3u8 && slen == 5u8),
            suf_bits == ((buf >> (plen as u64)) & if slen == 0u8 { 0u64 } else { u64::MAX >> sub(64u64, slen as u64) }) as u8;
    raw_advance_vlc_concat(s, plen as nat, slen as nat);
}

pub proof fn raw_advance_vlc_concat(s: HtCleanupReaderState, a: nat, b: nat)
    requires
        raw_advance_vlc(s, a).0.is_ok(),
    ensures
        raw_advance_vlc(s, a + b) == raw_advance_vlc(raw_advance_vlc(s, a).1, b),
    decreases a,
{
    if a > 0 {
        let r = raw_reader_read_vlc(s);
        raw_advance_vlc_concat(r.1, (a - 1) as nat, b);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
#[verifier::rlimit(120)]
pub proof fn raw_uvlc_pair_from_lut(
    s: HtCleanupReaderState,
    buf: u64,
    n: u8,
    bias: u8,
)
    requires
        raw_readers_wf(s),
        vlc_last_byte_inv(s),
        n <= 64,
        bias == 1u8 || bias == 3u8,
        vlc_raw_read_bits(s.vlc, n as nat).0 == Ok::<u64, crate::DecodeError>(buf),
        ({
            let e = uvlc_pair_entry((buf & 0x3fu64) as u8);
            let total = ((e >> 20u32) & 0x1fu32) as u8;
            total <= n && s.work_units + total <= s.maximum_work_units
        }),
    ensures
        ({
            let e = uvlc_pair_entry((buf & 0x3fu64) as u8);
            let psum = (e & 0x0fu32) as u8;
            let b0 = ((e >> 4u32) & 0x0fu32) as u8;
            let s0 = ((e >> 8u32) & 0x0fu32) as u8;
            let b1 = ((e >> 12u32) & 0x0fu32) as u8;
            let s1 = ((e >> 16u32) & 0x0fu32) as u8;
            let total = ((e >> 20u32) & 0x1fu32) as u8;
            let suf0 = ((buf >> (psum as u64)) & (((1u64 << (s0 as u64)) - 1u64) as u64)) as u8;
            let suf1 = ((buf >> ((psum + s0) as u64)) & (((1u64 << (s1 as u64)) - 1u64) as u64)) as u8;
            let u0 = (b0 + suf0 + bias) as u8;
            let u1 = (b1 + suf1 + bias) as u8;
            let p1 = raw_uvlc_prefix(s);
            p1.0 == Ok::<(u8, u8, u8), crate::DecodeError>(uvlc_prefix_spec((buf & 0x3fu64) as u8))
                && raw_uvlc_pair_after_first(p1.1, p1.0.get_Ok_0(), bias)
                    == (Ok::<[u8; 2], crate::DecodeError>([u0, u1]), raw_advance_vlc(s, total as nat).1)
        }),
{
    let x = (buf & 0x3fu64) as u8;
    let x8 = (buf & 0xffu64) as u8;
    let (b0, s0, p0) = uvlc_prefix_spec(x);
    let (b1, s1, p1) = uvlc_prefix_spec(x >> p0);
    let e = uvlc_pair_entry(x);
    let psum = (e & 0x0fu32) as u8;
    let eb0 = ((e >> 4u32) & 0x0fu32) as u8;
    let es0 = ((e >> 8u32) & 0x0fu32) as u8;
    let eb1 = ((e >> 12u32) & 0x0fu32) as u8;
    let es1 = ((e >> 16u32) & 0x0fu32) as u8;
    let total = ((e >> 20u32) & 0x1fu32) as u8;
    assert(
        psum == p0 + p1 && eb0 == b0 && es0 == s0 && eb1 == b1 && es1 == s1 && total == p0 + p1 + s0 + s1
            && (x & 1u8) == (x8 & 1u8) && (x & 2u8) == (x8 & 2u8) && (x & 4u8) == (x8 & 4u8)
            && ((x >> p0) & 1u8) == ((((buf >> (p0 as u64)) & 0xffu64) as u8) & 1u8)
            && ((x >> p0) & 2u8) == ((((buf >> (p0 as u64)) & 0xffu64) as u8) & 2u8)
            && ((x >> p0) & 4u8) == ((((buf >> (p0 as u64)) & 0xffu64) as u8) & 4u8)
    ) by (bit_vector)
        requires
            x == (buf & 0x3fu64) as u8,
            x8 == (buf & 0xffu64) as u8,
            (p0 == 1u8 && b0 == 1u8 && s0 == 0u8) || (p0 == 2u8 && b0 == 2u8 && s0 == 0u8)
                || (p0 == 3u8 && b0 == 3u8 && s0 == 1u8) || (p0 == 3u8 && b0 == 5u8 && s0 == 5u8),
            (p1 == 1u8 && b1 == 1u8 && s1 == 0u8) || (p1 == 2u8 && b1 == 2u8 && s1 == 0u8)
                || (p1 == 3u8 && b1 == 3u8 && s1 == 1u8) || (p1 == 3u8 && b1 == 5u8 && s1 == 5u8),
            e == (add(p0, p1) as u32)
                | ((b0 as u32) << 4u32) | ((s0 as u32) << 8u32)
                | ((b1 as u32) << 12u32) | ((s1 as u32) << 16u32)
                | ((add(add(p0, p1), add(s0, s1)) as u32) << 20u32),
            psum == (e & 0x0fu32) as u8,
            eb0 == ((e >> 4u32) & 0x0fu32) as u8,
            es0 == ((e >> 8u32) & 0x0fu32) as u8,
            eb1 == ((e >> 12u32) & 0x0fu32) as u8,
            es1 == ((e >> 16u32) & 0x0fu32) as u8,
            total == ((e >> 20u32) & 0x1fu32) as u8;
    assert(uvlc_prefix_spec(x8) == (b0, s0, p0));
    vlc_raw_read_bits_split(s.vlc, p0 as nat, (n - p0) as nat);
    raw_uvlc_prefix_from_bits(s, buf, n);
    let st1 = raw_advance_vlc(s, p0 as nat).1;
    raw_advance_vlc_from_read_bits(s, p0 as nat);
    let buf1 = buf >> (p0 as u64);
    assert(uvlc_prefix_spec((buf1 & 0xffu64) as u8) == (b1, s1, p1));
    vlc_raw_read_bits_split(st1.vlc, p1 as nat, (n - p0 - p1) as nat);
    raw_uvlc_prefix_from_bits(st1, buf1, (n - p0) as u8);
    let st2 = raw_advance_vlc(st1, p1 as nat).1;
    raw_advance_vlc_from_read_bits(st1, p1 as nat);
    let buf2 = buf1 >> (p1 as u64);
    assert((0u8 >> 0u8) == 0u8) by (bit_vector);
    vlc_raw_read_bits_split(st2.vlc, s0 as nat, (n - psum - s0) as nat);
    raw_uvlc_suffix_from_bits(st2, buf2, (n - psum) as u8, s0, 0, 0);
    let st3 = raw_advance_vlc(st2, s0 as nat).1;
    raw_advance_vlc_from_read_bits(st2, s0 as nat);
    let buf3 = buf2 >> (s0 as u64);
    raw_uvlc_suffix_from_bits(st3, buf3, (n - psum - s0) as u8, s1, 0, 0);
    raw_advance_vlc_concat(s, p0 as nat, p1 as nat);
    raw_advance_vlc_concat(s, psum as nat, s0 as nat);
    raw_advance_vlc_concat(s, (psum + s0) as nat, s1 as nat);
    let f0 = (buf2 & low_mask_u64(s0)) as u8;
    let f1 = (buf3 & low_mask_u64(s1)) as u8;
    let suf0 = ((buf >> (psum as u64)) & (((1u64 << (s0 as u64)) - 1u64) as u64)) as u8;
    let suf1 = ((buf >> ((psum + s0) as u64)) & (((1u64 << (s1 as u64)) - 1u64) as u64)) as u8;
    assert((0u8 | (f0 << 0u8)) == suf0 && (0u8 | (f1 << 0u8)) == suf1 && suf0 < 32u8 && suf1 < 32u8) by (bit_vector)
        requires
            1u8 <= p0 <= 3u8, 1u8 <= p1 <= 3u8, psum == add(p0, p1),
            (s0 == 0u8 || s0 == 1u8 || s0 == 5u8),
            (s1 == 0u8 || s1 == 1u8 || s1 == 5u8),
            buf1 == (buf >> (p0 as u64)),
            buf2 == (buf1 >> (p1 as u64)),
            buf3 == (buf2 >> (s0 as u64)),
            f0 == (buf2 & if s0 == 0u8 { 0u64 } else { u64::MAX >> sub(64u64, s0 as u64) }) as u8,
            f1 == (buf3 & if s1 == 0u8 { 0u64 } else { u64::MAX >> sub(64u64, s1 as u64) }) as u8,
            suf0 == ((buf >> (psum as u64)) & sub(1u64 << (s0 as u64), 1u64)) as u8,
            suf1 == ((buf >> (add(psum, s0) as u64)) & sub(1u64 << (s1 as u64), 1u64)) as u8;
}

#[verifier::spinoff_prover]
pub proof fn raw_uvlc_initial_m3_p3_from_bits(
    s: HtCleanupReaderState,
    buf: u64,
    n: u8,
)
    requires
        raw_readers_wf(s),
        vlc_last_byte_inv(s),
        n <= 64,
        (buf & 3u64) == 0u64,
        vlc_raw_read_bits(s.vlc, n as nat).0 == Ok::<u64, crate::DecodeError>(buf),
        ({
            let total: u8 = if (buf & 4u64) != 0u64 { 5u8 } else { 9u8 };
            total <= n && s.work_units + total <= s.maximum_work_units
        }),
    ensures
        ({
            let b2 = (buf & 4u64) != 0u64;
            let total: u8 = if b2 { 5u8 } else { 9u8 };
            let u1: u8 = (2u8 + ((buf >> 3u64) & 1u64) as u8) as u8;
            let u0: u8 = if b2 {
                (4u8 + ((buf >> 4u64) & 1u64) as u8) as u8
            } else {
                (6u8 + ((buf >> 4u64) & 0x1fu64) as u8) as u8
            };
            raw_uvlc_initial(s, 3u8)
                == (Ok::<[u8; 2], crate::DecodeError>([u0, u1]), raw_advance_vlc(s, total as nat).1)
        }),
{
    let b2 = (buf & 4u64) != 0u64;
    let x8 = (buf & 0xffu64) as u8;
    let slen: u8 = if b2 { 1u8 } else { 5u8 };
    let base: u8 = if b2 { 3u8 } else { 5u8 };
    assert((x8 & 1u8) == 0u8 && (x8 & 2u8) == 0u8 && ((x8 & 4u8) != 0u8) == b2) by (bit_vector)
        requires x8 == (buf & 0xffu64) as u8, (buf & 3u64) == 0u64, b2 == ((buf & 4u64) != 0u64);
    vlc_raw_read_bits_split(s.vlc, 3, (n - 3) as nat);
    raw_uvlc_prefix_from_bits(s, buf, n);
    let st1 = raw_advance_vlc(s, 3).1;
    raw_advance_vlc_from_read_bits(s, 3);
    let buf1 = buf >> 3u64;
    vlc_raw_read_bits_1(st1.vlc, buf1, (n - 3) as nat);
    let rb = raw_reader_read_vlc(st1);
    let bit3 = rb.0.get_Ok_0();
    assert(bit3 == (((buf >> 3u64) & 1u64) != 0u64)) by (bit_vector)
        requires buf1 == (buf >> 3u64), bit3 == ((buf1 & 1u64) != 0u64);
    vlc_last_byte_inv_read_1(st1);
    let buf2 = buf1 >> 1u64;
    assert((0u8 >> 0u8) == 0u8) by (bit_vector);
    raw_uvlc_suffix_from_bits(rb.1, buf2, (n - 4) as u8, slen, 0, 0);
    reveal_with_fuel(raw_advance_vlc, 2);
    assert(raw_advance_vlc(st1, 1) == (Ok::<(), crate::DecodeError>(()), rb.1));
    raw_advance_vlc_concat(s, 3, 1);
    assert(raw_advance_vlc(s, 4) == (Ok::<(), crate::DecodeError>(()), rb.1));
    raw_advance_vlc_concat(s, 4, slen as nat);
    let f = (buf2 & low_mask_u64(slen)) as u8;
    let suf = if b2 { ((buf >> 4u64) & 1u64) as u8 } else { ((buf >> 4u64) & 0x1fu64) as u8 };
    let u1_val: u8 = (2u8 + ((buf >> 3u64) & 1u64) as u8) as u8;
    assert(u1_val == if bit3 { 3u8 } else { 2u8 }) by (bit_vector)
        requires bit3 == (((buf >> 3u64) & 1u64) != 0u64),
            u1_val == add(2u8, ((buf >> 3u64) & 1u64) as u8);
    assert((0u8 | (f << 0u8)) == suf && suf < 32u8) by (bit_vector)
        requires
            buf1 == (buf >> 3u64), buf2 == (buf1 >> 1u64),
            slen == if b2 { 1u8 } else { 5u8 },
            f == (buf2 & (u64::MAX >> sub(64u64, slen as u64))) as u8,
            suf == if b2 { ((buf >> 4u64) & 1u64) as u8 } else { ((buf >> 4u64) & 0x1fu64) as u8 };
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_raw_metadata_words_combine(
    r0: HtCleanupReaderState,
    r1: HtCleanupReaderState,
    r2: HtCleanupReaderState,
    cur0: Seq<u8>,
    cur1: Seq<u8>,
    cur2: Seq<u8>,
    left0: u8,
    left1: u8,
    left2: u8,
    previous: Seq<u8>,
    pair: nat,
    initial: bool,
    w0: u16,
    ctx0: u8,
    sig0: u8,
    w1: u16,
    ctx1: u8,
    sig1: u8,
)
    requires
        pair < previous.len(),
        ctx0 == ht_metadata_context(previous, left0, pair, initial),
        raw_quad_word(r0, crate::tier1::ht_vlc_table_view(initial), ctx0)
            == (Ok::<u16, crate::DecodeError>(w0), r1),
        sig0 == ((w0 >> 4u16) & 0x0fu16) as u8,
        cur1 == cur0.update(pair as int, sig0),
        left1 == ht_metadata_left(sig0, initial),
        pair + 1 < previous.len() ==> (
            ctx1 == ht_metadata_context(previous, left1, pair + 1, initial)
                && raw_quad_word(r1, crate::tier1::ht_vlc_table_view(initial), ctx1)
                    == (Ok::<u16, crate::DecodeError>(w1), r2)
                && sig1 == ((w1 >> 4u16) & 0x0fu16) as u8
                && cur2 == cur1.update((pair + 1) as int, sig1)
                && left2 == ht_metadata_left(sig1, initial)
        ),
        pair + 1 >= previous.len() ==> (
            w1 == 0u16 && ctx1 == 0u8 && r2 == r1 && cur2 == cur1 && left2 == left1
        ),
    ensures
        raw_metadata_words(r0, cur0, left0, previous, pair, initial)
            == (
                Ok::<(Seq<u16>, Seq<u8>), crate::DecodeError>((seq![w0, w1], seq![ctx0, ctx1])),
                r2,
                cur2,
                left2,
            ),
{
    reveal_with_fuel(raw_metadata_words_run, 3);
    let init_w = Seq::new(2, |i: int| 0u16);
    let init_c = Seq::new(2, |i: int| 0u8);
    assert(init_w.update(0, w0).update(1, w1) =~= seq![w0, w1]);
    assert(init_w.update(0, w0) =~= seq![w0, 0u16]);
    assert(init_c.update(0, ctx0).update(1, ctx1) =~= seq![ctx0, ctx1]);
    assert(init_c.update(0, ctx0) =~= seq![ctx0, 0u8]);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_raw_metadata_pair_combine(
    pair_in: HtMetadataPairState,
    previous: Seq<u8>,
    pair: nat,
    row: nat,
    width: u16,
    height: u16,
    maximum_u: u8,
    initial: bool,
    w0: u16,
    ctx0: u8,
    sig0: u8,
    w1: u16,
    ctx1: u8,
    sig1: u8,
    u_vals: [u8; 2],
    cur_after: Seq<u8>,
    left_after: u8,
    r_after_words: HtCleanupReaderState,
    r_after_u: HtCleanupReaderState,
    r_after_e0: HtCleanupReaderState,
    quads_after_e0: Seq<crate::tier1::HtQuadMetadata>,
    sig_after_e0: u16,
    r_final: HtCleanupReaderState,
    quads_final: Seq<crate::tier1::HtQuadMetadata>,
    sig_final: u16,
)
    requires
        pair < cur_after.len(),
        cur_after[pair as int] == sig0,
        pair + 1 < cur_after.len() ==> cur_after[(pair + 1) as int] == sig1,
        raw_metadata_words(pair_in.readers, pair_in.current, pair_in.left, previous, pair, initial)
            == (
                Ok::<(Seq<u16>, Seq<u8>), crate::DecodeError>((seq![w0, w1], seq![ctx0, ctx1])),
                r_after_words,
                cur_after,
                left_after,
            ),
        raw_metadata_u_values(r_after_words, seq![w0, w1], initial)
            == (Ok::<[u8; 2], crate::DecodeError>(u_vals), r_after_u),
        ht_metadata_emit(
            r_after_u,
            pair_in.quads,
            pair_in.significant,
            HtMetadataQuadInput {
                index: pair as usize, row: row as usize, width, height, maximum_u,
                word: w0, context: ctx0, significance: sig0, u_value: u_vals[0], initial,
            },
        ) == (Ok::<(), crate::DecodeError>(()), r_after_e0, quads_after_e0, sig_after_e0),
        pair + 1 < cur_after.len() ==> ht_metadata_emit(
            r_after_e0,
            quads_after_e0,
            sig_after_e0,
            HtMetadataQuadInput {
                index: (pair + 1) as usize, row: row as usize, width, height, maximum_u,
                word: w1, context: ctx1, significance: sig1, u_value: u_vals[1], initial,
            },
        ) == (Ok::<(), crate::DecodeError>(()), r_final, quads_final, sig_final),
        pair + 1 >= cur_after.len() ==> (
            r_final == r_after_e0 && quads_final == quads_after_e0 && sig_final == sig_after_e0
        ),
    ensures
        raw_metadata_pair(pair_in, previous, pair, row, width, height, maximum_u, initial)
            == (
                Ok::<(), crate::DecodeError>(()),
                HtMetadataPairState {
                    readers: r_final,
                    quads: quads_final,
                    current: cur_after,
                    significant: sig_final,
                    left: left_after,
                },
            ),
{
    reveal_with_fuel(ht_metadata_emits_run, 3);
    assert(seq![w0, w1][0] == w0 && seq![w0, w1][1] == w1);
    assert(seq![ctx0, ctx1][0] == ctx0 && seq![ctx0, ctx1][1] == ctx1);
}

// ============================================================================
// Direct-to-i32-Mallat-plane HT cleanup sample fusion lemmas
// ============================================================================

pub open spec fn ht_direct_max_mag(step: i64, reversible: bool) -> u64 {
    if reversible {
        134_217_728u64
    } else if step <= 0 {
        0xffff_ffffu64
    } else {
        let q = 134_217_729int / (step as int);
        if q == 0 {
            0u64
        } else {
            ((q - 1) / 2) as u64
        }
    }
}

pub open spec fn ht_direct_sample_i32(mag: u64, raw: u64, step: i64, reversible: bool) -> i32 {
    let abs_val: i32 = if reversible {
        mag as i32
    } else {
        ((((2i64 * (mag as i64) + 1i64) * step) as i64) >> 1i64) as i32
    };
    if (raw & 1u64) != 0u64 { (-abs_val) as i32 } else { abs_val }
}

pub(crate) open spec fn ht_direct_cell_matches(
    v: i32,
    coeff: Tier1RawCoefficient,
    step: i64,
    reversible: bool,
) -> bool {
    let mv = part2_narrow_magnitude(coeff);
    mv.is_some()
        && mv.get_Some_0() <= part2_fused_maximum(step, reversible)
        && (v as i64) == part2_fused_sample(coeff, 0u8, step, reversible)
}

#[verifier::spinoff_prover]
pub(crate) proof fn ht_direct_empty_matches_fused(step: i64, reversible: bool)
    requires
        step >= 0,
        reversible ==> step == 1,
    ensures ({
        let w = 0x0000_003f_0000_0000u64;
        let c = compact_coefficient(w);
        c == tier1_empty_coefficient()
            && part2_narrow_magnitude(c) == Some(0u64)
            && part1_maxshift_restore(0u64, 0u8) == 0u64
            && 0u64 <= part2_fused_maximum(step, reversible)
            && part2_fused_sample(c, 0u8, step, reversible) == 0i64
    }),
{
    let w = 0x0000_003f_0000_0000u64;
    assert(
        (w & 0xffff_ffffu64) == 0u64
            && ((w >> 32u64) & 63u64) == 63u64
            && (w & (1u64 << 38u64)) == 0u64
            && (w & (1u64 << 39u64)) == 0u64
            && (w & (1u64 << 40u64)) == 0u64
    ) by (bit_vector)
        requires w == 0x0000_003f_0000_0000u64;
    assert(compact_coefficient(w).limbs =~= tier1_empty_coefficient().limbs);
    let c = compact_coefficient(w);
    assert(!c.significant);
    assert(part2_narrow_magnitude(c) == Some(0u64));
    assert((1u64 << 0u8) == 1u64) by (bit_vector);
    assert(part1_maxshift_restore(0u64, 0u8) == 0u64);
    if !reversible && step > 0 {
        vstd::arithmetic::div_mod::lemma_div_by_self(step as int);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(step as int, i64::MAX as int, step as int);
    }
    assert(0u64 <= part2_fused_maximum(step, reversible));
    assert(part2_fused_sample(c, 0u8, step, reversible) == 0i64);
}

#[verifier::spinoff_prover]
pub(crate) proof fn ht_direct_sample_matches_fused(mag: u64, raw: u64, step: i64, reversible: bool)
    requires
        step >= 0,
        reversible ==> step == 1,
        1 <= mag <= ht_direct_max_mag(step, reversible),
    ensures ({
        let w = mag | 0x0000_007f_0000_0000u64 | ((raw & 1u64) << 39u64);
        let c = compact_coefficient(w);
        let prod: int = (2 * (mag as int) + 1) * (step as int);
        let sample = ht_direct_sample_i32(mag, raw, step, reversible);
        mag <= 0xffff_ffffu64
            && mag <= i64::MAX as u64
            && (!reversible ==> (
                0 <= 2 * (mag as int) + 1 <= i64::MAX
                && 0 <= prod <= i64::MAX
                && 0 <= (prod as i64) >> 1i64 <= 67_108_864i64
            ))
            && part2_narrow_magnitude(c) == Some(mag)
            && part1_maxshift_restore(mag, 0u8) == mag
            && mag <= part2_fused_maximum(step, reversible)
            && (sample as i64) == part2_fused_sample(c, 0u8, step, reversible)
            && ((!reversible && step == 0) ==> sample == 0i32)
            && -(if reversible { 134_217_728i32 } else { 67_108_864i32 }) <= sample
            && sample <= (if reversible { 134_217_728i32 } else { 67_108_864i32 })
    }),
{
    if !reversible && step > 0 {
        let q = 134_217_729int / (step as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(134_217_729int, step as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(134_217_729int, step as int);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(134_217_729int, i64::MAX as int, step as int);
        assert(q * (step as int) == (step as int) * q) by (nonlinear_arith);
        assert(q <= 134_217_729int) by (nonlinear_arith)
            requires step >= 1, q >= 0, q * (step as int) <= 134_217_729int;
        assert(q >= 3) by (nonlinear_arith)
            requires 1 <= mag, q != 0, mag as int <= (q - 1) / 2;
        assert(2 * (mag as int) + 1 <= q) by (nonlinear_arith)
            requires mag as int <= (q - 1) / 2;
        assert((2 * (mag as int) + 1) * (step as int) <= q * (step as int)) by (nonlinear_arith)
            requires 2 * (mag as int) + 1 <= q, step >= 1;
        assert(mag <= 67_108_864u64) by (nonlinear_arith)
            requires 2 * (mag as int) + 1 <= q, q <= 134_217_729int;
        let q_max = (i64::MAX as int) / (step as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i64::MAX as int, step as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(i64::MAX as int, step as int);
        assert(q_max * (step as int) == (step as int) * q_max) by (nonlinear_arith);
        assert(3 <= q_max && q_max <= i64::MAX as int) by (nonlinear_arith)
            requires step >= 1, q >= 3, q <= q_max, q_max * (step as int) <= i64::MAX as int;
        assert(mag as int <= (q_max - 1) / 2 && 0 <= (q_max - 1) / 2 <= i64::MAX as int) by (nonlinear_arith)
            requires 1 <= mag, mag as int <= (q - 1) / 2, 3 <= q, q <= q_max, q_max <= i64::MAX as int;
        assert(part2_fused_maximum(step, false) == ((q_max - 1) / 2) as u64);
        assert(mag <= part2_fused_maximum(step, false));
    }

    let neg = (raw & 1u64) != 0u64;
    let w = mag | 0x0000_007f_0000_0000u64 | ((raw & 1u64) << 39u64);
    assert(
        (w & 0xffff_ffffu64) == mag
            && ((w >> 32u64) & 63u64) == 63u64
            && (w & (1u64 << 38u64)) != 0u64
            && ((w & (1u64 << 39u64)) != 0u64) == neg
            && (w & (1u64 << 40u64)) == 0u64
            && (mag >> 0u8) == mag
            && (1u64 << 0u8) == 1u64
    ) by (bit_vector)
        requires
            mag <= 0xffff_ffffu64,
            neg == ((raw & 1u64) != 0u64),
            w == (mag | 0x0000_007f_0000_0000u64 | ((raw & 1u64) << 39u64));
    let c = compact_coefficient(w);
    assert(c.significant && c.negative == neg && c.legacy_bitplane.is_none());
    assert(c.limbs.len() == 6 && c.limbs[0] == mag);
    assert forall|i: int| 1 <= i < 6 implies #[trigger] c.limbs[i] == 0u64 by {}
    assert(part2_narrow_magnitude(c) == Some(mag));
    assert(part1_maxshift_restore(mag, 0u8) == mag);

    if reversible {
        assert(mag <= 134_217_728u64);
        let abs_val = mag as i32;
        let sample = if neg { (-abs_val) as i32 } else { abs_val };
        assert((sample as i64) == (if neg { -(mag as int) } else { mag as int }) as i64);
        assert(part2_fused_sample(c, 0u8, step, true) == (sample as i64));
    } else if step == 0 {
        let prod_i64: i64 = ((2i64 * (mag as i64) + 1i64) * 0i64) as i64;
        assert(prod_i64 == 0i64);
        assert((0i64 >> 1i64) == 0i64) by (bit_vector);
        assert(ht_direct_sample_i32(mag, raw, 0i64, false) == 0i32);
        assert((2 * (mag as int) + 1) * 0int / 2 == 0int);
        assert(part2_fused_sample(c, 0u8, 0i64, false) == 0i64);
    } else {
        let prod_i64: i64 = ((2i64 * (mag as i64) + 1i64) * step) as i64;
        assert(0 <= prod_i64 <= 134_217_729i64);
        assert((prod_i64 >> 1i64) == prod_i64 / 2i64) by (bit_vector)
            requires 0i64 <= prod_i64 <= 134_217_729i64;
        let scaled_i64: i64 = prod_i64 >> 1i64;
        assert(0i64 <= scaled_i64 <= 67_108_864i64);
        let abs_val = scaled_i64 as i32;
        let sample = if neg { (-abs_val) as i32 } else { abs_val };
        assert((sample as i64) == (if neg { -(scaled_i64 as int) } else { scaled_i64 as int }) as i64);
        let signed_coeff: i64 = (if neg { -(mag as int) } else { mag as int }) as i64;
        assert(signed_coeff != 0i64);
        assert((if signed_coeff < 0 { -(signed_coeff as int) } else { signed_coeff as int }) == mag as int);
        assert(part2_fused_sample(c, 0u8, step, false) == (sample as i64));
    }
}

} // verus!
