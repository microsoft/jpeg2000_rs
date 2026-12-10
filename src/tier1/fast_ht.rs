use super::MAX_HT_MAGSGN_BITS;
use super::ht_segments::parse_ht_block_segments;
use super::ht_vlc_tables::ht_vlc_lookup;
#[cfg(verus_keep_ghost)]
use super::ht_vlc_tables::{lemma_ht_vlc_initial_ok, lemma_ht_vlc_non_initial_ok};
use crate::ResourceLimits;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const HT_COMPACT_EMPTY: u64 = 0x0000_003f_0000_0000;
const HT_COMPACT_EMPTY_SIG: u64 = 0x0000_007f_0000_0000;

#[cfg_attr(verus_keep_ghost, verifier::verify)]
mod uvlc_tables {
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    /// Single-UVLC lookup table indexed by the next 8 reverse-VLC bits (LSB-first).
    /// Entry layout: low byte = `base + suffix` (1..=36), high byte = total bits consumed (1, 2, 4, 8).
    const UVLC_LUT: [u16; 256] = [
        0x0805, 0x0101, 0x0202, 0x0101, 0x0403, 0x0101, 0x0202, 0x0101, 0x0806, 0x0101, 0x0202,
        0x0101, 0x0404, 0x0101, 0x0202, 0x0101, 0x0807, 0x0101, 0x0202, 0x0101, 0x0403, 0x0101,
        0x0202, 0x0101, 0x0808, 0x0101, 0x0202, 0x0101, 0x0404, 0x0101, 0x0202, 0x0101, 0x0809,
        0x0101, 0x0202, 0x0101, 0x0403, 0x0101, 0x0202, 0x0101, 0x080a, 0x0101, 0x0202, 0x0101,
        0x0404, 0x0101, 0x0202, 0x0101, 0x080b, 0x0101, 0x0202, 0x0101, 0x0403, 0x0101, 0x0202,
        0x0101, 0x080c, 0x0101, 0x0202, 0x0101, 0x0404, 0x0101, 0x0202, 0x0101, 0x080d, 0x0101,
        0x0202, 0x0101, 0x0403, 0x0101, 0x0202, 0x0101, 0x080e, 0x0101, 0x0202, 0x0101, 0x0404,
        0x0101, 0x0202, 0x0101, 0x080f, 0x0101, 0x0202, 0x0101, 0x0403, 0x0101, 0x0202, 0x0101,
        0x0810, 0x0101, 0x0202, 0x0101, 0x0404, 0x0101, 0x0202, 0x0101, 0x0811, 0x0101, 0x0202,
        0x0101, 0x0403, 0x0101, 0x0202, 0x0101, 0x0812, 0x0101, 0x0202, 0x0101, 0x0404, 0x0101,
        0x0202, 0x0101, 0x0813, 0x0101, 0x0202, 0x0101, 0x0403, 0x0101, 0x0202, 0x0101, 0x0814,
        0x0101, 0x0202, 0x0101, 0x0404, 0x0101, 0x0202, 0x0101, 0x0815, 0x0101, 0x0202, 0x0101,
        0x0403, 0x0101, 0x0202, 0x0101, 0x0816, 0x0101, 0x0202, 0x0101, 0x0404, 0x0101, 0x0202,
        0x0101, 0x0817, 0x0101, 0x0202, 0x0101, 0x0403, 0x0101, 0x0202, 0x0101, 0x0818, 0x0101,
        0x0202, 0x0101, 0x0404, 0x0101, 0x0202, 0x0101, 0x0819, 0x0101, 0x0202, 0x0101, 0x0403,
        0x0101, 0x0202, 0x0101, 0x081a, 0x0101, 0x0202, 0x0101, 0x0404, 0x0101, 0x0202, 0x0101,
        0x081b, 0x0101, 0x0202, 0x0101, 0x0403, 0x0101, 0x0202, 0x0101, 0x081c, 0x0101, 0x0202,
        0x0101, 0x0404, 0x0101, 0x0202, 0x0101, 0x081d, 0x0101, 0x0202, 0x0101, 0x0403, 0x0101,
        0x0202, 0x0101, 0x081e, 0x0101, 0x0202, 0x0101, 0x0404, 0x0101, 0x0202, 0x0101, 0x081f,
        0x0101, 0x0202, 0x0101, 0x0403, 0x0101, 0x0202, 0x0101, 0x0820, 0x0101, 0x0202, 0x0101,
        0x0404, 0x0101, 0x0202, 0x0101, 0x0821, 0x0101, 0x0202, 0x0101, 0x0403, 0x0101, 0x0202,
        0x0101, 0x0822, 0x0101, 0x0202, 0x0101, 0x0404, 0x0101, 0x0202, 0x0101, 0x0823, 0x0101,
        0x0202, 0x0101, 0x0403, 0x0101, 0x0202, 0x0101, 0x0824, 0x0101, 0x0202, 0x0101, 0x0404,
        0x0101, 0x0202, 0x0101,
    ];

    /// Pair-UVLC prefix lookup table indexed by the next 6 reverse-VLC bits (LSB-first).
    /// Entry layout: bits 0..4 = p0+p1, 4..8 = b0, 8..12 = s0, 12..16 = b1, 16..20 = s1, 20..25 = total bits.
    const UVLC_PAIR_LUT: [u32; 64] = [
        0x01055556, 0x00955014, 0x00a55025, 0x00201012, 0x00c55136, 0x00302013, 0x00301023,
        0x00201012, 0x00901554, 0x00513014, 0x00402024, 0x00201012, 0x00501134, 0x00302013,
        0x00301023, 0x00201012, 0x00a02555, 0x00955014, 0x00613025, 0x00201012, 0x00602135,
        0x00302013, 0x00301023, 0x00201012, 0x00901554, 0x00513014, 0x00402024, 0x00201012,
        0x00501134, 0x00302013, 0x00301023, 0x00201012, 0x00c13556, 0x00955014, 0x00a55025,
        0x00201012, 0x00813136, 0x00302013, 0x00301023, 0x00201012, 0x00901554, 0x00513014,
        0x00402024, 0x00201012, 0x00501134, 0x00302013, 0x00301023, 0x00201012, 0x00a02555,
        0x00955014, 0x00613025, 0x00201012, 0x00602135, 0x00302013, 0x00301023, 0x00201012,
        0x00901554, 0x00513014, 0x00402024, 0x00201012, 0x00501134, 0x00302013, 0x00301023,
        0x00201012,
    ];

    #[cfg(verus_keep_ghost)]
    verus! {
        #[verifier::spinoff_prover]
        proof fn lemma_uvlc_single_lut_ok()
            ensures
                crate::specs::uvlc_single_lut_all_ok(UVLC_LUT@),
        {
            reveal(crate::specs::uvlc_single_lut_all_ok);
            assert(UVLC_LUT@.len() == 256);
            assert(crate::specs::uvlc_single_lut_ok_from(UVLC_LUT@, 0)) by (compute_only);
        }

        #[verifier::spinoff_prover]
        proof fn lemma_uvlc_pair_lut_ok()
            ensures
                crate::specs::uvlc_pair_lut_all_ok(UVLC_PAIR_LUT@),
        {
            reveal(crate::specs::uvlc_pair_lut_all_ok);
            assert(UVLC_PAIR_LUT@.len() == 64);
            assert(crate::specs::uvlc_pair_lut_ok_from(UVLC_PAIR_LUT@, 0)) by (compute_only);
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(result =>
            requires idx < 256,
            ensures result == crate::specs::uvlc_single_entry(idx as u8),
        )
    )]
    #[inline(always)]
    pub(super) fn lookup_single(idx: usize) -> u16 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_uvlc_single_lut_ok();
            crate::specs::uvlc_single_lut_all_lookup(UVLC_LUT@, idx as nat);
        }
        UVLC_LUT[idx]
    }

    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(result =>
            requires idx < 64,
            ensures result == crate::specs::uvlc_pair_entry(idx as u8),
        )
    )]
    #[inline(always)]
    pub(super) fn lookup_pair(idx: usize) -> u32 {
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_uvlc_pair_lut_ok();
            crate::specs::uvlc_pair_lut_all_lookup(UVLC_PAIR_LUT@, idx as nat);
        }
        UVLC_PAIR_LUT[idx]
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::spinoff_prover]
    proof fn fast_ht_empty_coeff()
        ensures
            crate::specs::compact_coefficient(HT_COMPACT_EMPTY) == crate::specs::tier1_empty_coefficient(),
    {
        let w = HT_COMPACT_EMPTY;
        assert(
            (w & 0xffff_ffffu64) == 0u64
                && ((w >> 32u64) & 63u64) == 63u64
                && (w & (1u64 << 38u64)) == 0u64
                && (w & (1u64 << 39u64)) == 0u64
                && (w & (1u64 << 40u64)) == 0u64
        ) by (bit_vector)
            requires w == 0x0000_003f_0000_0000u64;
        assert(crate::specs::compact_coefficient(w).limbs =~= crate::specs::tier1_empty_coefficient().limbs);
    }

    #[verifier::spinoff_prover]
    proof fn fast_ht_marked_coeff(mag: u64, raw: u64)
        requires
            mag <= 0xffff_ffffu64,
        ensures ({
            let neg = (raw & 1u64) != 0u64;
            let w = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1u64) << 39u64);
            crate::specs::compact_coefficient(w) == crate::specs::tier1_new_coefficient(
                crate::specs::tier1_value_limbs(mag as nat),
                neg,
                true,
                false,
            )
        }),
    {
        let neg = (raw & 1u64) != 0u64;
        let w = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1u64) << 39u64);
        assert(
            (w & 0xffff_ffffu64) == mag
                && ((w >> 32u64) & 63u64) == 63u64
                && (w & (1u64 << 38u64)) != 0u64
                && ((w & (1u64 << 39u64)) != 0u64) == neg
                && (w & (1u64 << 40u64)) == 0u64
        ) by (bit_vector)
            requires
                mag <= 0xffff_ffffu64,
                neg == ((raw & 1u64) != 0u64),
                w == (mag | 0x0000_007f_0000_0000u64 | ((raw & 1u64) << 39u64));
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 128);
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 192);
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 256);
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(64, 320);
        let vn = mag as nat;
        assert(vn / 1nat == vn && vn % 18446744073709551616nat == vn);
        assert(vn / vstd::arithmetic::power2::pow2(64) == 0) by (nonlinear_arith)
            requires vn < 18446744073709551616nat, vstd::arithmetic::power2::pow2(64) == 18446744073709551616nat;
        assert(vn / vstd::arithmetic::power2::pow2(128) == 0) by (nonlinear_arith)
            requires vn < vstd::arithmetic::power2::pow2(128), vstd::arithmetic::power2::pow2(128) > 0;
        assert(vn / vstd::arithmetic::power2::pow2(192) == 0) by (nonlinear_arith)
            requires vn < vstd::arithmetic::power2::pow2(192), vstd::arithmetic::power2::pow2(192) > 0;
        assert(vn / vstd::arithmetic::power2::pow2(256) == 0) by (nonlinear_arith)
            requires vn < vstd::arithmetic::power2::pow2(256), vstd::arithmetic::power2::pow2(256) > 0;
        assert(vn / vstd::arithmetic::power2::pow2(320) == 0) by (nonlinear_arith)
            requires vn < vstd::arithmetic::power2::pow2(320), vstd::arithmetic::power2::pow2(320) > 0;
        assert(crate::specs::compact_coefficient(w).limbs =~= crate::specs::tier1_value_limbs(vn));
    }

    pub(super) open spec fn mel_rem_bits(m: crate::specs::HtMelState) -> nat {
        let cur = if m.next_bit >= 0 && m.next_bit < 8 { (m.next_bit + 1) as nat } else { 0nat };
        let tail = if m.next_byte <= m.input.len() { ((m.input.len() - m.next_byte) * 8) as nat } else { 0nat };
        cur + tail
    }
}

// ============================================================================
// FastCleanupReaders: fused FastMel + 64-bit SWAR FastRevVlc
// ============================================================================

struct FastCleanupReaders<'a> {
    mel_input: &'a [u8],
    mel_next_byte: usize,
    mel_current_byte: usize,
    mel_value: u8,
    mel_next_bit: i8,
    mel_prev_ff: bool,
    mel_state: u8,
    mel_zero_events: u8,
    mel_term_one: bool,
    mel_last_byte: Option<u16>,

    vlc_input: &'a [u8],
    vlc_remaining: usize,
    vlc_buf: u64,
    vlc_bits: u8,
    vlc_later_gt_8f: bool,

    #[cfg(verus_keep_ghost)]
    ghost_state: Ghost<crate::specs::HtCleanupReaderState>,
    #[cfg(verus_keep_ghost)]
    ghost_ticks: Ghost<nat>,
    #[cfg(verus_keep_ghost)]
    ghost_quads: Ghost<Seq<super::HtQuadMetadata>>,
    #[cfg(verus_keep_ghost)]
    ghost_meta_prev: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)]
    ghost_significant: Ghost<u16>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> FastCleanupReaders<'a> {
        spec fn view_state(&self) -> crate::specs::HtCleanupReaderState {
            self.ghost_state@
        }

        #[verifier::opaque]
        spec fn wf(&self, cleanup_len: nat, count: nat) -> bool {
            let s = self.ghost_state@;
            2 <= self.vlc_input.len() <= 4079
                && self.vlc_input.len() <= cleanup_len
                && self.mel_input.len() == self.vlc_input.len() - 1
                && self.mel_input@ == s.mel.input
                && self.vlc_input@ == s.vlc.input
                && self.mel_next_byte == s.mel.next_byte
                && self.mel_current_byte == s.mel.current_byte
                && self.mel_value == s.mel.value
                && self.mel_next_bit == s.mel.next_bit
                && self.mel_prev_ff == s.mel.previous_was_ff
                && self.mel_state == s.mel_state
                && self.mel_zero_events == s.mel_zero_events
                && self.mel_term_one == s.mel_terminating_one
                && self.mel_last_byte == s.mel_last_byte
                && self.mel_state <= 12
                && self.mel_next_bit <= 7
                && self.vlc_remaining <= self.vlc_input.len() - 2
                && self.vlc_bits <= 64
                && (self.vlc_bits < 64 ==> (self.vlc_buf >> (self.vlc_bits as u64)) == 0u64)
                && self.vlc_later_gt_8f == if self.vlc_remaining == self.vlc_input.len() - 2 {
                    (self.vlc_input[self.vlc_remaining as int] | 0x0fu8) > 0x8fu8
                } else {
                    self.vlc_input[self.vlc_remaining as int] > 0x8fu8
                }
                && crate::specs::raw_readers_wf(s)
                && crate::specs::vlc_last_byte_inv(s)
                && s.mel.bits_read + mel_rem_bits(s.mel) <= s.mel.input.len() * 8
                && s.vlc.bits_read + self.vlc_bits == crate::specs::vlc_total_bits_from(s.vlc.input, self.vlc_remaining as nat)
                && s.work_units == s.mel.bits_read + s.vlc.bits_read + self.ghost_ticks@
                && s.mel.maximum_work_units == s.maximum_work_units
                && s.vlc.maximum_work_units == s.maximum_work_units
                && count * 40 + cleanup_len * 16 + 128 <= s.maximum_work_units
                && count <= 4096
                && cleanup_len <= 65534
                && self.ghost_ticks@ <= count * 2
                && s.mel_events <= count * 2
                && crate::specs::vlc_raw_read_bits(s.vlc, self.vlc_bits as nat).0 == Ok::<u64, crate::DecodeError>(self.vlc_buf)
                && crate::specs::vlc_at_boundary(
                    crate::specs::vlc_raw_read_bits(s.vlc, self.vlc_bits as nat).1,
                    self.vlc_remaining,
                )
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(result =>
        requires 2 <= input.len() <= 4079, idx <= terminal, terminal == input.len() - 2,
        ensures result as nat == crate::specs::vlc_byte_bits(input@, idx as nat),
    )
)]
#[inline(always)]
fn vlc_byte_bits_exec(input: &[u8], idx: usize, terminal: usize) -> u32 {
    if idx == terminal {
        if (input[idx] >> 4) & 7 == 7 { 3 } else { 4 }
    } else {
        let later = if idx + 1 == terminal {
            (input[idx + 1] | 0x0f) > 0x8f
        } else {
            input[idx + 1] > 0x8f
        };
        if later && (input[idx] & 0x7f) == 0x7f {
            #[cfg(verus_keep_ghost)]
            proof! {
                let b = input[idx as int];
                assert(((b & 0x7fu8) == 0x7fu8) == (b % 128u8 == 127u8)) by (bit_vector);
            }
            7
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let b = input[idx as int];
                assert(((b & 0x7fu8) == 0x7fu8) == (b % 128u8 == 127u8)) by (bit_vector);
            }
            8
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verus_spec(result =>
        requires
            2 <= vlc_input.len() <= 4079,
            mel_input.len() == vlc_input.len() - 1,
            vlc_input.len() <= cleanup_len@,
            cleanup_len@ <= 65534,
            count@ <= 4096,
            count@ * 40 + cleanup_len@ * 16 + 128 <= max_work@,
        ensures
            match result {
                None => true,
                Some(r) => r.wf(cleanup_len@, count@)
                    && crate::specs::ht_cleanup_readers_initial(mel_input@, vlc_input@, max_work@)
                        == Ok::<crate::specs::HtCleanupReaderState, crate::DecodeError>(r.view_state())
                    && r.ghost_ticks@ == 0
                    && r.ghost_quads@ == Seq::<super::HtQuadMetadata>::empty()
                    && r.ghost_meta_prev@ == Seq::new(quads_per_row@, |_i: int| 0u8)
                    && r.ghost_significant@ == 0u16,
            },
    )
)]
fn fast_cleanup_readers_new<'a>(
    mel_input: &'a [u8],
    vlc_input: &'a [u8],
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] max_work: Ghost<u64>,
    #[cfg(verus_keep_ghost)] quads_per_row: Ghost<nat>,
) -> Option<FastCleanupReaders<'a>> {
    let mut mel_val = mel_input[0];
    if mel_input.len() == 1 {
        mel_val |= 0x0f;
    }
    let term = vlc_input.len() - 2;
    let v0 = vlc_input[term];
    let nib = v0 >> 4;
    let (n0, v0_bits): (u8, u64) = if (nib & 0x07) == 0x07 {
        (3, u64::from(nib & 0x07))
    } else {
        (4, u64::from(nib & 0x0f))
    };
    let later_gt_8f = (v0 | 0x0f) > 0x8f;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastCleanupReaders::wf);
        reveal_with_fuel(crate::specs::vlc_total_bits_from, 2);
        crate::specs::vlc_read_initial_byte(vlc_input@, max_work@);
        crate::specs::vlc_total_bits_bound(vlc_input@, term as nat);
        assert(crate::specs::vlc_total_bits_from(vlc_input@, term as nat) == n0 as nat);
        assert(crate::specs::ht_mel_stuffing_valid(false, mel_val as nat));
        assert(
            (v0_bits >> (n0 as u64)) == 0u64
                && ((v0 >> 4u8) & 7u8 <= 7u8)
        ) by (bit_vector)
            requires
                nib == (v0 >> 4u8),
                n0 == if (nib & 7u8) == 7u8 { 3u8 } else { 4u8 },
                v0_bits == if (nib & 7u8) == 7u8 { (nib & 7u8) as u64 } else { (nib & 15u8) as u64 };
    }
    let mut r = FastCleanupReaders {
        mel_input,
        mel_next_byte: 1,
        mel_current_byte: 0,
        mel_value: mel_val,
        mel_next_bit: 7,
        mel_prev_ff: mel_val == 0xff,
        mel_state: 0,
        mel_zero_events: 0,
        mel_term_one: false,
        mel_last_byte: None,
        vlc_input,
        vlc_remaining: term,
        vlc_buf: v0_bits,
        vlc_bits: n0,
        vlc_later_gt_8f: later_gt_8f,
        #[cfg(verus_keep_ghost)]
        ghost_state: verus_exec_expr!(Ghost(
            crate::specs::ht_cleanup_readers_initial(mel_input@, vlc_input@, max_work@).get_Ok_0()
        )),
        #[cfg(verus_keep_ghost)]
        ghost_ticks: verus_exec_expr!(Ghost(0nat)),
        #[cfg(verus_keep_ghost)]
        ghost_quads: verus_exec_expr!(Ghost(Seq::<super::HtQuadMetadata>::empty())),
        #[cfg(verus_keep_ghost)]
        ghost_meta_prev: verus_exec_expr!(Ghost(Seq::new(quads_per_row@, |_i: int| 0u8))),
        #[cfg(verus_keep_ghost)]
        ghost_significant: verus_exec_expr!(Ghost(0u16)),
    };
    r.refill_vlc(
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
    );
    Some(r)
}

impl<'a> FastCleanupReaders<'a> {
    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(
            requires
                old(self).wf(cleanup_len@, count@),
            ensures
                final(self).wf(cleanup_len@, count@),
                final(self).view_state() == old(self).view_state(),
                final(self).ghost_ticks@ == old(self).ghost_ticks@,
                final(self).ghost_quads@ == old(self).ghost_quads@,
                final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@,
                final(self).ghost_significant@ == old(self).ghost_significant@,
                final(self).vlc_bits >= 32 || final(self).vlc_remaining == 0,
        )
    )]
    #[inline(always)]
    fn refill_vlc(
        &mut self,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
        }
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    self.wf(cleanup_len@, count@),
                    self.view_state() == old(self).view_state(),
                    self.ghost_ticks@ == old(self).ghost_ticks@,
                decreases self.vlc_remaining,
            )
        )]
        while self.vlc_bits <= 32 && self.vlc_remaining >= 4 {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(FastCleanupReaders::wf);
            }
            let r = self.vlc_remaining;
            let b0 = self.vlc_input[r - 1];
            let b1 = self.vlc_input[r - 2];
            let b2 = self.vlc_input[r - 3];
            let b3 = self.vlc_input[r - 4];
            let w: u32 = u32::from(b0)
                | (u32::from(b1) << 8)
                | (u32::from(b2) << 16)
                | (u32::from(b3) << 24);
            let z = (!w) & 0x7f7f_7f7f;
            if (z.wrapping_sub(0x0101_0101) & 0x8080_8080) == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let prod = crate::specs::vlc_raw_read_bits(self.ghost_state@.vlc, self.vlc_bits as nat).1;
                    crate::specs::vlc_raw_read_bits_props(self.ghost_state@.vlc, self.vlc_bits as nat);
                    crate::specs::vlc_total_bits_bound(self.vlc_input@, r as nat);
                    crate::specs::vlc_read_four_bytes_swar(prod, r);
                    crate::specs::vlc_raw_read_bits_concat(self.ghost_state@.vlc, self.vlc_bits as nat, 32);
                    let old_buf = self.vlc_buf;
                    let old_bits = self.vlc_bits;
                    let new_buf = old_buf | ((w as u64) << (old_bits as u64));
                    let new_bits = (old_bits + 32u8) as u64;
                    if old_bits < 32 {
                        assert((new_buf >> new_bits) == 0u64) by (bit_vector)
                            requires
                                old_bits < 32u8,
                                new_bits == add(old_bits as u64, 32u64),
                                (old_buf >> (old_bits as u64)) == 0u64,
                                new_buf == (old_buf | ((w as u64) << (old_bits as u64)));
                    }
                    reveal_with_fuel(crate::specs::vlc_total_bits_from, 5);
                    assert(crate::specs::vlc_total_bits_from(self.vlc_input@, (r - 4) as nat)
                        == 32 + crate::specs::vlc_total_bits_from(self.vlc_input@, r as nat));
                }
                self.vlc_buf |= u64::from(w) << self.vlc_bits;
                self.vlc_bits += 32;
                self.vlc_remaining = r - 4;
                self.vlc_later_gt_8f = b3 > 0x8f;
                if self.vlc_bits >= 32 {
                    return;
                }
            } else {
                break;
            }
        }
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    self.wf(cleanup_len@, count@),
                    self.view_state() == old(self).view_state(),
                    self.ghost_ticks@ == old(self).ghost_ticks@,
                decreases self.vlc_remaining,
            )
        )]
        while self.vlc_bits < 32 && self.vlc_remaining > 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(FastCleanupReaders::wf);
            }
            let idx = self.vlc_remaining - 1;
            let b = self.vlc_input[idx];
            let (chunk, nb): (u64, u8) = if self.vlc_later_gt_8f && (b & 0x7f) == 0x7f {
                (u64::from(b & 0x7f), 7)
            } else {
                (u64::from(b), 8)
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(((b & 0x7fu8) == 0x7fu8) == (b % 128u8 == 127u8)) by (bit_vector);
                let prod = crate::specs::vlc_raw_read_bits(self.ghost_state@.vlc, self.vlc_bits as nat).1;
                crate::specs::vlc_raw_read_bits_props(self.ghost_state@.vlc, self.vlc_bits as nat);
                crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
                crate::specs::vlc_read_full_byte(prod, self.vlc_remaining);
                crate::specs::vlc_raw_read_bits_concat(self.ghost_state@.vlc, self.vlc_bits as nat, nb as nat);
                let old_buf = self.vlc_buf;
                let old_bits = self.vlc_bits;
                let new_buf = old_buf | (chunk << (old_bits as u64));
                let new_bits = (old_bits + nb) as u64;
                if old_bits + nb < 64 {
                    assert((new_buf >> new_bits) == 0u64) by (bit_vector)
                        requires
                            old_bits <= 56u8,
                            nb == 7u8 || nb == 8u8,
                            add(old_bits as u64, nb as u64) < 64u64,
                            new_bits == add(old_bits as u64, nb as u64),
                            (old_buf >> (old_bits as u64)) == 0u64,
                            (nb == 7u8 ==> chunk == (b & 0x7fu8) as u64),
                            (nb == 8u8 ==> chunk == b as u64),
                            new_buf == (old_buf | (chunk << (old_bits as u64)));
                }
            }
            self.vlc_buf |= chunk << self.vlc_bits;
            self.vlc_bits += nb;
            self.vlc_later_gt_8f = b > 0x8f;
            self.vlc_remaining = idx;
        }
    }

    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(result =>
            requires
                old(self).wf(cleanup_len@, count@),
                n <= 16,
            ensures
                result ==> (
                    final(self).wf(cleanup_len@, count@)
                        && final(self).vlc_bits == old(self).vlc_bits - n
                        && final(self).vlc_remaining == old(self).vlc_remaining
                        && final(self).view_state().mel_events == old(self).view_state().mel_events
                        && final(self).ghost_ticks@ == old(self).ghost_ticks@
                        && final(self).ghost_quads@ == old(self).ghost_quads@
                        && final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@
                        && final(self).ghost_significant@ == old(self).ghost_significant@
                        && crate::specs::raw_advance_vlc(old(self).view_state(), n as nat)
                            == (Ok::<(), crate::DecodeError>(()), final(self).view_state())
                ),
        )
    )]
    #[inline(always)]
    fn consume_vlc(
        &mut self,
        n: u8,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> bool {
        if self.vlc_bits < n {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
            let old_s = self.ghost_state@;
            let old_buf = self.vlc_buf;
            let old_bits = self.vlc_bits;
            crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
            crate::specs::vlc_raw_read_bits_split(old_s.vlc, n as nat, (old_bits - n) as nat);
            crate::specs::vlc_raw_read_bits_props(old_s.vlc, n as nat);
            crate::specs::raw_advance_vlc_from_read_bits(old_s, n as nat);
            let new_buf = old_buf >> (n as u64);
            let new_bits = (old_bits - n) as u64;
            if old_bits - n < 64 {
                assert((new_buf >> new_bits) == 0u64) by (bit_vector)
                    requires
                        n <= 16u8, n <= old_bits, old_bits <= 64u8,
                        new_bits == sub(old_bits as u64, n as u64),
                        new_bits < 64u64,
                        (old_bits < 64u8 ==> (old_buf >> (old_bits as u64)) == 0u64),
                        new_buf == (old_buf >> (n as u64));
            }
            let adv = crate::specs::raw_advance_vlc(old_s, n as nat);
            assert(adv.0 == Ok::<(), crate::DecodeError>(()));
            assert(adv == (Ok::<(), crate::DecodeError>(()), adv.1));
            assert(adv.1.vlc == crate::specs::vlc_raw_read_bits(old_s.vlc, n as nat).1);
            assert(crate::specs::vlc_raw_read_bits(adv.1.vlc, (old_bits - n) as nat)
                == (Ok::<u64, crate::DecodeError>(new_buf), crate::specs::vlc_raw_read_bits(old_s.vlc, old_bits as nat).1));
            self.ghost_state = Ghost(adv.1);
        }
        self.vlc_buf >>= u64::from(n);
        self.vlc_bits -= n;
        true
    }

    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(result =>
            requires old(self).wf(cleanup_len@, count@),
            ensures match result {
                None => true,
                Some(bit) => final(self).wf(cleanup_len@, count@)
                    && final(self).vlc_bits == old(self).vlc_bits
                    && final(self).vlc_buf == old(self).vlc_buf
                    && final(self).vlc_remaining == old(self).vlc_remaining
                    && final(self).view_state().vlc == old(self).view_state().vlc
                    && final(self).ghost_ticks@ == old(self).ghost_ticks@
                    && final(self).ghost_quads@ == old(self).ghost_quads@
                    && final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@
                    && final(self).ghost_significant@ == old(self).ghost_significant@
                    && crate::specs::raw_reader_read_mel(old(self).view_state())
                        == (Ok::<bool, crate::DecodeError>(bit), final(self).view_state()),
            },
        )
    )]
    #[inline]
    fn read_mel_bit(
        &mut self,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> Option<bool> {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
        }
        if self.mel_next_bit < 0 {
            if self.mel_next_byte >= self.mel_input.len() {
                return None;
            }
            let idx = self.mel_next_byte;
            let mut val = self.mel_input[idx];
            if idx + 1 == self.mel_input.len() {
                val |= 0x0f;
            }
            if self.mel_prev_ff && val > 0x8f {
                return None;
            }
            self.mel_current_byte = idx;
            self.mel_value = val;
            self.mel_next_bit = if self.mel_prev_ff { 6 } else { 7 };
            self.mel_prev_ff = val == 0xff;
            self.mel_next_byte = idx + 1;
        }
        let bit_idx = self.mel_next_bit as u8;
        let bit = ((self.mel_value >> bit_idx) & 1) != 0;
        self.mel_next_bit -= 1;
        self.mel_last_byte = Some(self.mel_current_byte as u16);
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
            assert(crate::specs::ht_mel_position(self.ghost_state@.mel).is_none() == (old(self).mel_next_bit < 0));
            let res = crate::specs::raw_reader_read_mel(self.ghost_state@);
            assert(res.0 == Ok::<bool, crate::DecodeError>(bit));
            assert(mel_rem_bits(res.1.mel) < mel_rem_bits(self.ghost_state@.mel));
            self.ghost_state = Ghost(res.1);
        }
        Some(bit)
    }

    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verifier::rlimit(30),
        verus_spec(result =>
            requires
                old(self).wf(cleanup_len@, count@),
                old(self).view_state().mel_events < count@ * 2,
            ensures match result {
                None => true,
                Some(ev) => final(self).wf(cleanup_len@, count@)
                    && final(self).vlc_bits == old(self).vlc_bits
                    && final(self).vlc_buf == old(self).vlc_buf
                    && final(self).vlc_remaining == old(self).vlc_remaining
                    && final(self).view_state().vlc == old(self).view_state().vlc
                    && final(self).ghost_ticks@ == old(self).ghost_ticks@
                    && final(self).ghost_quads@ == old(self).ghost_quads@
                    && final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@
                    && final(self).ghost_significant@ == old(self).ghost_significant@
                    && final(self).view_state().mel_events == old(self).view_state().mel_events + 1
                    && crate::specs::raw_mel_event(old(self).view_state())
                        == (Ok::<bool, crate::DecodeError>(ev), final(self).view_state()),
            },
        )
    )]
    #[inline]
    fn mel_event(
        &mut self,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> Option<bool> {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
        }
        if self.mel_zero_events > 0 {
            self.mel_zero_events -= 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                self.ghost_state = Ghost(crate::specs::raw_mel_event(self.ghost_state@).1);
            }
            return Some(false);
        }
        if self.mel_term_one {
            self.mel_term_one = false;
            #[cfg(verus_keep_ghost)]
            proof! {
                self.ghost_state = Ghost(crate::specs::raw_mel_event(self.ghost_state@).1);
            }
            return Some(true);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost initial_s = self.ghost_state@;
        }
        let exp = crate::refinement::ht_mel_exponent(self.mel_state);
        if self.read_mel_bit(
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        )? {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(exp <= 5u8);
                assert((1u8 << exp) >= 1u8) by (bit_vector) requires exp <= 5u8;
            }
            self.mel_zero_events = (1_u8 << exp) - 1;
            self.mel_state = crate::refinement::ht_mel_next_state(self.mel_state, true);
            #[cfg(verus_keep_ghost)]
            proof! {
                let ev = crate::specs::raw_mel_event(initial_s);
                assert(ev.0 == Ok::<bool, crate::DecodeError>(false));
                self.ghost_state = Ghost(ev.1);
            }
            Some(false)
        } else {
            let mut suffix = 0_u8;
            let mut decoded = 0_u8;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant
                        decoded <= exp, exp <= 5,
                        self.wf(cleanup_len@, count@),
                        self.vlc_bits == old(self).vlc_bits,
                        self.vlc_buf == old(self).vlc_buf,
                        self.vlc_remaining == old(self).vlc_remaining,
                        self.view_state().vlc == initial_s.vlc,
                        self.ghost_ticks@ == old(self).ghost_ticks@,
                        self.ghost_quads@ == old(self).ghost_quads@,
                        self.ghost_meta_prev@ == old(self).ghost_meta_prev@,
                        self.ghost_significant@ == old(self).ghost_significant@,
                        self.view_state().mel_events == initial_s.mel_events,
                        self.mel_state == initial_s.mel_state,
                        crate::specs::raw_mel_event(initial_s)
                            == crate::specs::ht_cleanup_mel_complete_suffix(
                                crate::specs::raw_mel_suffix(self.view_state(), (exp - decoded) as nat, suffix),
                            ),
                    decreases exp - decoded,
                )
            )]
            while decoded < exp {
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal(FastCleanupReaders::wf);
                }
                suffix <<= 1;
                if self.read_mel_bit(
                    #[cfg(verus_keep_ghost)]
                    cleanup_len,
                    #[cfg(verus_keep_ghost)]
                    count,
                )? {
                    suffix |= 1;
                }
                decoded += 1;
            }
            self.mel_state = crate::refinement::ht_mel_next_state(self.mel_state, false);
            #[cfg(verus_keep_ghost)]
            proof! {
                let ev = crate::specs::raw_mel_event(initial_s);
                assert(ev.0 == Ok::<bool, crate::DecodeError>(suffix == 0));
                self.ghost_state = Ghost(ev.1);
            }
            if suffix > 0 {
                self.mel_zero_events = suffix - 1;
                self.mel_term_one = true;
                Some(false)
            } else {
                self.mel_zero_events = 0;
                self.mel_term_one = false;
                Some(true)
            }
        }
    }

    /// Decode one quad VLC word with early zero-quad MEL check (#521).
    /// Requires `vlc_bits >= 7 || vlc_remaining == 0` (guaranteed by per-pair refill).
    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verifier::rlimit(60),
        verus_spec(result =>
            requires
                old(self).wf(cleanup_len@, count@),
                ctx <= 7,
                old(self).vlc_bits >= 7 || old(self).vlc_remaining == 0,
                old(self).ghost_ticks@ < count@ * 2,
                old(self).view_state().mel_events < count@ * 2,
            ensures match result {
                None => true,
                Some(word) => final(self).wf(cleanup_len@, count@)
                    && final(self).vlc_bits + 7 >= old(self).vlc_bits
                    && final(self).vlc_remaining == old(self).vlc_remaining
                    && final(self).ghost_ticks@ == old(self).ghost_ticks@ + 1
                    && final(self).ghost_quads@ == old(self).ghost_quads@
                    && final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@
                    && final(self).ghost_significant@ == old(self).ghost_significant@
                    && final(self).view_state().mel_events <= old(self).view_state().mel_events + 1
                    && crate::specs::raw_quad_word(
                        old(self).view_state(),
                        crate::tier1::ht_vlc_table_view(initial),
                        ctx,
                    ) == (Ok::<u16, crate::DecodeError>(word), final(self).view_state()),
            },
        )
    )]
    #[inline(always)]
    fn decode_quad_word(
        &mut self,
        initial: bool,
        ctx: u8,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> Option<u16> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost initial_s = self.ghost_state@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
            if initial {
                lemma_ht_vlc_initial_ok();
            } else {
                lemma_ht_vlc_non_initial_ok();
            }
            crate::specs::vlc_buf_peek_matches_raw_peek(
                self.ghost_state@.vlc, self.vlc_bits, self.vlc_buf, self.vlc_remaining,
            );
            crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
        }
        // Early zero-quad MEL check (#521): skip VLC table lookup when ctx == 0 && !mel_event().
        if ctx == 0 {
            let ev = self.mel_event(
                #[cfg(verus_keep_ghost)]
                cleanup_len,
                #[cfg(verus_keep_ghost)]
                count,
            )?;
            if !ev {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((0u16 & 7u16) == 0u16) by (bit_vector);
                    assert(crate::specs::ht_vlc_word_valid(0, 0));
                    crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
                    let ticked = crate::specs::ht_cleanup_reader_tick(self.ghost_state@);
                    assert(ticked.0.is_ok());
                    self.ghost_ticks = Ghost(self.ghost_ticks@ + 1);
                    self.ghost_state = Ghost(ticked.1);
                    let vbuf = self.vlc_buf;
                    assert((vbuf & 0x7fu64) < 128u64
                        && ((((vbuf & 0x7fu64) as u16) & 0x7fu16) == (vbuf & 0x7fu64) as u16)) by (bit_vector);
                    assert(crate::specs::raw_quad_word(
                        initial_s,
                        crate::tier1::ht_vlc_table_view(initial),
                        0u8,
                    ) == (Ok::<u16, crate::DecodeError>(0u16), self.ghost_state@));
                }
                return Some(0);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let vbuf = self.vlc_buf;
            assert((vbuf & 0x7fu64) < 128u64
                && ((((vbuf & 0x7fu64) as u16) & 0x7fu16) == (vbuf & 0x7fu64) as u16)) by (bit_vector);
            assert(initial_s.vlc == self.ghost_state@.vlc);
        }
        let lookahead = (self.vlc_buf & 0x7f) as usize;
        let idx = usize::from(ctx) * 128 + lookahead;
        let word = ht_vlc_lookup(initial, idx);
        let len = (word & 0x07) as u8;
        #[cfg(verus_keep_ghost)]
        proof! {
            let table = crate::tier1::ht_vlc_table_view(initial);
            crate::specs::vlc_table_all_ok_lookup(table, ctx as nat, lookahead as nat);
            assert(1 <= len <= 7);
            assert(crate::specs::ht_vlc_word_valid(word as nat, len as nat));
        }
        if !self.consume_vlc(
            len,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        ) {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
            let ticked = crate::specs::ht_cleanup_reader_tick(self.ghost_state@);
            assert(ticked.0.is_ok());
            self.ghost_ticks = Ghost(self.ghost_ticks@ + 1);
            self.ghost_state = Ghost(ticked.1);
            assert(crate::specs::raw_quad_word(
                initial_s,
                crate::tier1::ht_vlc_table_view(initial),
                ctx,
            ) == (Ok::<u16, crate::DecodeError>(word), self.ghost_state@));
        }
        Some(word)
    }

    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verifier::rlimit(40),
        verus_spec(result =>
            requires
                old(self).wf(cleanup_len@, count@),
                old(self).vlc_bits >= 16 || old(self).vlc_remaining == 0,
                bias == 1u8 || bias == 3u8,
                !initial ==> bias == 1u8,
                (initial && bias == 1u8) ==> (old(self).vlc_buf & 3u64) != 0u64,
            ensures match result {
                None => true,
                Some(vals) => final(self).wf(cleanup_len@, count@)
                    && final(self).ghost_ticks@ == old(self).ghost_ticks@
                    && final(self).ghost_quads@ == old(self).ghost_quads@
                    && final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@
                    && final(self).ghost_significant@ == old(self).ghost_significant@
                    && final(self).view_state().mel_events == old(self).view_state().mel_events
                    && vals[0] >= 1 && vals[1] >= 1
                    && (if initial {
                        crate::specs::raw_uvlc_initial(old(self).view_state(), if bias == 3 { 4u8 } else { 3u8 })
                    } else {
                        crate::specs::raw_uvlc_non_initial(old(self).view_state(), 3u8)
                    }) == (Ok::<[u8; 2], crate::DecodeError>(vals), final(self).view_state()),
            },
        )
    )]
    #[inline(always)]
    fn decode_u_pair_both(
        &mut self,
        #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] initial: bool,
        bias: u8,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> Option<[u8; 2]> {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
            let vbuf = self.vlc_buf;
            assert((vbuf & 0x3fu64) < 64u64) by (bit_vector);
        }
        let e = uvlc_tables::lookup_pair((self.vlc_buf & 0x3f) as usize);
        let psum = (e & 0x0f) as u8;
        let b0 = ((e >> 4) & 0x0f) as u8;
        let s0 = ((e >> 8) & 0x0f) as u8;
        let b1 = ((e >> 12) & 0x0f) as u8;
        let s1 = ((e >> 16) & 0x0f) as u8;
        let total = ((e >> 20) & 0x1f) as u8;
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
            let vbuf = self.vlc_buf;
            let x = (vbuf & 0x3fu64) as u8;
            let (sb0, ss0, sp0) = crate::specs::uvlc_prefix_spec(x);
            let (sb1, ss1, sp1) = crate::specs::uvlc_prefix_spec(x >> sp0);
            assert(
                psum == sp0 + sp1 && b0 == sb0 && s0 == ss0 && b1 == sb1 && s1 == ss1
                    && total == sp0 + sp1 + ss0 + ss1 && total <= 16u8
                    && (initial && bias == 1u8 ==> sp0 <= 2u8)
            ) by (bit_vector)
                requires
                    x == (vbuf & 0x3fu64) as u8,
                    (initial && bias == 1u8 ==> (vbuf & 3u64) != 0u64),
                    (sp0 == 1u8 && sb0 == 1u8 && ss0 == 0u8) || (sp0 == 2u8 && sb0 == 2u8 && ss0 == 0u8)
                        || (sp0 == 3u8 && sb0 == 3u8 && ss0 == 1u8) || (sp0 == 3u8 && sb0 == 5u8 && ss0 == 5u8),
                    ((x & 1u8) != 0u8 ==> sp0 == 1u8),
                    ((x & 1u8) == 0u8 && (x & 2u8) != 0u8 ==> sp0 == 2u8),
                    (sp1 == 1u8 && sb1 == 1u8 && ss1 == 0u8) || (sp1 == 2u8 && sb1 == 2u8 && ss1 == 0u8)
                        || (sp1 == 3u8 && sb1 == 3u8 && ss1 == 1u8) || (sp1 == 3u8 && sb1 == 5u8 && ss1 == 5u8),
                    e == (add(sp0, sp1) as u32)
                        | ((sb0 as u32) << 4u32) | ((ss0 as u32) << 8u32)
                        | ((sb1 as u32) << 12u32) | ((ss1 as u32) << 16u32)
                        | ((add(add(sp0, sp1), add(ss0, ss1)) as u32) << 20u32),
                    psum == (e & 0x0fu32) as u8,
                    b0 == ((e >> 4u32) & 0x0fu32) as u8,
                    s0 == ((e >> 8u32) & 0x0fu32) as u8,
                    b1 == ((e >> 12u32) & 0x0fu32) as u8,
                    s1 == ((e >> 16u32) & 0x0fu32) as u8,
                    total == ((e >> 20u32) & 0x1fu32) as u8;
        }
        if self.vlc_bits < total {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((1u64 << (s0 as u64)) >= 1u64 && (1u64 << (s1 as u64)) >= 1u64) by (bit_vector)
                requires (s0 == 0u8 || s0 == 1u8 || s0 == 5u8), (s1 == 0u8 || s1 == 1u8 || s1 == 5u8);
        }
        let suf0 = ((self.vlc_buf >> u64::from(psum)) & ((1_u64 << u64::from(s0)) - 1)) as u8;
        let suf1 = ((self.vlc_buf >> u64::from(psum + s0)) & ((1_u64 << u64::from(s1)) - 1)) as u8;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before_s = self.ghost_state@;
            let ghost old_buf = self.vlc_buf;
            let ghost old_bits = self.vlc_bits;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(((old_buf & 0x3fu64) as usize) as u8 == (old_buf & 0x3fu64) as u8) by (bit_vector);
            assert(e == crate::specs::uvlc_pair_entry((old_buf & 0x3fu64) as u8));
            crate::specs::raw_uvlc_pair_from_lut(before_s, old_buf, old_bits, bias);
            assert(
                suf0 < 32u8 && suf1 < 32u8
                    && suf0 == ((old_buf >> (psum as u64)) & (((1u64 << (s0 as u64)) - 1u64) as u64)) as u8
                    && suf1 == ((old_buf >> ((psum + s0) as u64)) & (((1u64 << (s1 as u64)) - 1u64) as u64)) as u8
            ) by (bit_vector)
                requires
                    (s0 == 0u8 || s0 == 1u8 || s0 == 5u8),
                    (s1 == 0u8 || s1 == 1u8 || s1 == 5u8),
                    psum <= 6u8,
                    suf0 == ((old_buf >> (psum as u64)) & sub(1u64 << (s0 as u64), 1u64)) as u8,
                    suf1 == ((old_buf >> (add(psum, s0) as u64)) & sub(1u64 << (s1 as u64), 1u64)) as u8;
        }
        let u0 = b0 + suf0 + bias;
        let u1 = b1 + suf1 + bias;
        #[cfg(verus_keep_ghost)]
        proof! {
            let p1 = crate::specs::raw_uvlc_prefix(before_s);
            assert(p1.0 == Ok::<(u8, u8, u8), crate::DecodeError>(crate::specs::uvlc_prefix_spec((old_buf & 0x3fu64) as u8)));
            assert(crate::specs::raw_uvlc_pair_after_first(p1.1, p1.0.get_Ok_0(), bias)
                == (Ok::<[u8; 2], crate::DecodeError>([u0, u1]), crate::specs::raw_advance_vlc(before_s, total as nat).1));
            assert(initial && bias == 1u8 ==> p1.0.get_Ok_0().2 <= 2u8);
            assert(if initial {
                crate::specs::raw_uvlc_initial(before_s, if bias == 3 { 4u8 } else { 3u8 })
            } else {
                crate::specs::raw_uvlc_non_initial(before_s, 3u8)
            } == (Ok::<[u8; 2], crate::DecodeError>([u0, u1]), crate::specs::raw_advance_vlc(before_s, total as nat).1));
        }
        if !self.consume_vlc(
            total,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        ) {
            return None;
        }
        Some([u0, u1])
    }

    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verifier::rlimit(30),
        verus_spec(result =>
            requires
                old(self).wf(cleanup_len@, count@),
                old(self).vlc_bits >= 8 || old(self).vlc_remaining == 0,
            ensures match result {
                None => true,
                Some(vals) => final(self).wf(cleanup_len@, count@)
                    && final(self).ghost_ticks@ == old(self).ghost_ticks@
                    && final(self).ghost_quads@ == old(self).ghost_quads@
                    && final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@
                    && final(self).ghost_significant@ == old(self).ghost_significant@
                    && final(self).view_state().mel_events == old(self).view_state().mel_events
                    && vals[0] >= 1 && vals[1] >= 1
                    && crate::specs::raw_uvlc_single(old(self).view_state(), first)
                        == (Ok::<[u8; 2], crate::DecodeError>(vals), final(self).view_state()),
            },
        )
    )]
    #[inline(always)]
    fn decode_u_single(
        &mut self,
        first: bool,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> Option<[u8; 2]> {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
            let vbuf = self.vlc_buf;
            assert((vbuf & 0xffu64) < 256u64) by (bit_vector);
        }
        let e = uvlc_tables::lookup_single((self.vlc_buf & 0xff) as usize);
        let val = (e & 0xff) as u8;
        let total = (e >> 8) as u8;
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
            let x = (self.vlc_buf & 0xffu64) as u8;
            let (sb, ss, sp) = crate::specs::uvlc_prefix_spec(x);
            let ssuf: u8 = if ss == 0u8 { 0u8 } else if ss == 1u8 { (x >> sp) & 1u8 } else { (x >> sp) & 31u8 };
            assert(ssuf <= 31u8) by (bit_vector)
                requires ssuf == if ss == 0u8 { 0u8 } else if ss == 1u8 { (x >> sp) & 1u8 } else { (x >> sp) & 31u8 };
            assert(total <= 8u8 && 1u8 <= val && val <= 36u8) by (bit_vector)
                requires
                    ssuf <= 31u8,
                    (sp == 1u8 && sb == 1u8 && ss == 0u8) || (sp == 2u8 && sb == 2u8 && ss == 0u8)
                        || (sp == 3u8 && sb == 3u8 && ss == 1u8) || (sp == 3u8 && sb == 5u8 && ss == 5u8),
                    e == (add(sb as u16, ssuf as u16) | (add(sp as u16, ss as u16) << 8u16)),
                    val == (e & 0xffu16) as u8,
                    total == (e >> 8u16) as u8;
        }
        if self.vlc_bits < total {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::raw_uvlc_single_from_lut(self.ghost_state@, self.vlc_buf, self.vlc_bits, first);
        }
        if !self.consume_vlc(
            total,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        ) {
            return None;
        }
        Some(if first { [val + 1, 1] } else { [1, val + 1] })
    }

    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verifier::rlimit(30),
        verus_spec(result =>
            requires
                old(self).wf(cleanup_len@, count@),
                (old(self).vlc_buf & 3u64) == 0u64,
                old(self).vlc_bits >= 9 || old(self).vlc_remaining == 0,
            ensures match result {
                None => true,
                Some(vals) => final(self).wf(cleanup_len@, count@)
                    && final(self).ghost_ticks@ == old(self).ghost_ticks@
                    && final(self).ghost_quads@ == old(self).ghost_quads@
                    && final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@
                    && final(self).ghost_significant@ == old(self).ghost_significant@
                    && final(self).view_state().mel_events == old(self).view_state().mel_events
                    && vals[0] >= 1 && vals[1] >= 1
                    && crate::specs::raw_uvlc_initial(old(self).view_state(), 3u8)
                        == (Ok::<[u8; 2], crate::DecodeError>(vals), final(self).view_state()),
            },
        )
    )]
    #[inline(always)]
    fn decode_u_initial_m3_p3(
        &mut self,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> Option<[u8; 2]> {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
        }
        let b2 = (self.vlc_buf & 4) != 0;
        let total: u8 = if b2 { 5 } else { 9 };
        if self.vlc_bits < total {
            return None;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let vbuf = self.vlc_buf;
            assert(((vbuf >> 3u64) & 1u64) <= 1u64
                && ((vbuf >> 4u64) & 1u64) <= 1u64
                && ((vbuf >> 4u64) & 0x1fu64) <= 31u64) by (bit_vector);
        }
        let u1 = 2 + ((self.vlc_buf >> 3) & 1) as u8;
        let u0 = if b2 {
            4 + ((self.vlc_buf >> 4) & 1) as u8
        } else {
            6 + ((self.vlc_buf >> 4) & 0x1f) as u8
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
            crate::specs::raw_uvlc_initial_m3_p3_from_bits(self.ghost_state@, self.vlc_buf, self.vlc_bits);
        }
        if !self.consume_vlc(
            total,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        ) {
            return None;
        }
        Some([u0, u1])
    }

    /// Decode a pair of u_base values using 1-lookup UVLC_LUT / UVLC_PAIR_LUT.
    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verifier::rlimit(40),
        verus_spec(result =>
            requires
                old(self).wf(cleanup_len@, count@),
                old(self).vlc_bits >= 16 || old(self).vlc_remaining == 0,
                old(self).view_state().mel_events < count@ * 2,
            ensures match result {
                None => true,
                Some(vals) => final(self).wf(cleanup_len@, count@)
                    && final(self).ghost_ticks@ == old(self).ghost_ticks@
                    && final(self).ghost_quads@ == old(self).ghost_quads@
                    && final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@
                    && final(self).ghost_significant@ == old(self).ghost_significant@
                    && final(self).view_state().mel_events <= old(self).view_state().mel_events + 1
                    && vals[0] >= 1 && vals[1] >= 1
                    && crate::specs::raw_metadata_u_values(
                        old(self).view_state(),
                        seq![w0, w1],
                        initial,
                    ) == (Ok::<[u8; 2], crate::DecodeError>(vals), final(self).view_state()),
            },
        )
    )]
    #[inline(always)]
    fn decode_u_pair(
        &mut self,
        w0: u16,
        w1: u16,
        initial: bool,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> Option<[u8; 2]> {
        let mode: u8 = (if (w0 & 8) != 0 { 1 } else { 0 }) | (if (w1 & 8) != 0 { 2 } else { 0 });
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(seq![w0, w1][0] == w0 && seq![w0, w1][1] == w1);
        }
        if mode == 0 {
            return Some([1, 1]);
        }
        if mode == 1 || mode == 2 {
            return self.decode_u_single(
                mode == 1,
                #[cfg(verus_keep_ghost)]
                cleanup_len,
                #[cfg(verus_keep_ghost)]
                count,
            );
        }
        // mode == 3
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(mode == 3u8) by (bit_vector)
                requires
                    mode == ((if (w0 & 8u16) != 0u16 { 1u8 } else { 0u8 })
                        | (if (w1 & 8u16) != 0u16 { 2u8 } else { 0u8 })),
                    mode != 0u8, mode != 1u8, mode != 2u8;
        }
        let mut bias: u8 = 1;
        if initial {
            let ev = self.mel_event(
                #[cfg(verus_keep_ghost)]
                cleanup_len,
                #[cfg(verus_keep_ghost)]
                count,
            )?;
            if ev {
                bias = 3;
            } else if (self.vlc_buf & 3) == 0 {
                return self.decode_u_initial_m3_p3(
                    #[cfg(verus_keep_ghost)]
                    cleanup_len,
                    #[cfg(verus_keep_ghost)]
                    count,
                );
            }
        }
        self.decode_u_pair_both(
            initial,
            bias,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        )
    }

    /// Compute the exact last byte claimed by reverse VLC in O(1) (at most 9 iterations).
    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(result =>
            requires self.wf(cleanup_len@, count@),
            ensures result == self.view_state().vlc_last_byte,
        )
    )]
    fn vlc_last_claimed_byte(
        &self,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> Option<u16> {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
        }
        let terminal = self.vlc_input.len() - 2;
        let mut rem = u32::from(self.vlc_bits);
        let mut idx = self.vlc_remaining;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    self.wf(cleanup_len@, count@),
                    terminal == self.vlc_input.len() - 2,
                    self.vlc_remaining <= idx <= terminal + 1,
                    self.view_state().vlc.bits_read + rem
                        == crate::specs::vlc_total_bits_from(self.vlc_input@, idx as nat),
                decreases (terminal + 1) - idx,
            )
        )]
        while idx <= terminal {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(FastCleanupReaders::wf);
            }
            let bb = vlc_byte_bits_exec(self.vlc_input, idx, terminal);
            if rem < bb {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(crate::specs::vlc_total_bits_from(self.vlc_input@, idx as nat)
                        == bb + crate::specs::vlc_total_bits_from(self.vlc_input@, (idx + 1) as nat));
                    assert(self.view_state().vlc.bits_read > crate::specs::vlc_total_bits_from(self.vlc_input@, (idx + 1) as nat));
                    assert(self.view_state().vlc.bits_read <= crate::specs::vlc_total_bits_from(self.vlc_input@, idx as nat));
                    let last = self.view_state().vlc_last_byte.get_Some_0() as nat;
                    vlc_total_bits_strict_unique(self.vlc_input@, idx as nat, last, self.view_state().vlc.bits_read as nat);
                }
                return Some(idx as u16);
            }
            rem -= bb;
            idx += 1;
        }
        None
    }

    #[cfg(verus_keep_ghost)]
    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(
            requires
                old(self).wf(cleanup_len@, count@),
                old(self).ghost_ticks@ < count@ * 2,
                width > 0 && height > 0,
                count@ == (width as nat) * (height as nat),
                count@ <= 4096,
                quads_per_row == (width as nat + 1) / 2,
                col < quads_per_row,
                2 * row < height,
                u_val <= maximum_u,
                sig == ((word >> 4u16) & 0x0fu16) as u8,
                (col * 2 + 1 >= width) ==> (sig & 0x0cu8) == 0u8,
                (row * 2 + 1 >= height) ==> (sig & 0x0au8) == 0u8,
                old(self).ghost_significant@ <= scanned_before(width, height, row, col),
            ensures ({
                let input = crate::specs::HtMetadataQuadInput {
                    index: col, row, width, height, maximum_u, word, context: ctx,
                    significance: sig, u_value: u_val, initial,
                };
                let emit = crate::specs::ht_metadata_emit(
                    old(self).view_state(), old(self).ghost_quads@, old(self).ghost_significant@, input,
                );
                emit.0.is_ok()
                    && final(self).wf(cleanup_len@, count@)
                    && final(self).view_state() == emit.1
                    && final(self).ghost_ticks@ == old(self).ghost_ticks@ + 1
                    && final(self).ghost_quads@ == emit.2
                    && final(self).ghost_meta_prev@ == old(self).ghost_meta_prev@
                    && final(self).ghost_significant@ == emit.3
                    && final(self).ghost_significant@ <= scanned_before(width, height, row, (col + 1) as usize)
            }),
        )
    )]
    #[allow(
        clippy::too_many_arguments,
        reason = "Zero-cost ghost-state update keeping FastCleanupReaders::wf opaque in callers."
    )]
    #[inline(always)]
    fn record_emit_quad(
        &mut self,
        #[cfg(verus_keep_ghost)] width: u16,
        #[cfg(verus_keep_ghost)] height: u16,
        #[cfg(verus_keep_ghost)] quads_per_row: usize,
        #[cfg(verus_keep_ghost)] row: usize,
        #[cfg(verus_keep_ghost)] col: usize,
        #[cfg(verus_keep_ghost)] maximum_u: u8,
        #[cfg(verus_keep_ghost)] sig: u8,
        #[cfg(verus_keep_ghost)] u_val: u8,
        #[cfg(verus_keep_ghost)] word: u16,
        #[cfg(verus_keep_ghost)] ctx: u8,
        #[cfg(verus_keep_ghost)] initial: bool,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
            crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
            emit_and_quad_step_proof(
                width, height, quads_per_row, row, col, maximum_u, sig, u_val, word, ctx, initial,
                self.ghost_state@, self.ghost_quads@, self.ghost_significant@,
            );
            let input = crate::specs::HtMetadataQuadInput {
                index: col, row, width, height, maximum_u, word, context: ctx,
                significance: sig, u_value: u_val, initial,
            };
            let emit = crate::specs::ht_metadata_emit(
                self.ghost_state@, self.ghost_quads@, self.ghost_significant@, input,
            );
            self.ghost_state = Ghost(emit.1);
            self.ghost_ticks = Ghost(self.ghost_ticks@ + 1);
            self.ghost_quads = Ghost(emit.2);
            self.ghost_significant = Ghost(emit.3);
        }
    }

    /// Enforce `ht_cleanup_byte_claims_valid` once at block end.
    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(result =>
            requires self.wf(cleanup_len@, count@),
            ensures result ==> (
                crate::specs::ht_cleanup_readers_finish(self.view_state()).is_ok()
                    && self.view_state().mel.bits_read <= u32::MAX
                    && self.view_state().vlc.bits_read <= u32::MAX
                    && crate::specs::bounds_valid(
                        self.view_state().vlc.input,
                        self.view_state().terminal_byte,
                        self.view_state().mel_last_byte,
                        self.view_state().vlc_last_byte,
                    )
            ),
        )
    )]
    fn finish_claims(
        &self,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastCleanupReaders::wf);
            crate::specs::vlc_total_bits_bound(self.vlc_input@, self.vlc_remaining as nat);
        }
        let vlc_last = self.vlc_last_claimed_byte(
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        );
        let terminal = (self.vlc_input.len() - 2) as u16;
        match (self.mel_last_byte, vlc_last) {
            (Some(mel), Some(vlc)) => {
                let val = self.vlc_input[usize::from(mel)];
                crate::refinement::ht_cleanup_byte_claims_valid(mel, vlc, terminal, val)
            }
            _ => true,
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn vlc_total_bits_strict_dec(input: Seq<u8>, a: nat, b: nat)
        requires
            2 <= input.len() <= 4079,
            a < b <= input.len() - 1,
        ensures
            crate::specs::vlc_total_bits_from(input, b) < crate::specs::vlc_total_bits_from(input, a),
        decreases b - a,
    {
        if a + 1 < b {
            vlc_total_bits_strict_dec(input, a + 1, b);
        }
    }

    proof fn vlc_total_bits_strict_unique(input: Seq<u8>, a: nat, b: nat, bits_read: nat)
        requires
            2 <= input.len() <= 4079,
            a <= input.len() - 2,
            b <= input.len() - 2,
            crate::specs::vlc_total_bits_from(input, a + 1) < bits_read
                <= crate::specs::vlc_total_bits_from(input, a),
            crate::specs::vlc_total_bits_from(input, b + 1) < bits_read
                <= crate::specs::vlc_total_bits_from(input, b),
        ensures
            a == b,
    {
        if a < b {
            if a + 1 < b {
                vlc_total_bits_strict_dec(input, a + 1, b);
            }
            assert(crate::specs::vlc_total_bits_from(input, b)
                <= crate::specs::vlc_total_bits_from(input, a + 1));
        } else if b < a {
            if b + 1 < a {
                vlc_total_bits_strict_dec(input, b + 1, a);
            }
            assert(crate::specs::vlc_total_bits_from(input, a)
                <= crate::specs::vlc_total_bits_from(input, b + 1));
        }
    }
}

// ============================================================================
// FastMagSgn: 64-bit bitbuffer with multi-word 4-byte SWAR refill & finish_check
// ============================================================================

struct FastMagSgn<'a> {
    input: &'a [u8],
    pos: usize,
    buf: u64,
    bits: u8,
    prev_ff: bool,
    #[cfg(verus_keep_ghost)]
    ghost_state: Ghost<crate::specs::HtMagSgnState>,
    #[cfg(verus_keep_ghost)]
    ghost_stats: Ghost<super::Tier1PassStatistics>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> FastMagSgn<'a> {
        spec fn view_state(&self) -> crate::specs::HtMagSgnState {
            self.ghost_state@
        }

        #[verifier::opaque]
        spec fn wf(&self, cleanup_len: nat, count: nat, scanned: nat) -> bool {
            let s = self.ghost_state@;
            self.input@ == s.input
                && self.input.len() <= cleanup_len
                && cleanup_len <= 65534
                && count <= 4096
                && scanned <= count
                && self.pos <= self.input.len()
                && self.bits <= 64
                && (self.bits < 64 ==> (self.buf >> (self.bits as u64)) == 0u64)
                && s.next_byte <= self.input.len()
                && (s.has_byte ==> s.last_bit < 8)
                && ((s.has_byte && s.current_is_physical) ==> s.next_byte >= 1)
                && ((s.has_byte && !s.current_is_physical) ==> s.next_byte == self.input.len())
                && s.physical_bits_read + s.fill_bits_read == s.work_units
                && s.work_units <= scanned * 32
                && count * 40 + cleanup_len * 16 + 128 <= s.maximum_work_units
                && crate::specs::magsgn_read_bits_spec(s, self.bits as nat).0
                    == Ok::<u64, crate::DecodeError>(self.buf)
                && crate::specs::magsgn_at_boundary(
                    crate::specs::magsgn_read_bits_spec(s, self.bits as nat).1,
                    self.pos,
                    self.prev_ff,
                )
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verus_spec(result =>
        requires
            input.len() <= cleanup_len@,
            cleanup_len@ <= 65534,
            count@ <= 4096,
            count@ * 40 + cleanup_len@ * 16 + 128 <= max_work@,
        ensures
            result.wf(cleanup_len@, count@, 0),
            result.ghost_stats@ == crate::specs::tier1_statistics_zero(),
            crate::specs::ht_magsgn_initial(input@, max_work@)
                == Ok::<crate::specs::HtMagSgnState, crate::DecodeError>(result.view_state()),
    )
)]
fn fast_magsgn_new<'a>(
    input: &'a [u8],
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] max_work: Ghost<u64>,
) -> FastMagSgn<'a> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastMagSgn::wf);
        assert((0u64 >> 0u64) == 0u64) by (bit_vector);
    }
    FastMagSgn {
        input,
        pos: 0,
        buf: 0,
        bits: 0,
        prev_ff: false,
        #[cfg(verus_keep_ghost)]
        ghost_state: verus_exec_expr!(Ghost(
            crate::specs::ht_magsgn_initial(input@, max_work@).get_Ok_0()
        )),
        #[cfg(verus_keep_ghost)]
        ghost_stats: verus_exec_expr!(Ghost(crate::specs::tier1_statistics_zero())),
    }
}

impl<'a> FastMagSgn<'a> {
    /// Multi-word 4-byte/2-byte SWAR refill up to `>= 48` bits.
    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(result =>
            requires old(self).wf(cleanup_len@, count@, scanned@),
            ensures result ==> (
                final(self).wf(cleanup_len@, count@, scanned@)
                    && final(self).view_state() == old(self).view_state()
                    && final(self).ghost_stats@ == old(self).ghost_stats@
                    && final(self).bits >= 48
            ),
        )
    )]
    #[inline(always)]
    fn refill(
        &mut self,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
        #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastMagSgn::wf);
        }
        let len = self.input.len();
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    self.wf(cleanup_len@, count@, scanned@),
                    self.view_state() == old(self).view_state(),
                    self.ghost_stats@ == old(self).ghost_stats@,
                    len == self.input.len(),
                    self.pos <= len,
                    len <= 65534,
                decreases len - self.pos,
            )
        )]
        while self.bits <= 32 && !self.prev_ff && self.pos + 4 <= len {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(FastMagSgn::wf);
            }
            let p = self.pos;
            let b0 = self.input[p];
            let b1 = self.input[p + 1];
            let b2 = self.input[p + 2];
            let b3 = self.input[p + 3];
            let w: u32 = u32::from(b0)
                | (u32::from(b1) << 8)
                | (u32::from(b2) << 16)
                | (u32::from(b3) << 24);
            if ((!w).wrapping_sub(0x0101_0101) & w & 0x8080_8080) == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let prod = crate::specs::magsgn_read_bits_spec(self.ghost_state@, self.bits as nat).1;
                    crate::specs::magsgn_read_bits_props(self.ghost_state@, self.bits as nat);
                    crate::specs::magsgn_read_four_bytes_swar(prod, p);
                    crate::specs::magsgn_read_bits_concat(self.ghost_state@, self.bits as nat, 32);
                    let old_buf = self.buf;
                    let old_bits = self.bits;
                    let new_buf = old_buf | ((w as u64) << (old_bits as u64));
                    let new_bits = (old_bits + 32u8) as u64;
                    if old_bits < 32 {
                        assert((new_buf >> new_bits) == 0u64) by (bit_vector)
                            requires
                                old_bits < 32u8,
                                new_bits == add(old_bits as u64, 32u64),
                                (old_buf >> (old_bits as u64)) == 0u64,
                                new_buf == (old_buf | ((w as u64) << (old_bits as u64)));
                    }
                }
                self.buf |= u64::from(w) << self.bits;
                self.bits += 32;
                self.pos = p + 4;
                if self.bits >= 48 {
                    return true;
                }
            } else {
                break;
            }
        }
        if self.bits < 48 && !self.prev_ff && self.pos + 2 <= len {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(FastMagSgn::wf);
            }
            let p = self.pos;
            let b0 = self.input[p];
            let b1 = self.input[p + 1];
            if b0 != 0xff && b1 != 0xff {
                let w: u64 = u64::from(b0) | (u64::from(b1) << 8);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let prod = crate::specs::magsgn_read_bits_spec(self.ghost_state@, self.bits as nat).1;
                    crate::specs::magsgn_read_bits_props(self.ghost_state@, self.bits as nat);
                    crate::specs::magsgn_read_two_bytes_swar(prod, p);
                    crate::specs::magsgn_read_bits_concat(self.ghost_state@, self.bits as nat, 16);
                    let old_buf = self.buf;
                    let old_bits = self.bits;
                    let new_buf = old_buf | (w << (old_bits as u64));
                    let new_bits = (old_bits + 16u8) as u64;
                    assert(w < 65536u64) by (bit_vector)
                        requires w == ((b0 as u64) | ((b1 as u64) << 8u64));
                    if old_bits < 48 {
                        assert((new_buf >> new_bits) == 0u64) by (bit_vector)
                            requires
                                old_bits < 48u8,
                                new_bits == add(old_bits as u64, 16u64),
                                (old_buf >> (old_bits as u64)) == 0u64,
                                w < 65536u64,
                                new_buf == (old_buf | (w << (old_bits as u64)));
                    }
                }
                self.buf |= w << self.bits;
                self.bits += 16;
                self.pos = p + 2;
                if self.bits >= 48 {
                    return true;
                }
            }
        }
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    self.wf(cleanup_len@, count@, scanned@),
                    self.view_state() == old(self).view_state(),
                    self.ghost_stats@ == old(self).ghost_stats@,
                    len == self.input.len(),
                    self.pos <= len,
                    len <= 65534,
                    self.bits <= 64,
                decreases 64 - self.bits,
            )
        )]
        while self.bits < 48 {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(FastMagSgn::wf);
            }
            let (chunk, nb, next_pos, next_ff): (u64, u8, usize, bool) = if self.pos < len {
                let b = self.input[self.pos];
                if self.prev_ff {
                    if b >= 0x80 {
                        return false;
                    }
                    (u64::from(b), 7, self.pos + 1, false)
                } else {
                    (u64::from(b), 8, self.pos + 1, b == 0xff)
                }
            } else if self.prev_ff {
                (0x7f, 7, self.pos, true)
            } else {
                (0xff, 8, self.pos, true)
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let prod = crate::specs::magsgn_read_bits_spec(self.ghost_state@, self.bits as nat).1;
                crate::specs::magsgn_read_bits_props(self.ghost_state@, self.bits as nat);
                crate::specs::magsgn_read_full_byte(prod, self.pos, self.prev_ff);
                crate::specs::magsgn_read_bits_concat(self.ghost_state@, self.bits as nat, nb as nat);
                let old_buf = self.buf;
                let old_bits = self.bits;
                let new_buf = old_buf | (chunk << (old_bits as u64));
                let new_bits = (old_bits + nb) as u64;
                if old_bits + nb < 64 {
                    assert((new_buf >> new_bits) == 0u64) by (bit_vector)
                        requires
                            old_bits <= 56u8,
                            nb == 7u8 || nb == 8u8,
                            add(old_bits as u64, nb as u64) < 64u64,
                            new_bits == add(old_bits as u64, nb as u64),
                            (old_buf >> (old_bits as u64)) == 0u64,
                            (nb == 7u8 ==> chunk < 128u64),
                            (nb == 8u8 ==> chunk < 256u64),
                            new_buf == (old_buf | (chunk << (old_bits as u64)));
                }
            }
            self.buf |= chunk << self.bits;
            self.bits += nb;
            self.pos = next_pos;
            self.prev_ff = next_ff;
        }
        true
    }

    /// Validate all unconsumed physical bits are 1 and trailing bytes have valid stuffing.
    #[cfg_attr(
        verus_keep_ghost,
        verifier::spinoff_prover,
        verus_spec(result =>
            requires old(self).wf(cleanup_len@, count@, scanned@),
            ensures result ==> crate::specs::ht_magsgn_finish(old(self).view_state()).0.is_ok(),
        )
    )]
    fn finish_check(
        &mut self,
        #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
        #[cfg(verus_keep_ghost)] count: Ghost<nat>,
        #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
    ) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastMagSgn::wf);
        }
        if self.bits > 0 {
            let mask = u64::MAX >> (64 - self.bits);
            if self.buf != mask {
                return false;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start_s = self.ghost_state@;
            let ghost mut cur_s = crate::specs::magsgn_read_bits_spec(start_s, self.bits as nat).1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::specs::magsgn_read_bits_props(start_s, self.bits as nat);
        }
        let len = self.input.len();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost start_pos = self.pos;
            let ghost start_ff = self.prev_ff;
        }
        let mut p = self.pos;
        let mut ff = self.prev_ff;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    start_pos <= p <= len,
                    len == self.input.len(),
                    len <= cleanup_len@,
                    cleanup_len@ <= 65534,
                    count@ <= 4096,
                    scanned@ <= count@,
                    crate::specs::magsgn_at_boundary(cur_s, p, ff),
                    cur_s.input == self.input@,
                    cur_s.maximum_work_units == start_s.maximum_work_units,
                    cur_s.physical_bits_read + cur_s.fill_bits_read == cur_s.work_units,
                    cur_s.work_units <= scanned@ * 32 + 64 + (p - start_pos) * 8,
                    count@ * 40 + cleanup_len@ * 16 + 128 <= start_s.maximum_work_units,
                    crate::specs::ht_magsgn_finish_run(
                        cur_s, crate::specs::magsgn_rem_physical_bits(cur_s),
                    ).0.is_ok()
                        ==> crate::specs::ht_magsgn_finish_run(
                            crate::specs::magsgn_read_bits_spec(start_s, self.bits as nat).1,
                            crate::specs::magsgn_rem_physical_bits(
                                crate::specs::magsgn_read_bits_spec(start_s, self.bits as nat).1,
                            ),
                        ).0.is_ok(),
                decreases len - p,
            )
        )]
        while p < len {
            let b = self.input[p];
            let expected: u8 = if ff { 0x7f } else { 0xff };
            if b != expected {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::magsgn_finish_boundary_tail_step(cur_s, p, ff);
                let nb: nat = if ff { 7 } else { 8 };
                crate::specs::magsgn_read_bits_props(cur_s, nb);
                cur_s = crate::specs::magsgn_read_bits_spec(cur_s, nb).1;
            }
            ff = !ff;
            p += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::ht_magsgn_finish_run, 1);
            assert(!crate::specs::ht_magsgn_pending(cur_s));
            assert(crate::specs::ht_magsgn_finish_run(
                cur_s, crate::specs::magsgn_rem_physical_bits(cur_s),
            ).0.is_ok());
            assert(crate::specs::magsgn_rem_physical_bits(start_s) <= start_s.input.len() * 8);
            let sb = self.bits;
            let sbuf = self.buf;
            if sb > 0 {
                assert((u64::MAX >> sub(64u8, sb)) == crate::specs::low_mask_u64(sb)) by (bit_vector)
                    requires 1u8 <= sb <= 64u8;
            } else {
                assert(sbuf == 0u64) by (bit_vector) requires (sbuf >> 0u64) == 0u64;
            }
            crate::specs::magsgn_finish_from_all_ones_prefix(
                start_s, self.bits, start_s.input.len() * 8,
            );
        }
        true
    }
}

// ============================================================================
// Sample & Quad Decoders (48-bit Single-Refill Register-Local + General)
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {
    spec fn fast_plane_view(
        width: u16,
        height: u16,
        words: Seq<u64>,
        magsgn: crate::specs::HtMagSgnState,
        prev_exp: Seq<u8>,
        curr_exp: Seq<u8>,
        quads_per_row: usize,
        stats: super::Tier1PassStatistics,
    ) -> crate::specs::HtPlaneState {
        crate::specs::HtPlaneState {
            output: crate::specs::compact_plane(width as usize, height as usize, words),
            reader: magsgn,
            previous: prev_exp.subrange(0, (quads_per_row + 1) as int),
            current: curr_exp.subrange(0, (quads_per_row + 1) as int),
            statistics: stats,
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::spinoff_prover]
    proof fn fast_sample_skip_proof(
        width: u16,
        height: u16,
        words: Seq<u64>,
        ms: crate::specs::HtMagSgnState,
        prev_exp: Seq<u8>,
        cur_exp: Seq<u8>,
        quads_per_row: usize,
        stats: super::Tier1PassStatistics,
        quad: super::HtQuadMetadata,
        col: usize,
        completed_u: u8,
        shift: u8,
        sample: u8,
    )
        requires
            sample < 4,
            stats.coefficients_scanned < 4096,
            (quad.significance & (1u8 << sample)) == 0u8,
            (quad.x as nat + (sample >> 1u8) as nat) < width as nat,
            (quad.y as nat + (sample & 1u8) as nat) < height as nat,
        ensures ({
            let p0 = fast_plane_view(width, height, words, ms, prev_exp, cur_exp, quads_per_row, stats);
            let next_stats = super::Tier1PassStatistics {
                coefficients_scanned: (stats.coefficients_scanned + 1) as u32,
                ..stats
            };
            let p1 = fast_plane_view(width, height, words, ms, prev_exp, cur_exp, quads_per_row, next_stats);
            crate::specs::ht_plane_sample(
                p0, quad, width, height, col as nat, completed_u, (shift + 1) as u16, sample,
            ) == (Ok::<(), crate::DecodeError>(()), p1)
        }),
    {
        reveal(crate::specs::ht_plane_sample);
        reveal(fast_plane_view);
    }

    #[verifier::spinoff_prover]
    proof fn fast_samples_extend(
        init: crate::specs::HtPlaneState,
        p0: crate::specs::HtPlaneState,
        p1: crate::specs::HtPlaneState,
        quad: super::HtQuadMetadata,
        width: u16,
        height: u16,
        col: usize,
        completed_u: u8,
        shift: u8,
        s: u8,
    )
        requires
            s < 4,
            crate::specs::ht_plane_samples(init, quad, width, height, col as nat, completed_u, (shift + 1) as u16, s as nat)
                == (Ok::<(), crate::DecodeError>(()), p0),
            crate::specs::ht_plane_sample(p0, quad, width, height, col as nat, completed_u, (shift + 1) as u16, s)
                == (Ok::<(), crate::DecodeError>(()), p1),
        ensures
            crate::specs::ht_plane_samples(init, quad, width, height, col as nat, completed_u, (shift + 1) as u16, (s + 1) as nat)
                == (Ok::<(), crate::DecodeError>(()), p1),
    {
        reveal_with_fuel(crate::specs::ht_plane_samples, 1);
    }

    proof fn fast_sample_step_proof(
        width: u16,
        height: u16,
        before_words: Seq<u64>,
        after_words: Seq<u64>,
        before_ms: crate::specs::HtMagSgnState,
        mbuf: u64,
        mbits: u8,
        prev_exp: Seq<u8>,
        before_curr_exp: Seq<u8>,
        after_curr_exp: Seq<u8>,
        quads_per_row: usize,
        stats: super::Tier1PassStatistics,
        quad: super::HtQuadMetadata,
        col: usize,
        completed_u: u8,
        shift: u8,
        sample: u8,
        mn: u8,
        raw: u64,
        mag: u64,
        exp: u8,
    )
        requires
            width > 0 && height > 0,
            before_words.len() == (width as nat) * (height as nat),
            before_words.len() <= 4096,
            sample < 4,
            col < quads_per_row,
            quads_per_row <= 32,
            prev_exp.len() == 34,
            before_curr_exp.len() == 34,
            after_curr_exp.len() == 34,
            1 <= completed_u <= 32,
            shift <= 30,
            stats.coefficients_scanned < 4096,
            stats.coding_symbols < 4096,
            stats.newly_significant < 4096,
            (quad.x as nat) + ((sample >> 1u8) as nat) < width as nat,
            (quad.y as nat) + ((sample & 1u8) as nat) < height as nat,
            (quad.significance & (1u8 << sample)) != 0u8,
            ({
                let eb = (quad.embedded_bit_mask & (1u8 << sample)) != 0u8;
                let ev = (quad.embedded_magnitude & (1u8 << sample)) != 0u8;
                let idx = (quad.y as nat + (sample & 1u8) as nat) * (width as nat)
                    + (quad.x as nat + (sample >> 1u8) as nat);
                let emb_bit: u64 = if ev { 1u64 << (mn as u64) } else { 0u64 };
                let bin: u64 = (raw | emb_bit) | 1u64;
                mn == completed_u - if eb { 1u8 } else { 0u8 }
                    && mn <= mbits <= 64
                    && crate::specs::magsgn_read_bits_spec(before_ms, mbits as nat).0
                        == Ok::<u64, crate::DecodeError>(mbuf)
                    && raw == (mbuf & crate::specs::low_mask_u64(mn))
                    && mag == ((((bin + 2u64) as u64) << (shift as u64)) >> 1u64)
                    && mag <= 0xffff_ffffu64
                    && exp == (64 - vstd::std_specs::bits::u64_leading_zeros(bin)) as u8
                    && before_words[idx as int] == HT_COMPACT_EMPTY
                    && after_words == before_words.update(
                        idx as int,
                        mag | HT_COMPACT_EMPTY_SIG | ((raw & 1u64) << 39u64),
                    )
                    && after_curr_exp == if sample == 1 {
                        before_curr_exp.update(
                            col as int,
                            if exp > before_curr_exp[col as int] { exp } else { before_curr_exp[col as int] },
                        )
                    } else if sample == 3 {
                        before_curr_exp.update((col + 1) as int, exp)
                    } else {
                        before_curr_exp
                    }
            }),
        ensures ({
            let after_ms = crate::specs::magsgn_read_bits_spec(before_ms, mn as nat).1;
            let after_stats = super::Tier1PassStatistics {
                coefficients_scanned: (stats.coefficients_scanned + 1) as u32,
                coding_symbols: (stats.coding_symbols + 1) as u32,
                newly_significant: (stats.newly_significant + 1) as u32,
                ..stats
            };
            let next_buf = if mn == 64 { 0u64 } else { mbuf >> (mn as u64) };
            crate::specs::ht_plane_sample(
                fast_plane_view(width, height, before_words, before_ms, prev_exp, before_curr_exp, quads_per_row, stats),
                quad, width, height, col as nat, completed_u, (shift + 1) as u16, sample,
            ) == (
                Ok::<(), crate::DecodeError>(()),
                fast_plane_view(width, height, after_words, after_ms, prev_exp, after_curr_exp, quads_per_row, after_stats),
            )
            && crate::specs::magsgn_read_bits_spec(before_ms, mn as nat).0.is_ok()
            && crate::specs::magsgn_read_bits_spec(after_ms, (mbits - mn) as nat)
                == (
                    Ok::<u64, crate::DecodeError>(next_buf),
                    crate::specs::magsgn_read_bits_spec(before_ms, mbits as nat).1,
                )
            && exp <= completed_u + 1
        }),
    {
        let eb = (quad.embedded_bit_mask & (1u8 << sample)) != 0u8;
        let ev = (quad.embedded_magnitude & (1u8 << sample)) != 0u8;
        let sx = (quad.x as nat + (sample >> 1u8) as nat) as u16;
        let sy = (quad.y as nat + (sample & 1u8) as nat) as u16;
        let idx = (sy as nat) * (width as nat) + (sx as nat);
        assert(idx < (width as nat) * (height as nat)) by (nonlinear_arith)
            requires sx < width, sy < height, idx == (sy as nat) * (width as nat) + (sx as nat);

        crate::specs::magsgn_read_bits_split(before_ms, mn as nat, (mbits - mn) as nat);
        assert(vstd::arithmetic::power2::pow2(0) == 1) by {
            vstd::arithmetic::power2::lemma2_to64();
        }
        crate::specs::magsgn_read_matches_numeric_payload(before_ms, mn, 0, 0, false, 0);
        assert((0u64 | (raw << 0u64)) == raw) by (bit_vector);
        crate::specs::ht_fast_center_matches_spec(raw, mn, ev, shift);

        fast_ht_empty_coeff();
        fast_ht_marked_coeff(mag, raw);
        let before_plane = crate::specs::compact_plane(width as usize, height as usize, before_words);
        let after_plane = crate::specs::compact_plane(width as usize, height as usize, after_words);
        let marked = crate::specs::tier1_mark_coefficient(
            before_plane, sx, sy,
            crate::specs::tier1_value_limbs(mag as nat), mag as nat, (raw & 1u64) != 0u64,
        );
        assert(marked.0.is_ok());
        assert(after_plane.coefficients =~= marked.1.coefficients);
        assert(after_plane == marked.1);
        assert(after_curr_exp.subrange(0, (quads_per_row + 1) as int) =~= if sample == 1 {
            before_curr_exp.subrange(0, (quads_per_row + 1) as int).update(
                col as int,
                if exp > before_curr_exp[col as int] { exp } else { before_curr_exp[col as int] },
            )
        } else if sample == 3 {
            before_curr_exp.subrange(0, (quads_per_row + 1) as int).update((col + 1) as int, exp)
        } else {
            before_curr_exp.subrange(0, (quads_per_row + 1) as int)
        });
    }
}

/// Register-local single-sample extractor for the branchless `sig == 0x0f` fast path.
#[allow(
    clippy::too_many_arguments,
    reason = "Always-inlined register-local sample step compiles to branchless straight-line code."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(30),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(words).len() == (width as nat) * (height as nat),
            old(words).len() <= 4096,
            quads_per_row <= 32,
            col < quads_per_row,
            sample < 4,
            1 <= completed_u <= 12,
            shift <= 30,
            quad@.x + 1 < width && quad@.y + 1 < height,
            quad@.significance == 0x0fu8,
            quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            idx == ((quad@.y as nat + (sample & 1u8) as nat) * (width as nat) + (quad@.x as nat + (sample >> 1u8) as nat)),
            idx < old(words).len(),
            old(words)[idx as int] == HT_COMPACT_EMPTY,
            completed_u <= *old(mbits) <= 64,
            *old(mbits) < 64 ==> (*old(mbuf) >> (*old(mbits) as u64)) == 0u64,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            old(magsgn).buf == *old(mbuf) && old(magsgn).bits == *old(mbits),
            scanned@ + 1 <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
        ensures
            final(words).len() == old(words).len(),
            result ==> (
                final(magsgn).wf(cleanup_len@, count@, scanned@ + 1)
                    && *final(mbits) + completed_u >= *old(mbits)
                    && *final(mbits) <= *old(mbits)
                    && (*final(mbits) < 64 ==> (*final(mbuf) >> (*final(mbits) as u64)) == 0u64)
                    && final(magsgn).buf == *final(mbuf) && final(magsgn).bits == *final(mbits)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + 1
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + 1
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + 1
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(words).len() && k != idx as int ==> final(words)[k] == old(words)[k])
                    && crate::specs::ht_plane_sample(
                        fast_plane_view(width, height, old(words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, sample,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            ),
    )
)]
#[inline(always)]
fn decode_sample_48_all_sig(
    words: &mut [u64],
    magsgn: &mut FastMagSgn<'_>,
    mbuf: &mut u64,
    mbits: &mut u8,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] width: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] height: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] quads_per_row: usize,
    col: usize,
    idx: usize,
    sample: u8,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastMagSgn::wf);
        assert(((emb_k >> sample) & 1u8) <= 1u8) by (bit_vector) requires sample < 4u8;
    }
    let mn = completed_u - ((emb_k >> sample) & 1);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((1u64 << (mn as u64)) >= 1u64) by (bit_vector) requires mn <= 12u8;
    }
    let raw = *mbuf & ((1_u64 << u64::from(mn)) - 1);
    let bin = (raw | (u64::from((emb_1 >> sample) & 1) << u64::from(mn))) | 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        let mb = *mbuf;
        assert(bin <= 0x1fffu64) by (bit_vector)
            requires sample < 4u8, mn <= 12u8, raw == (mb & sub(1u64 << (mn as u64), 1u64)),
                bin == ((raw | ((((emb_1 >> sample) & 1u8) as u64) << (mn as u64))) | 1u64);
    }
    let mag = ((bin + 2) << shift) >> 1;
    if mag > 0xffff_ffff {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost w_before = words@; let ghost ce_before = cur_exp@; }
    words[idx] = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1) << 39);
    if sample == 1 {
        let exp = (64 - bin.leading_zeros()) as u8;
        if exp > cur_exp[col] {
            cur_exp[col] = exp;
        }
    } else if sample == 3 {
        let exp = (64 - bin.leading_zeros()) as u8;
        cur_exp[col + 1] = exp;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(
            (0x0fu8 & (1u8 << sample)) != 0u8
                && (sample >> 1u8) <= 1u8 && (sample & 1u8) <= 1u8
                && (((emb_k >> sample) & 1u8) == if (emb_k & (1u8 << sample)) != 0u8 { 1u8 } else { 0u8 })
                && (((emb_1 >> sample) & 1u8) == if (emb_1 & (1u8 << sample)) != 0u8 { 1u8 } else { 0u8 })
                && ((1u64 << (mn as u64)) - 1u64) as u64 == crate::specs::low_mask_u64(mn)
                && ((((emb_1 >> sample) & 1u8) as u64) << (mn as u64))
                    == if (emb_1 & (1u8 << sample)) != 0u8 { 1u64 << (mn as u64) } else { 0u64 }
        ) by (bit_vector) requires sample < 4u8, mn <= 12u8;
        let g_exp = (64 - vstd::std_specs::bits::u64_leading_zeros(bin)) as u8;
        if sample == 1 {
            assert(cur_exp@ =~= ce_before.update(
                col as int,
                if g_exp > ce_before[col as int] { g_exp } else { ce_before[col as int] },
            ));
        }
        fast_sample_step_proof(
            width, height, w_before, words@, magsgn.ghost_state@, *mbuf, *mbits, prev_exp@, ce_before, cur_exp@,
            quads_per_row, magsgn.ghost_stats@, quad@, col, completed_u, shift, sample, mn, raw, mag, g_exp,
        );
        crate::specs::magsgn_read_bits_props(magsgn.ghost_state@, mn as nat);
        let old_b = *mbuf;
        let old_n = *mbits;
        if old_n - mn < 64 {
            assert(((old_b >> (mn as u64)) >> ((old_n - mn) as u64)) == 0u64) by (bit_vector)
                requires
                    mn <= 12u8, mn <= old_n, old_n <= 64u8,
                    sub(old_n as u64, mn as u64) < 64u64,
                    (old_n < 64u8 ==> (old_b >> (old_n as u64)) == 0u64);
        }
        magsgn.ghost_state = Ghost(crate::specs::magsgn_read_bits_spec(magsgn.ghost_state@, mn as nat).1);
        let st = magsgn.ghost_stats@;
        magsgn.ghost_stats = Ghost(super::Tier1PassStatistics {
            coefficients_scanned: (st.coefficients_scanned + 1) as u32,
            coding_symbols: (st.coding_symbols + 1) as u32,
            newly_significant: (st.newly_significant + 1) as u32,
            ..st
        });
    }
    *mbuf >>= u64::from(mn);
    *mbits -= mn;
    magsgn.buf = *mbuf;
    magsgn.bits = *mbits;
    true
}

/// Branchless `sig == 0x0f` specialization of the 48-bit single-refill quad fast path (#521).
#[allow(
    clippy::too_many_arguments,
    reason = "Register-local sig == 0x0f quad specialization avoids per-sample refills and branches."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(40),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(words).len() == (width as nat) * (height as nat),
            old(words).len() <= 4096,
            quads_per_row <= 32,
            col < quads_per_row,
            1 <= completed_u <= 12,
            shift <= 30,
            quad@.x == x && quad@.y == y && quad@.significance == 0x0fu8
                && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            x + 1 < width,
            y + 1 < height,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            old(magsgn).bits >= 4 * completed_u,
            scanned@ + 4 <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            old(words)[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(words)[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(words)[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            old(words)[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
        ensures
            final(words).len() == old(words).len(),
            result ==> (
                final(magsgn).wf(cleanup_len@, count@, scanned@ + 4)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + 4
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + 4
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + 4
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(words).len()
                        && k != (y as int * width as int + x as int)
                        && k != ((y as int + 1) * width as int + x as int)
                        && k != (y as int * width as int + x as int + 1)
                        && k != ((y as int + 1) * width as int + x as int + 1)
                        ==> final(words)[k] == old(words)[k])
                    && crate::specs::ht_plane_samples(
                        fast_plane_view(width, height, old(words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, 4,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            ),
    )
)]
#[inline(always)]
fn decode_quad_fast_48_all_sig(
    words: &mut [u64],
    magsgn: &mut FastMagSgn<'_>,
    prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    quads_per_row: usize,
    col: usize,
    x: u16,
    y: u16,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(magsgn.bits <= 64 && (magsgn.bits < 64 ==> (magsgn.buf >> (magsgn.bits as u64)) == 0u64)) by {
            reveal(FastMagSgn::wf);
        };
        assert((y as nat) * (width as nat) + (x as nat) < (width as nat) * (height as nat)
            && ((y as nat) + 1) * (width as nat) + (x as nat) + 1 < (width as nat) * (height as nat))
            by (nonlinear_arith)
            requires x + 1 < width, y + 1 < height;
        reveal_with_fuel(crate::specs::ht_plane_samples, 5);
        assert(
            (0u8 >> 1u8) == 0u8 && (0u8 & 1u8) == 0u8
                && (1u8 >> 1u8) == 0u8 && (1u8 & 1u8) == 1u8
                && (2u8 >> 1u8) == 1u8 && (2u8 & 1u8) == 0u8
                && (3u8 >> 1u8) == 1u8 && (3u8 & 1u8) == 1u8
        ) by (bit_vector);
    }
    let mut mbuf = magsgn.buf;
    let mut mbits = magsgn.bits;
    let w_usize = usize::from(width);
    let row0 = usize::from(y) * w_usize + usize::from(x);
    let row1 = row0 + w_usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(
            row1 == ((y as nat + 1) * (width as nat) + (x as nat))
                && row0 < row0 + 1
                && row0 + 1 < row1
                && row1 < row1 + 1
                && row1 + 1 < words.len()
        ) by (nonlinear_arith)
            requires
                row0 == (y as nat) * (width as nat) + (x as nat),
                row1 == row0 + (width as nat),
                x + 1 < width, y + 1 < height,
                words.len() == (width as nat) * (height as nat);
    }
    if !decode_sample_48_all_sig(
        words,
        magsgn,
        &mut mbuf,
        &mut mbits,
        prev_exp,
        cur_exp,
        width,
        height,
        quads_per_row,
        col,
        row0,
        0,
        emb_1,
        emb_k,
        completed_u,
        shift,
        #[cfg(verus_keep_ghost)]
        quad,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
        #[cfg(verus_keep_ghost)]
        scanned,
    ) {
        return false;
    }
    if !decode_sample_48_all_sig(
        words,
        magsgn,
        &mut mbuf,
        &mut mbits,
        prev_exp,
        cur_exp,
        width,
        height,
        quads_per_row,
        col,
        row1,
        1,
        emb_1,
        emb_k,
        completed_u,
        shift,
        #[cfg(verus_keep_ghost)]
        quad,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(scanned@ + 1)),
    ) {
        return false;
    }
    if !decode_sample_48_all_sig(
        words,
        magsgn,
        &mut mbuf,
        &mut mbits,
        prev_exp,
        cur_exp,
        width,
        height,
        quads_per_row,
        col,
        row0 + 1,
        2,
        emb_1,
        emb_k,
        completed_u,
        shift,
        #[cfg(verus_keep_ghost)]
        quad,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(scanned@ + 2)),
    ) {
        return false;
    }
    decode_sample_48_all_sig(
        words,
        magsgn,
        &mut mbuf,
        &mut mbits,
        prev_exp,
        cur_exp,
        width,
        height,
        quads_per_row,
        col,
        row1 + 1,
        3,
        emb_1,
        emb_k,
        completed_u,
        shift,
        #[cfg(verus_keep_ghost)]
        quad,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(scanned@ + 3)),
    )
}

/// Register-local 4-sample sparse specialization of the 48-bit single-refill quad fast path (#521).
#[allow(
    clippy::too_many_arguments,
    reason = "Register-local quad path avoids per-sample refills."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(60),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(words).len() == (width as nat) * (height as nat),
            old(words).len() <= 4096,
            quads_per_row <= 32,
            col < quads_per_row,
            1 <= completed_u <= 12,
            shift <= 30,
            quad@.x == x && quad@.y == y && quad@.significance == sig
                && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            x + 1 < width,
            y + 1 < height,
            sig <= 15,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            old(magsgn).bits >= 4 * completed_u,
            scanned@ + 4 <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            old(words)[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(words)[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(words)[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            old(words)[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
        ensures
            final(words).len() == old(words).len(),
            result ==> (
                final(magsgn).wf(cleanup_len@, count@, scanned@ + 4)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + 4
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + 4
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + 4
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(words).len()
                        && k != (y as int * width as int + x as int)
                        && k != ((y as int + 1) * width as int + x as int)
                        && k != (y as int * width as int + x as int + 1)
                        && k != ((y as int + 1) * width as int + x as int + 1)
                        ==> final(words)[k] == old(words)[k])
                    && crate::specs::ht_plane_samples(
                        fast_plane_view(width, height, old(words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, 4,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            ),
    )
)]
#[inline(always)]
fn decode_quad_fast_48_sparse(
    words: &mut [u64],
    magsgn: &mut FastMagSgn<'_>,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] height: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] quads_per_row: usize,
    col: usize,
    x: u16,
    y: u16,
    sig: u8,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastMagSgn::wf);
        assert((y as nat) * (width as nat) + (x as nat) < (width as nat) * (height as nat)
            && ((y as nat) + 1) * (width as nat) + (x as nat) + 1 < (width as nat) * (height as nat))
            by (nonlinear_arith)
            requires x + 1 < width, y + 1 < height;
        reveal_with_fuel(crate::specs::ht_plane_samples, 1);
    }
    let mut mbuf = magsgn.buf;
    let mut mbits = magsgn.bits;
    let w_usize = usize::from(width);
    let row0 = usize::from(y) * w_usize + usize::from(x);
    let row1 = row0 + w_usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(row1 == ((y as nat + 1) * (width as nat) + (x as nat)) && row1 + 1 < words.len())
            by (nonlinear_arith)
            requires
                row0 == (y as nat) * (width as nat) + (x as nat),
                row1 == row0 + (width as nat),
                x + 1 < width, y + 1 < height,
                words.len() == (width as nat) * (height as nat);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut cur_ms = magsgn.ghost_state@;
        let ghost mut cur_stats = magsgn.ghost_stats@;
    }
    let mut s: u8 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                s <= 4,
                width > 0 && height > 0,
                words.len() == old(words).len(),
                words.len() == (width as nat) * (height as nat),
                words.len() <= 4096,
                w_usize == width as usize,
                row0 == (y as nat) * (width as nat) + (x as nat),
                row1 == row0 + (width as nat),
                row1 == (y as nat + 1) * (width as nat) + (x as nat),
                row1 + 1 < words.len(),
                quads_per_row <= 32,
                col < quads_per_row,
                1 <= completed_u <= 12,
                shift <= 30,
                quad@.x == x && quad@.y == y && quad@.significance == sig
                    && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
                x + 1 < width && y + 1 < height,
                sig <= 15,
                mbits <= 64,
                mbits >= (4 - s) * completed_u,
                mbits < 64 ==> (mbuf >> (mbits as u64)) == 0u64,
                cur_ms.input == magsgn.input@,
                cur_ms.next_byte <= magsgn.input.len(),
                cur_ms.has_byte ==> cur_ms.last_bit < 8,
                (cur_ms.has_byte && cur_ms.current_is_physical) ==> cur_ms.next_byte >= 1,
                (cur_ms.has_byte && !cur_ms.current_is_physical) ==> cur_ms.next_byte == magsgn.input.len(),
                cur_ms.physical_bits_read + cur_ms.fill_bits_read == cur_ms.work_units,
                cur_ms.work_units <= (scanned@ + s) * 32,
                cur_ms.maximum_work_units == magsgn.ghost_state@.maximum_work_units,
                crate::specs::magsgn_read_bits_spec(cur_ms, mbits as nat)
                    == (
                        Ok::<u64, crate::DecodeError>(mbuf),
                        crate::specs::magsgn_read_bits_spec(magsgn.ghost_state@, magsgn.bits as nat).1,
                    ),
                cur_stats.coefficients_scanned == scanned@ + s,
                cur_stats.coding_symbols <= scanned@ + s,
                cur_stats.newly_significant <= scanned@ + s,
                scanned@ + 4 <= count@,
                count@ <= 4096,
                s == 0 ==> words[row0 as int] == HT_COMPACT_EMPTY,
                s <= 1 ==> words[row1 as int] == HT_COMPACT_EMPTY,
                s <= 2 ==> words[(row0 + 1) as int] == HT_COMPACT_EMPTY,
                s <= 3 ==> words[(row1 + 1) as int] == HT_COMPACT_EMPTY,
                forall|k: int| 0 <= k < quads_per_row + 1 ==> cur_exp@[k] <= 33u8,
                forall|k: int| 0 <= k < words.len()
                    && k != row0 as int && k != row1 as int
                    && k != (row0 + 1) as int && k != (row1 + 1) as int
                    ==> words[k] == old(words)[k],
                crate::specs::ht_plane_samples(
                    fast_plane_view(width, height, old(words)@, magsgn.ghost_state@, prev_exp@, old(cur_exp)@, quads_per_row, magsgn.ghost_stats@),
                    quad@, width, height, col as nat, completed_u, (shift + 1) as u16, s as nat,
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(width, height, words@, cur_ms, prev_exp@, cur_exp@, quads_per_row, cur_stats),
                ),
            decreases 4 - s,
        )
    )]
    while s < 4 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(
                (s == 0u8 ==> ((s >> 1u8) == 0u8 && (s & 1u8) == 0u8))
                    && (s == 1u8 ==> ((s >> 1u8) == 0u8 && (s & 1u8) == 1u8))
                    && (s == 2u8 ==> ((s >> 1u8) == 1u8 && (s & 1u8) == 0u8))
                    && (s == 3u8 ==> ((s >> 1u8) == 1u8 && (s & 1u8) == 1u8))
            ) by (bit_vector) requires s < 4u8;
        }
        if (sig & (1_u8 << s)) != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(((emb_k >> s) & 1u8) <= 1u8) by (bit_vector) requires s < 4u8;
            }
            let mn = completed_u - ((emb_k >> s) & 1);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((1u64 << (mn as u64)) >= 1u64) by (bit_vector) requires mn <= 12u8;
            }
            let raw = mbuf & ((1_u64 << mn) - 1);
            let bin = (raw | (u64::from((emb_1 >> s) & 1) << mn)) | 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(bin <= 0x1fffu64) by (bit_vector)
                    requires s < 4u8, mn <= 12u8, raw == (mbuf & sub(1u64 << (mn as u64), 1u64)),
                        bin == ((raw | ((((emb_1 >> s) & 1u8) as u64) << (mn as u64))) | 1u64);
            }
            let mag = ((bin + 2) << shift) >> 1;
            if mag > 0xffff_ffff {
                return false;
            }
            let idx = if s == 0 {
                row0
            } else if s == 1 {
                row1
            } else if s == 2 {
                row0 + 1
            } else {
                row1 + 1
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost w_before = words@; let ghost ce_before = cur_exp@; }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(idx as nat == ((y as nat + (s & 1u8) as nat) * (width as nat) + (x as nat + (s >> 1u8) as nat)));
            }
            words[idx] = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1) << 39);
            let exp = if s == 1 || s == 3 {
                (64 - bin.leading_zeros()) as u8
            } else {
                0
            };
            if s == 1 {
                if exp > cur_exp[col] {
                    cur_exp[col] = exp;
                }
            } else if s == 3 {
                cur_exp[col + 1] = exp;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(
                    (((emb_k >> s) & 1u8) == if (emb_k & (1u8 << s)) != 0u8 { 1u8 } else { 0u8 })
                        && (((emb_1 >> s) & 1u8) == if (emb_1 & (1u8 << s)) != 0u8 { 1u8 } else { 0u8 })
                        && ((1u64 << (mn as u64)) - 1u64) as u64 == crate::specs::low_mask_u64(mn)
                        && ((((emb_1 >> s) & 1u8) as u64) << (mn as u64))
                            == if (emb_1 & (1u8 << s)) != 0u8 { 1u64 << (mn as u64) } else { 0u64 }
                ) by (bit_vector) requires s < 4u8, mn <= 12u8;
                assert(mbits >= completed_u && mbits - mn >= (4 - (s + 1)) * completed_u) by (nonlinear_arith)
                    requires s < 4u8, mbits >= (4 - s) * completed_u, mn <= completed_u;
                let g_exp = (64 - vstd::std_specs::bits::u64_leading_zeros(bin)) as u8;
                if s == 1 {
                    assert(cur_exp@ =~= ce_before.update(
                        col as int,
                        if g_exp > ce_before[col as int] { g_exp } else { ce_before[col as int] },
                    ));
                }
                fast_sample_step_proof(
                    width, height, w_before, words@, cur_ms, mbuf, mbits, prev_exp@, ce_before, cur_exp@,
                    quads_per_row, cur_stats, quad@, col, completed_u, shift, s, mn, raw, mag, g_exp,
                );
                crate::specs::magsgn_read_bits_props(cur_ms, mn as nat);
                let next_ms = crate::specs::magsgn_read_bits_spec(cur_ms, mn as nat).1;
                let old_mbuf = mbuf;
                let old_mbits = mbits;
                if old_mbits - mn < 64 {
                    assert(((old_mbuf >> (mn as u64)) >> ((old_mbits - mn) as u64)) == 0u64) by (bit_vector)
                        requires
                            mn <= 12u8, mn <= old_mbits, old_mbits <= 64u8,
                            sub(old_mbits as u64, mn as u64) < 64u64,
                            (old_mbits < 64u8 ==> (old_mbuf >> (old_mbits as u64)) == 0u64);
                }
                let next_stats = super::Tier1PassStatistics {
                    coefficients_scanned: (cur_stats.coefficients_scanned + 1) as u32,
                    coding_symbols: (cur_stats.coding_symbols + 1) as u32,
                    newly_significant: (cur_stats.newly_significant + 1) as u32,
                    ..cur_stats
                };
                fast_samples_extend(
                    fast_plane_view(width, height, old(words)@, magsgn.ghost_state@, prev_exp@, old(cur_exp)@, quads_per_row, magsgn.ghost_stats@),
                    fast_plane_view(width, height, w_before, cur_ms, prev_exp@, ce_before, quads_per_row, cur_stats),
                    fast_plane_view(width, height, words@, next_ms, prev_exp@, cur_exp@, quads_per_row, next_stats),
                    quad@, width, height, col, completed_u, shift, s,
                );
                cur_ms = next_ms;
                cur_stats = next_stats;
            }
            mbuf >>= u64::from(mn);
            mbits -= mn;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let next_stats = super::Tier1PassStatistics {
                    coefficients_scanned: (cur_stats.coefficients_scanned + 1) as u32,
                    ..cur_stats
                };
                fast_sample_skip_proof(
                    width, height, words@, cur_ms, prev_exp@, cur_exp@, quads_per_row,
                    cur_stats, quad@, col, completed_u, shift, s,
                );
                fast_samples_extend(
                    fast_plane_view(width, height, old(words)@, magsgn.ghost_state@, prev_exp@, old(cur_exp)@, quads_per_row, magsgn.ghost_stats@),
                    fast_plane_view(width, height, words@, cur_ms, prev_exp@, cur_exp@, quads_per_row, cur_stats),
                    fast_plane_view(width, height, words@, cur_ms, prev_exp@, cur_exp@, quads_per_row, next_stats),
                    quad@, width, height, col, completed_u, shift, s,
                );
                cur_stats = next_stats;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(mbits >= (4 - (s + 1)) * completed_u) by (nonlinear_arith)
                requires s < 4u8, mbits >= (4 - (s + 1)) * completed_u || mbits >= (4 - s) * completed_u;
        }
        s += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mbits < 64 {
            crate::specs::magsgn_read_bits_props(cur_ms, mbits as nat);
        }
        magsgn.ghost_state = Ghost(cur_ms);
        magsgn.ghost_stats = Ghost(cur_stats);
    }
    magsgn.buf = mbuf;
    magsgn.bits = mbits;
    true
}

/// 48-bit single-refill register-local quad fast path (#521) with branchless `sig == 0x0f` specialization.
#[allow(
    clippy::too_many_arguments,
    reason = "Register-local quad fast path avoids indirection and per-sample refills."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(words).len() == (width as nat) * (height as nat),
            old(words).len() <= 4096,
            quads_per_row <= 32,
            col < quads_per_row,
            1 <= completed_u <= 12,
            shift <= 30,
            quad@.x == x && quad@.y == y && quad@.significance == sig
                && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            x + 1 < width,
            y + 1 < height,
            sig <= 15,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            scanned@ + 4 <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            old(words)[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(words)[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(words)[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            old(words)[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
        ensures
            final(words).len() == old(words).len(),
            result ==> (
                final(magsgn).wf(cleanup_len@, count@, scanned@ + 4)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + 4
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + 4
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + 4
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(words).len()
                        && k != (y as int * width as int + x as int)
                        && k != ((y as int + 1) * width as int + x as int)
                        && k != (y as int * width as int + x as int + 1)
                        && k != ((y as int + 1) * width as int + x as int + 1)
                        ==> final(words)[k] == old(words)[k])
                    && crate::specs::ht_plane_samples(
                        fast_plane_view(width, height, old(words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, 4,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            ),
    )
)]
#[inline(always)]
fn decode_quad_fast_48(
    words: &mut [u64],
    magsgn: &mut FastMagSgn<'_>,
    prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    quads_per_row: usize,
    col: usize,
    x: u16,
    y: u16,
    sig: u8,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    if sig == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastMagSgn::wf);
            reveal_with_fuel(crate::specs::ht_plane_samples, 5);
            assert(
                (0u8 >> 1u8) == 0u8 && (0u8 & 1u8) == 0u8
                    && (1u8 >> 1u8) == 0u8 && (1u8 & 1u8) == 1u8
                    && (2u8 >> 1u8) == 1u8 && (2u8 & 1u8) == 0u8
                    && (3u8 >> 1u8) == 1u8 && (3u8 & 1u8) == 1u8
                    && (0u8 & (1u8 << 0u8)) == 0u8 && (0u8 & (1u8 << 1u8)) == 0u8
                    && (0u8 & (1u8 << 2u8)) == 0u8 && (0u8 & (1u8 << 3u8)) == 0u8
            ) by (bit_vector);
            let s0 = magsgn.ghost_stats@;
            magsgn.ghost_stats = Ghost(super::Tier1PassStatistics {
                coefficients_scanned: (s0.coefficients_scanned + 4) as u32,
                ..s0
            });
        }
        return true;
    }
    if magsgn.bits < 4 * completed_u
        && !magsgn.refill(
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            scanned,
        )
    {
        return false;
    }
    if sig == 0x0f {
        decode_quad_fast_48_all_sig(
            words,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            quads_per_row,
            col,
            x,
            y,
            emb_1,
            emb_k,
            completed_u,
            shift,
            #[cfg(verus_keep_ghost)]
            quad,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            scanned,
        )
    } else {
        decode_quad_fast_48_sparse(
            words,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            quads_per_row,
            col,
            x,
            y,
            sig,
            emb_1,
            emb_k,
            completed_u,
            shift,
            #[cfg(verus_keep_ghost)]
            quad,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            scanned,
        )
    }
}

/// General quad decoder handling boundary quads (`!has_x1 || !has_y1`) and `completed_u > 12`.
#[allow(
    clippy::too_many_arguments,
    reason = "Explicit state fields keep Verus invariants modular and fast."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(80),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(words).len() == (width as nat) * (height as nat),
            old(words).len() <= 4096,
            quads_per_row <= 32,
            col < quads_per_row,
            1 <= completed_u <= 32,
            shift <= 30,
            quad@.x == x && quad@.y == y && quad@.significance == sig
                && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            x < width && y < height,
            sig <= 15,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            scanned@ + (if x + 1 < width { 2nat } else { 1nat }) * (if y + 1 < height { 2nat } else { 1nat }) <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            old(words)[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            y + 1 < height ==> old(words)[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            x + 1 < width ==> old(words)[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            (x + 1 < width && y + 1 < height) ==> old(words)[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
        ensures
            final(words).len() == old(words).len(),
            result ==> ({
                let added: nat = (if x + 1 < width { 2nat } else { 1nat }) * (if y + 1 < height { 2nat } else { 1nat });
                final(magsgn).wf(cleanup_len@, count@, scanned@ + added)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + added
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + added
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + added
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(words).len()
                        && k != (y as int * width as int + x as int)
                        && (y + 1 >= height || k != ((y as int + 1) * width as int + x as int))
                        && (x + 1 >= width || k != (y as int * width as int + x as int + 1))
                        && (x + 1 >= width || y + 1 >= height || k != ((y as int + 1) * width as int + x as int + 1))
                        ==> final(words)[k] == old(words)[k])
                    && crate::specs::ht_plane_samples(
                        fast_plane_view(width, height, old(words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, 4,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            }),
    )
)]
#[inline]
fn decode_quad_general(
    words: &mut [u64],
    magsgn: &mut FastMagSgn<'_>,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] quads_per_row: usize,
    col: usize,
    x: u16,
    y: u16,
    sig: u8,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut cur_scanned = scanned@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastMagSgn::wf);
        reveal_with_fuel(crate::specs::ht_plane_samples, 1);
    }
    let mut s: u8 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                s <= 4,
                width > 0 && height > 0,
                words.len() == old(words).len(),
                words.len() == (width as nat) * (height as nat),
                words.len() <= 4096,
                quads_per_row <= 32,
                col < quads_per_row,
                1 <= completed_u <= 32,
                shift <= 30,
                quad@.x == x && quad@.y == y && quad@.significance == sig
                    && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
                x < width && y < height,
                sig <= 15,
                magsgn.wf(cleanup_len@, count@, cur_scanned),
                cur_scanned == scanned@
                    + (if s >= 1 { 1nat } else { 0nat })
                    + (if s >= 2 && y + 1 < height { 1nat } else { 0nat })
                    + (if s >= 3 && x + 1 < width { 1nat } else { 0nat })
                    + (if s >= 4 && x + 1 < width && y + 1 < height { 1nat } else { 0nat }),
                scanned@ + (if x + 1 < width { 2nat } else { 1nat }) * (if y + 1 < height { 2nat } else { 1nat }) <= count@,
                count@ == (width as nat) * (height as nat),
                magsgn.ghost_stats@.coefficients_scanned == cur_scanned,
                magsgn.ghost_stats@.coding_symbols <= cur_scanned,
                magsgn.ghost_stats@.newly_significant <= cur_scanned,
                forall|k: int| 0 <= k < quads_per_row + 1 ==> cur_exp@[k] <= 33u8,
                s == 0 ==> words[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
                (s <= 1 && y + 1 < height) ==> words[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
                (s <= 2 && x + 1 < width) ==> words[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
                (s <= 3 && x + 1 < width && y + 1 < height) ==> words[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
                forall|k: int| 0 <= k < words.len()
                    && k != (y as int * width as int + x as int)
                    && (y + 1 >= height || k != ((y as int + 1) * width as int + x as int))
                    && (x + 1 >= width || k != (y as int * width as int + x as int + 1))
                    && (x + 1 >= width || y + 1 >= height || k != ((y as int + 1) * width as int + x as int + 1))
                    ==> words[k] == old(words)[k],
                crate::specs::ht_plane_samples(
                    fast_plane_view(width, height, old(words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                    quad@, width, height, col as nat, completed_u, (shift + 1) as u16, s as nat,
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(width, height, words@, magsgn.view_state(), prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@),
                ),
            decreases 4 - s,
        )
    )]
    while s < 4 {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastMagSgn::wf);
            reveal_with_fuel(crate::specs::ht_plane_samples, 2);
            assert(
                (s == 0u8 ==> ((s >> 1u8) == 0u8 && (s & 1u8) == 0u8))
                    && (s == 1u8 ==> ((s >> 1u8) == 0u8 && (s & 1u8) == 1u8))
                    && (s == 2u8 ==> ((s >> 1u8) == 1u8 && (s & 1u8) == 0u8))
                    && (s == 3u8 ==> ((s >> 1u8) == 1u8 && (s & 1u8) == 1u8))
            ) by (bit_vector) requires s < 4u8;
        }
        let sx = x + u16::from(s >> 1);
        let sy = y + u16::from(s & 1);
        if sx < width && sy < height {
            if (sig & (1_u8 << s)) != 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(((emb_k >> s) & 1u8) <= 1u8) by (bit_vector) requires s < 4u8;
                }
                let mn = completed_u - ((emb_k >> s) & 1);
                if magsgn.bits < mn
                    && !magsgn.refill(
                        #[cfg(verus_keep_ghost)]
                        cleanup_len,
                        #[cfg(verus_keep_ghost)]
                        count,
                        #[cfg(verus_keep_ghost)]
                        verus_exec_expr!(Ghost(cur_scanned)),
                    )
                {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((1u64 << (mn as u64)) >= 1u64) by (bit_vector) requires mn <= 32u8;
                }
                let raw = magsgn.buf & ((1_u64 << mn) - 1);
                let bin = (raw | (u64::from((emb_1 >> s) & 1) << mn)) | 1;
                #[cfg(verus_keep_ghost)]
                proof! {
                    let mb = magsgn.buf;
                    assert(bin <= 0x1_ffff_ffffu64) by (bit_vector)
                        requires s < 4u8, mn <= 32u8, raw == (mb & sub(1u64 << (mn as u64), 1u64)),
                            bin == ((raw | ((((emb_1 >> s) & 1u8) as u64) << (mn as u64))) | 1u64);
                }
                let mag = ((bin + 2) << shift) >> 1;
                if mag > 0xffff_ffff {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((sy as nat) * (width as nat) + (sx as nat) < (width as nat) * (height as nat))
                        by (nonlinear_arith)
                        requires sx < width, sy < height;
                    assert(
                        (s == 0u8 ==> (sx == x && sy == y))
                            && (s == 1u8 ==> (sx == x && sy == y + 1))
                            && (s == 2u8 ==> (sx == x + 1 && sy == y))
                            && (s == 3u8 ==> (sx == x + 1 && sy == y + 1))
                    );
                    assert(
                        (s < 1u8 ==> (sy as nat) * (width as nat) + (sx as nat) != ((y as nat + 1) * (width as nat) + (x as nat)))
                            && (s < 2u8 && x + 1 < width ==> (sy as nat) * (width as nat) + (sx as nat) != ((y as nat) * (width as nat) + (x as nat + 1)))
                            && (s < 3u8 && x + 1 < width ==> (sy as nat) * (width as nat) + (sx as nat) != ((y as nat + 1) * (width as nat) + (x as nat + 1)))
                    ) by (nonlinear_arith)
                        requires
                            width > 0, height > 0,
                            s < 4u8,
                            x < width, y < height,
                            s == 0u8 ==> (sx == x && sy == y),
                            s == 1u8 ==> (sx == x && sy == y + 1),
                            s == 2u8 ==> (sx == x + 1 && sy == y),
                            s == 3u8 ==> (sx == x + 1 && sy == y + 1);
                }
                let idx = usize::from(sy) * usize::from(width) + usize::from(sx);
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost w_before = words@; let ghost ce_before = cur_exp@; }
                words[idx] = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1) << 39);
                let exp = if s == 1 || s == 3 {
                    (64 - bin.leading_zeros()) as u8
                } else {
                    0
                };
                if s == 1 {
                    if exp > cur_exp[col] {
                        cur_exp[col] = exp;
                    }
                } else if s == 3 {
                    cur_exp[col + 1] = exp;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(
                        (((emb_k >> s) & 1u8) == if (emb_k & (1u8 << s)) != 0u8 { 1u8 } else { 0u8 })
                            && (((emb_1 >> s) & 1u8) == if (emb_1 & (1u8 << s)) != 0u8 { 1u8 } else { 0u8 })
                            && ((1u64 << (mn as u64)) - 1u64) as u64 == crate::specs::low_mask_u64(mn)
                            && ((((emb_1 >> s) & 1u8) as u64) << (mn as u64))
                                == if (emb_1 & (1u8 << s)) != 0u8 { 1u64 << (mn as u64) } else { 0u64 }
                    ) by (bit_vector) requires s < 4u8, mn <= 32u8;
                    let g_exp = (64 - vstd::std_specs::bits::u64_leading_zeros(bin)) as u8;
                    if s == 1 {
                        assert(cur_exp@ =~= ce_before.update(
                            col as int,
                            if g_exp > ce_before[col as int] { g_exp } else { ce_before[col as int] },
                        ));
                    }
                    fast_sample_step_proof(
                        width, height, w_before, words@, magsgn.ghost_state@, magsgn.buf, magsgn.bits,
                        prev_exp@, ce_before, cur_exp@, quads_per_row, magsgn.ghost_stats@, quad@, col, completed_u,
                        shift, s, mn, raw, mag, g_exp,
                    );
                    crate::specs::magsgn_read_bits_props(magsgn.ghost_state@, mn as nat);
                    let old_buf = magsgn.buf;
                    let old_bits = magsgn.bits;
                    if old_bits - mn < 64 {
                        assert(((old_buf >> (mn as u64)) >> ((old_bits - mn) as u64)) == 0u64) by (bit_vector)
                            requires
                                mn <= 32u8, mn <= old_bits, old_bits <= 64u8,
                                sub(old_bits as u64, mn as u64) < 64u64,
                                (old_bits < 64u8 ==> (old_buf >> (old_bits as u64)) == 0u64);
                    }
                    magsgn.ghost_state = Ghost(crate::specs::magsgn_read_bits_spec(magsgn.ghost_state@, mn as nat).1);
                    let st = magsgn.ghost_stats@;
                    magsgn.ghost_stats = Ghost(super::Tier1PassStatistics {
                        coefficients_scanned: (st.coefficients_scanned + 1) as u32,
                        coding_symbols: (st.coding_symbols + 1) as u32,
                        newly_significant: (st.newly_significant + 1) as u32,
                        ..st
                    });
                }
                magsgn.buf >>= u64::from(mn);
                magsgn.bits -= mn;
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let st = magsgn.ghost_stats@;
                    magsgn.ghost_stats = Ghost(super::Tier1PassStatistics {
                        coefficients_scanned: (st.coefficients_scanned + 1) as u32,
                        ..st
                    });
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                cur_scanned = cur_scanned + 1;
            }
        }
        s += 1;
    }
    true
}

// ============================================================================
// Single-Pass Fused Quad-Row & Codeblock Entry
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {
    spec fn pat_matches_seq(arr: Seq<u8>, seq: Seq<u8>, qpr: usize) -> bool {
        arr.len() == 36
            && seq.len() == qpr
            && qpr <= 32
            && arr[0] == 0u8
            && arr[(qpr + 1) as int] == 0u8
            && forall|i: int| 0 <= i < qpr ==> arr[i + 1] == seq[i]
    }

    spec fn words_unvisited_empty(
        words: Seq<u64>,
        width: u16,
        height: u16,
        row: usize,
        col: usize,
    ) -> bool {
        words.len() == (width as nat) * (height as nat)
            && width > 0
            && forall|k: int|
                0 <= k < words.len()
                    && (k / (width as int) >= 2 * row + 2
                        || (k / (width as int) >= 2 * row && k % (width as int) >= 2 * col))
                ==> #[trigger] words[k] == HT_COMPACT_EMPTY
    }

    spec fn scanned_before(width: u16, height: u16, row: usize, col: usize) -> nat {
        let rows_above = if 2 * row <= height { (2 * row) as nat } else { height as nat };
        let row_h = if 2 * row + 2 <= height {
            2nat
        } else if 2 * row < height {
            1nat
        } else {
            0nat
        };
        let cols_left = if 2 * col <= width { (2 * col) as nat } else { width as nat };
        rows_above * (width as nat) + row_h * cols_left
    }

    #[verifier::spinoff_prover]
    proof fn scanned_before_props(width: u16, height: u16, row: usize, col: usize)
        requires
            width > 0 && height > 0,
            2 * row < height,
            col < (width as nat + 1) / 2,
        ensures ({
            let x = (col * 2) as u16;
            let y = (row * 2) as u16;
            let added: nat = (if x + 1 < width { 2nat } else { 1nat })
                * (if y + 1 < height { 2nat } else { 1nat });
            scanned_before(width, height, row, col) + added
                == scanned_before(width, height, row, (col + 1) as usize)
                && scanned_before(width, height, row, (col + 1) as usize) <= (width as nat) * (height as nat)
        }),
    {
        assert(2 * col < width);
        let x = (col * 2) as u16;
        let y = (row * 2) as u16;
        let row_h: nat = if y + 1 < height { 2nat } else { 1nat };
        let col_w: nat = if x + 1 < width { 2nat } else { 1nat };
        assert(scanned_before(width, height, row, col) == (2 * row) * (width as nat) + row_h * (2 * col));
        assert(scanned_before(width, height, row, (col + 1) as usize)
            == (2 * row) * (width as nat) + row_h * (2 * col + col_w));
        assert((2 * row) * (width as nat) + row_h * (2 * col + col_w) <= (width as nat) * (height as nat))
            by (nonlinear_arith)
            requires
                2 * row + row_h <= height,
                2 * col + col_w <= width,
                row_h >= 1, col_w >= 1;
    }

    #[verifier::spinoff_prover]
    proof fn emit_and_quad_step_proof(
        width: u16,
        height: u16,
        quads_per_row: usize,
        row: usize,
        col: usize,
        maximum_u: u8,
        sig: u8,
        u_val: u8,
        word: u16,
        ctx: u8,
        initial: bool,
        readers: crate::specs::HtCleanupReaderState,
        quads: Seq<super::HtQuadMetadata>,
        significant: u16,
    )
        requires
            width > 0 && height > 0,
            (width as nat) * (height as nat) <= 4096,
            quads_per_row == (width as nat + 1) / 2,
            col < quads_per_row,
            2 * row < height,
            u_val <= maximum_u,
            sig == ((word >> 4u16) & 0x0fu16) as u8,
            (col * 2 + 1 >= width) ==> (sig & 0x0cu8) == 0u8,
            (row * 2 + 1 >= height) ==> (sig & 0x0au8) == 0u8,
            significant <= scanned_before(width, height, row, col),
            readers.work_units < readers.maximum_work_units,
        ensures ({
            let input = crate::specs::HtMetadataQuadInput {
                index: col, row, width, height, maximum_u, word, context: ctx,
                significance: sig, u_value: u_val, initial,
            };
            let emit = crate::specs::ht_metadata_emit(readers, quads, significant, input);
            let added_sig: nat = (if (sig & 1u8) != 0 { 1nat } else { 0nat })
                + (if (sig & 2u8) != 0 { 1nat } else { 0nat })
                + (if (sig & 4u8) != 0 { 1nat } else { 0nat })
                + (if (sig & 8u8) != 0 { 1nat } else { 0nat });
            let q = super::HtQuadMetadata {
                x: (col * 2) as u16, y: (row * 2) as u16, context: ctx, initial_row: initial,
                significance: sig,
                embedded_magnitude: ((word >> 8u16) & 0x0fu16) as u8,
                embedded_bit_mask: ((word >> 12u16) & 0x0fu16) as u8,
                u_offset: word & 8u16 != 0, u_base: u_val,
                codeword_bits: (word & 7u16) as u8,
            };
            emit.0.is_ok()
                && emit.1 == crate::specs::ht_cleanup_reader_tick(readers).1
                && emit.2 == quads.push(q)
                && emit.3 == significant + added_sig
                && emit.3 <= scanned_before(width, height, row, (col + 1) as usize)
        }),
    {
        reveal_with_fuel(crate::specs::ht_metadata_samples, 5);
        scanned_before_props(width, height, row, col);
        assert(col * 2 < width && row * 2 < height);
        assert(crate::specs::ht_quad_origin_valid((col * 2) as nat, (row * 2) as nat, width as nat, height as nat));
        assert(
            (0u8 >> 1u8) == 0u8 && (0u8 & 1u8) == 0u8
                && (1u8 >> 1u8) == 0u8 && (1u8 & 1u8) == 1u8
                && (2u8 >> 1u8) == 1u8 && (2u8 & 1u8) == 0u8
                && (3u8 >> 1u8) == 1u8 && (3u8 & 1u8) == 1u8
                && ((sig & 1u8) == (sig & (1u8 << 0u8)))
                && ((sig & 2u8) == (sig & (1u8 << 1u8)))
                && ((sig & 4u8) == (sig & (1u8 << 2u8)))
                && ((sig & 8u8) == (sig & (1u8 << 3u8)))
                && ((sig & 0x0cu8) == 0u8 ==> (sig & (1u8 << 2u8)) == 0u8 && (sig & (1u8 << 3u8)) == 0u8)
                && ((sig & 0x0au8) == 0u8 ==> (sig & (1u8 << 1u8)) == 0u8 && (sig & (1u8 << 3u8)) == 0u8)
        ) by (bit_vector);
    }
}

/// Emit one quad (validate u_base & bounds, compute completed_u, decode MagSgn into `words`).
#[allow(
    clippy::too_many_arguments,
    reason = "Single-pass quad emitter links metadata and MagSgn directly on stack state."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(80),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(words).len() == (width as nat) * (height as nat),
            old(words).len() <= 4096,
            count@ == (width as nat) * (height as nat),
            quads_per_row == (width as nat + 1) / 2,
            quads_per_row <= 32,
            col < quads_per_row,
            2 * row < height,
            1 <= maximum_u <= 32,
            shift <= 30,
            u_val >= 1,
            sig == ((word >> 4u16) & 0x0fu16) as u8,
            initial == (row == 0),
            old(readers).wf(cleanup_len@, count@),
            old(readers).ghost_ticks@ < count@ * 2,
            old(magsgn).wf(cleanup_len@, count@, scanned_before(width, height, row, col)),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned_before(width, height, row, col),
            old(magsgn).ghost_stats@.coding_symbols <= scanned_before(width, height, row, col),
            old(magsgn).ghost_stats@.newly_significant <= scanned_before(width, height, row, col),
            old(readers).ghost_significant@ <= scanned_before(width, height, row, col),
            words_unvisited_empty(old(words)@, width, height, row, col),
            forall|k: int| 0 <= k < quads_per_row + 1 ==> prev_exp@[k] <= 33u8,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
            col == 0 ==> forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] == 0u8,
            old(readers).ghost_quads@.len() == row * quads_per_row + col,
            col > 0 ==> crate::specs::ht_plane_quads(
                plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                quads_per_row as nat, old(readers).ghost_quads@.len(),
            ) == (
                Ok::<(), crate::DecodeError>(()),
                fast_plane_view(width, height, old(words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
            ),
            col == 0 ==> (
                start_cur_exp@.len() == quads_per_row + 1
                && crate::specs::ht_plane_quads(
                    plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                    quads_per_row as nat, old(readers).ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    crate::specs::HtPlaneState {
                        current: start_cur_exp@,
                        ..fast_plane_view(width, height, old(words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@)
                    },
                )
            ),
        ensures
            final(words).len() == old(words).len(),
            result ==> ({
                let input = crate::specs::HtMetadataQuadInput {
                    index: col, row, width, height, maximum_u, word, context: ctx,
                    significance: sig, u_value: u_val, initial,
                };
                let emit = crate::specs::ht_metadata_emit(
                    old(readers).view_state(), old(readers).ghost_quads@, old(readers).ghost_significant@, input,
                );
                let next_scanned = scanned_before(width, height, row, (col + 1) as usize);
                emit.0 == Ok::<(), crate::DecodeError>(())
                    && final(readers).wf(cleanup_len@, count@)
                    && final(readers).view_state() == emit.1
                    && final(readers).ghost_ticks@ == old(readers).ghost_ticks@ + 1
                    && final(readers).ghost_quads@ == emit.2
                    && final(readers).ghost_meta_prev@ == old(readers).ghost_meta_prev@
                    && final(readers).ghost_significant@ == emit.3
                    && final(readers).ghost_significant@ <= next_scanned
                    && final(magsgn).wf(cleanup_len@, count@, next_scanned)
                    && final(magsgn).ghost_stats@.coefficients_scanned == next_scanned
                    && final(magsgn).ghost_stats@.coding_symbols <= next_scanned
                    && final(magsgn).ghost_stats@.newly_significant <= next_scanned
                    && words_unvisited_empty(final(words)@, width, height, row, (col + 1) as usize)
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (col + 1 < quads_per_row ==> crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    ))
                    && (col + 1 == quads_per_row ==> crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(words)@, final(magsgn).view_state(), final(cur_exp)@, prev_exp@, quads_per_row, final(magsgn).ghost_stats@),
                    ))
            }),
    )
)]
#[inline(always)]
fn emit_and_decode_quad(
    words: &mut [u64],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] readers: &mut FastCleanupReaders<
        '_,
    >,
    magsgn: &mut FastMagSgn<'_>,
    prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    quads_per_row: usize,
    row: usize,
    col: usize,
    maximum_u: u8,
    shift: u8,
    word: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] ctx: u8,
    sig: u8,
    u_val: u8,
    initial: bool,
    #[cfg(verus_keep_ghost)] plane_start: Ghost<crate::specs::HtPlaneState>,
    #[cfg(verus_keep_ghost)] start_cur_exp: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
) -> bool {
    if u_val > maximum_u {
        return false;
    }
    let x = (col * 2) as u16;
    let y = (row * 2) as u16;
    let has_x1 = x + 1 < width;
    let has_y1 = y + 1 < height;
    if !has_x1 && (sig & 0x0c) != 0 {
        return false;
    }
    if !has_y1 && (sig & 0x0a) != 0 {
        return false;
    }

    let completed_u = if initial {
        u_val
    } else {
        let e = if prev_exp[col] > prev_exp[col + 1] {
            prev_exp[col]
        } else {
            prev_exp[col + 1]
        };
        let gamma = (sig & sig.wrapping_sub(1)) != 0;
        let kappa = if gamma && e > 2 { e - 2 } else { 0 };
        let cu = u_val + kappa;
        if cu > maximum_u {
            return false;
        }
        cu
    };

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost new_quad = super::HtQuadMetadata {
            x, y, context: ctx, initial_row: initial, significance: sig,
            embedded_magnitude: ((word >> 8u16) & 0x0fu16) as u8,
            embedded_bit_mask: ((word >> 12u16) & 0x0fu16) as u8,
            u_offset: word & 8u16 != 0, u_base: u_val,
            codeword_bits: (word & 7u16) as u8,
        };
        let ghost before_quads = readers.ghost_quads@;
        let ghost before_scanned = scanned_before(width, height, row, col);
    }

    let emb_1 = ((word >> 8) & 0x0f) as u8;
    let emb_k = ((word >> 12) & 0x0f) as u8;
    #[cfg(verus_keep_ghost)]
    proof! {
        scanned_before_props(width, height, row, col);
        assert(sig <= 15u8) by (bit_vector) requires sig == ((word >> 4u16) & 0x0fu16) as u8;
        assert(y * width + x < width * height) by (nonlinear_arith)
            requires x < width, y < height;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            (y as int) * (width as int) + (x as int), width as int, y as int, x as int,
        );
        if has_y1 {
            assert((y + 1) * width + x < width * height) by (nonlinear_arith)
                requires x < width, y + 1 < height;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                ((y + 1) as int) * (width as int) + (x as int), width as int, (y + 1) as int, x as int,
            );
        }
        if has_x1 {
            assert(y * width + (x + 1) < width * height) by (nonlinear_arith)
                requires x + 1 < width, y < height;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                (y as int) * (width as int) + ((x + 1) as int), width as int, y as int, (x + 1) as int,
            );
        }
        if has_x1 && has_y1 {
            assert((y + 1) * width + (x + 1) < width * height) by (nonlinear_arith)
                requires x + 1 < width, y + 1 < height;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                ((y + 1) as int) * (width as int) + ((x + 1) as int), width as int, (y + 1) as int, (x + 1) as int,
            );
        }
    }
    let ok = if completed_u <= 12 && has_x1 && has_y1 {
        decode_quad_fast_48(
            words,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            quads_per_row,
            col,
            x,
            y,
            sig,
            emb_1,
            emb_k,
            completed_u,
            shift,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(new_quad)),
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(before_scanned)),
        )
    } else {
        decode_quad_general(
            words,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            quads_per_row,
            col,
            x,
            y,
            sig,
            emb_1,
            emb_k,
            completed_u,
            shift,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(new_quad)),
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(before_scanned)),
        )
    };
    if !ok {
        return false;
    }

    #[cfg(verus_keep_ghost)]
    readers.record_emit_quad(
        width,
        height,
        quads_per_row,
        row,
        col,
        maximum_u,
        sig,
        u_val,
        word,
        ctx,
        initial,
        cleanup_len,
        count,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        // Prove ht_plane_quads advances by 1!
        let k = before_quads.len();
        crate::specs::ht_plane_quads_prefix_indep(
            plane_start@, before_quads, readers.ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
            quads_per_row as nat, k,
        );
        reveal_with_fuel(crate::specs::ht_plane_quads, 2);
        assert(k == quads_per_row * row + col) by (nonlinear_arith)
            requires k == row * quads_per_row + col;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(row as int, col as int, quads_per_row as int);
        vstd::arithmetic::div_mod::lemma_small_mod(col as nat, quads_per_row as nat);
        assert((k as int) % (quads_per_row as int) == col as int);
        if col == 0 {
            assert(old(cur_exp)@.subrange(0, (quads_per_row + 1) as int)
                =~= Seq::new((quads_per_row + 1) as nat, |_i: int| 0u8));
            assert(Seq::new(start_cur_exp@.len(), |_i: int| 0u8)
                =~= old(cur_exp)@.subrange(0, (quads_per_row + 1) as int));
        }
        assert((sig & 0xf0u8) == 0u8) by (bit_vector) requires sig == ((word >> 4u16) & 0x0fu16) as u8;
        assert forall|ki: int|
            0 <= ki < words.len()
                && (ki / (width as int) >= 2 * row + 2
                    || (ki / (width as int) >= 2 * row && ki % (width as int) >= 2 * (col + 1)))
            implies #[trigger] words@[ki] == HT_COMPACT_EMPTY by {
            let ky = ki / (width as int);
            let kx = ki % (width as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ki, width as int);
            assert(ki == ky * (width as int) + kx);
            assert(ki != (y as int * width as int + x as int));
            if has_y1 { assert(ki != ((y as int + 1) * width as int + x as int)); }
            if has_x1 { assert(ki != (y as int * width as int + x as int + 1)); }
            if has_x1 && has_y1 { assert(ki != ((y as int + 1) * width as int + x as int + 1)); }
            assert(words@[ki] == old(words)@[ki]);
        }
    }
    true
}

#[allow(
    clippy::too_many_arguments,
    reason = "Single-quad VLC context + word decode helper."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(30),
    verus_spec(result =>
        requires
            count@ <= 4096,
            quads_per_row <= 32,
            col < quads_per_row,
            *old(left_ctx) <= 7,
            old(readers).wf(cleanup_len@, count@),
            old(readers).vlc_bits >= 7 || old(readers).vlc_remaining == 0,
            old(readers).ghost_ticks@ < count@ * 2,
            old(readers).view_state().mel_events < count@ * 2,
            pat_matches_seq(prev_pat@, old(readers).ghost_meta_prev@, quads_per_row),
            pat_matches_seq(old(cur_pat)@, old(cur_pat_seq)@, quads_per_row),
        ensures match result {
            None => true,
            Some((word, ctx, sig)) => ({
                let exp_ctx = crate::specs::ht_metadata_context(
                    old(readers).ghost_meta_prev@, *old(left_ctx), col as nat, initial,
                );
                ctx == exp_ctx
                    && sig == ((word >> 4u16) & 0x0fu16) as u8
                    && sig <= 15u8
                    && *final(left_ctx) == crate::specs::ht_metadata_left(sig, initial)
                    && *final(left_ctx) <= 7
                    && final(cur_pat_seq)@ == old(cur_pat_seq)@.update(col as int, sig)
                    && pat_matches_seq(final(cur_pat)@, final(cur_pat_seq)@, quads_per_row)
                    && final(readers).wf(cleanup_len@, count@)
                    && final(readers).vlc_bits + 7 >= old(readers).vlc_bits
                    && final(readers).vlc_remaining == old(readers).vlc_remaining
                    && final(readers).ghost_meta_prev@ == old(readers).ghost_meta_prev@
                    && final(readers).ghost_quads@ == old(readers).ghost_quads@
                    && final(readers).ghost_significant@ == old(readers).ghost_significant@
                    && final(readers).ghost_ticks@ == old(readers).ghost_ticks@ + 1
                    && final(readers).view_state().mel_events <= old(readers).view_state().mel_events + 1
                    && crate::specs::raw_quad_word(
                        old(readers).view_state(),
                        crate::tier1::ht_vlc_table_view(initial),
                        ctx,
                    ) == (Ok::<u16, crate::DecodeError>(word), final(readers).view_state())
            }),
        },
    )
)]
#[inline(always)]
fn decode_pair_member(
    readers: &mut FastCleanupReaders<'_>,
    prev_pat: &[u8; 36],
    cur_pat: &mut [u8; 36],
    left_ctx: &mut u8,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] quads_per_row: usize,
    col: usize,
    initial: bool,
    #[cfg(verus_keep_ghost)] cur_pat_seq: &mut Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
) -> Option<(u16, u8, u8)> {
    let ctx = if initial {
        *left_ctx
    } else {
        let nw = prev_pat[col];
        let n = prev_pat[col + 1];
        let ne = prev_pat[col + 2];
        let c = (*left_ctx & 2) | (((nw >> 3) | (n >> 1)) & 1) | (((n >> 1) | (ne << 1)) & 4);
        #[cfg(verus_keep_ghost)]
        proof! {
            let lc = *left_ctx;
            assert(c == crate::specs::ht_noninitial_vlc_context(lc, nw, n, ne)) by (bit_vector)
                requires c == ((lc & 2u8) | (((nw >> 3u8) | (n >> 1u8)) & 1u8) | (((n >> 1u8) | (ne << 1u8)) & 4u8));
        }
        c
    };
    let word = readers.decode_quad_word(
        initial,
        ctx,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
    )?;
    let sig = ((word >> 4) & 0x0f) as u8;
    cur_pat[col + 1] = sig;
    *left_ctx = if initial {
        (sig & 0x01) | ((sig & 0x0e) >> 1)
    } else if (sig & 0x0c) != 0 {
        2
    } else {
        0
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let lc = *left_ctx;
        assert(sig <= 15u8 && lc <= 7u8 && lc == crate::specs::ht_metadata_left(sig, initial)) by (bit_vector)
            requires sig == ((word >> 4u16) & 0x0fu16) as u8,
                lc == if initial { (sig & 1u8) | ((sig & 0x0eu8) >> 1u8) }
                    else if (sig & 0x0cu8) != 0u8 { 2u8 } else { 0u8 };
        *cur_pat_seq = Ghost(cur_pat_seq@.update(col as int, sig));
        assert(pat_matches_seq(cur_pat@, cur_pat_seq@, quads_per_row));
    }
    Some((word, ctx, sig))
}

type FastPairWords = (u16, u8, u8, u16, u8, u8, [u8; 2]);

#[allow(
    clippy::too_many_arguments,
    reason = "Single-pass quad-pair VLC/UVLC metadata step."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(40),
    verus_spec(result =>
        requires
            count@ <= 4096,
            quads_per_row <= 32,
            (row + 1) * quads_per_row <= count@,
            pair % 2 == 0,
            pair < quads_per_row,
            *old(left_ctx) <= 7,
            old(readers).wf(cleanup_len@, count@),
            old(readers).ghost_ticks@ == 2 * (row * quads_per_row + pair),
            old(readers).view_state().mel_events <= 2 * (row * quads_per_row + pair),
            pat_matches_seq(prev_pat@, old(readers).ghost_meta_prev@, quads_per_row),
            pat_matches_seq(old(cur_pat)@, old(cur_pat_seq)@, quads_per_row),
        ensures match result {
            None => true,
            Some((w0, ctx0, sig0, w1, ctx1, sig1, u_vals)) => ({
                let has_q1 = pair + 1 < quads_per_row;
                let next_q = if pair + 2 <= quads_per_row { (pair + 2) as usize } else { quads_per_row };
                let words_out = crate::specs::raw_metadata_words(
                    old(readers).view_state(), old(cur_pat_seq)@, *old(left_ctx),
                    old(readers).ghost_meta_prev@, pair as nat, initial,
                );
                let u_out = crate::specs::raw_metadata_u_values(words_out.1, seq![w0, w1], initial);
                *final(left_ctx) <= 7
                    && sig0 == ((w0 >> 4u16) & 0x0fu16) as u8
                    && sig1 == ((w1 >> 4u16) & 0x0fu16) as u8
                    && (!has_q1 ==> w1 == 0u16 && ctx1 == 0u8 && sig1 == 0u8)
                    && u_vals[0] >= 1 && u_vals[1] >= 1
                    && final(readers).wf(cleanup_len@, count@)
                    && final(readers).ghost_meta_prev@ == old(readers).ghost_meta_prev@
                    && final(readers).ghost_quads@ == old(readers).ghost_quads@
                    && final(readers).ghost_significant@ == old(readers).ghost_significant@
                    && final(readers).ghost_ticks@ == 2 * (row * quads_per_row + pair) + (if has_q1 { 2nat } else { 1nat })
                    && final(readers).view_state().mel_events <= 2 * (row * quads_per_row + next_q)
                    && pat_matches_seq(final(cur_pat)@, final(cur_pat_seq)@, quads_per_row)
                    && final(cur_pat_seq)@[pair as int] == sig0
                    && (has_q1 ==> final(cur_pat_seq)@[(pair + 1) as int] == sig1)
                    && words_out.0 == Ok::<(Seq<u16>, Seq<u8>), crate::DecodeError>((seq![w0, w1], seq![ctx0, ctx1]))
                    && words_out.2 == final(cur_pat_seq)@
                    && words_out.3 == *final(left_ctx)
                    && u_out == (Ok::<[u8; 2], crate::DecodeError>(u_vals), final(readers).view_state())
            }),
        },
    )
)]
#[inline(always)]
fn decode_fast_ht_pair_words(
    readers: &mut FastCleanupReaders<'_>,
    prev_pat: &[u8; 36],
    cur_pat: &mut [u8; 36],
    left_ctx: &mut u8,
    quads_per_row: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] row: usize,
    pair: usize,
    initial: bool,
    #[cfg(verus_keep_ghost)] cur_pat_seq: &mut Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
) -> Option<FastPairWords> {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(row * quads_per_row + pair < (row + 1) * quads_per_row) by (nonlinear_arith)
            requires pair < quads_per_row;
        if pair + 1 < quads_per_row {
            assert(row * quads_per_row + pair + 1 < (row + 1) * quads_per_row) by (nonlinear_arith)
                requires pair + 1 < quads_per_row;
        }
    }
    if readers.vlc_bits < 32 {
        readers.refill_vlc(
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        );
    }

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost r0 = readers.view_state();
        let ghost cur0 = cur_pat_seq@;
        let ghost left0 = *left_ctx;
    }

    let (w0, ctx0, sig0) = decode_pair_member(
        readers,
        prev_pat,
        cur_pat,
        left_ctx,
        quads_per_row,
        pair,
        initial,
        #[cfg(verus_keep_ghost)]
        cur_pat_seq,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
    )?;

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost r1 = readers.view_state();
        let ghost cur1 = cur_pat_seq@;
        let ghost left1 = *left_ctx;
    }

    let has_q1 = pair + 1 < quads_per_row;
    let (w1, ctx1, sig1) = if has_q1 {
        decode_pair_member(
            readers,
            prev_pat,
            cur_pat,
            left_ctx,
            quads_per_row,
            pair + 1,
            initial,
            #[cfg(verus_keep_ghost)]
            cur_pat_seq,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        )?
    } else {
        (0_u16, 0_u8, 0_u8)
    };

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(((0u16 >> 4u16) & 0x0fu16) as u8 == 0u8) by (bit_vector);
        crate::specs::lemma_raw_metadata_words_combine(
            r0, r1, readers.view_state(),
            cur0, cur1, cur_pat_seq@,
            left0, left1, *left_ctx,
            readers.ghost_meta_prev@, pair as nat, initial,
            w0, ctx0, sig0, w1, ctx1, sig1,
        );
    }

    let u_vals = readers.decode_u_pair(
        w0,
        w1,
        initial,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
    )?;

    Some((w0, ctx0, sig0, w1, ctx1, sig1, u_vals))
}

#[allow(
    clippy::too_many_arguments,
    reason = "Single-pass quad-pair step operates directly on stack arrays."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(40),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(words).len() == (width as nat) * (height as nat),
            old(words).len() <= 4096,
            count@ == (width as nat) * (height as nat),
            quads_per_row == (width as nat + 1) / 2,
            quads_per_row <= 32,
            2 * row < height,
            (row + 1) * quads_per_row <= count@,
            initial == (row == 0),
            1 <= maximum_u <= 32,
            shift <= 30,
            pair % 2 == 0,
            pair < quads_per_row,
            *old(left_ctx) <= 7,
            start_cur_exp@.len() == quads_per_row + 1,
            old(readers).wf(cleanup_len@, count@),
            old(readers).ghost_ticks@ == 2 * (row * quads_per_row + pair),
            old(readers).view_state().mel_events <= 2 * (row * quads_per_row + pair),
            old(readers).ghost_quads@.len() == row * quads_per_row + pair,
            old(magsgn).wf(cleanup_len@, count@, scanned_before(width, height, row, pair)),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned_before(width, height, row, pair),
            old(magsgn).ghost_stats@.coding_symbols <= scanned_before(width, height, row, pair),
            old(magsgn).ghost_stats@.newly_significant <= scanned_before(width, height, row, pair),
            old(readers).ghost_significant@ <= scanned_before(width, height, row, pair),
            words_unvisited_empty(old(words)@, width, height, row, pair),
            pat_matches_seq(prev_pat@, old(readers).ghost_meta_prev@, quads_per_row),
            pat_matches_seq(old(cur_pat)@, old(cur_pat_seq)@, quads_per_row),
            forall|k: int| 0 <= k < quads_per_row + 1 ==> prev_exp@[k] <= 33u8,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
            pair == 0 ==> forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] == 0u8,
            pair == 0 ==> crate::specs::ht_plane_quads(
                plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                quads_per_row as nat, old(readers).ghost_quads@.len(),
            ) == (
                Ok::<(), crate::DecodeError>(()),
                crate::specs::HtPlaneState {
                    current: start_cur_exp@,
                    ..fast_plane_view(
                        width, height, old(words)@, old(magsgn).view_state(),
                        prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@,
                    )
                },
            ),
            pair > 0 ==> crate::specs::ht_plane_quads(
                plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                quads_per_row as nat, old(readers).ghost_quads@.len(),
            ) == (
                Ok::<(), crate::DecodeError>(()),
                fast_plane_view(
                    width, height, old(words)@, old(magsgn).view_state(),
                    prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@,
                ),
            ),
        ensures
            final(words).len() == old(words).len(),
            result ==> ({
                let next_q = if pair + 2 <= quads_per_row { (pair + 2) as usize } else { quads_per_row };
                let pair_in = crate::specs::HtMetadataPairState {
                    readers: old(readers).view_state(),
                    quads: old(readers).ghost_quads@,
                    current: old(cur_pat_seq)@,
                    significant: old(readers).ghost_significant@,
                    left: *old(left_ctx),
                };
                *final(left_ctx) <= 7
                    && final(readers).wf(cleanup_len@, count@)
                    && final(readers).ghost_meta_prev@ == old(readers).ghost_meta_prev@
                    && final(readers).ghost_ticks@ == 2 * (row * quads_per_row + next_q)
                    && final(readers).view_state().mel_events <= 2 * (row * quads_per_row + next_q)
                    && final(readers).ghost_quads@.len() == row * quads_per_row + next_q
                    && final(magsgn).wf(cleanup_len@, count@, scanned_before(width, height, row, next_q))
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned_before(width, height, row, next_q)
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned_before(width, height, row, next_q)
                    && final(magsgn).ghost_stats@.newly_significant <= scanned_before(width, height, row, next_q)
                    && final(readers).ghost_significant@ <= scanned_before(width, height, row, next_q)
                    && words_unvisited_empty(final(words)@, width, height, row, next_q)
                    && pat_matches_seq(final(cur_pat)@, final(cur_pat_seq)@, quads_per_row)
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (next_q < quads_per_row ==> crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(
                            width, height, final(words)@, final(magsgn).view_state(),
                            prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@,
                        ),
                    ))
                    && (next_q == quads_per_row ==> crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(
                            width, height, final(words)@, final(magsgn).view_state(),
                            final(cur_exp)@, prev_exp@, quads_per_row, final(magsgn).ghost_stats@,
                        ),
                    ))
                    && crate::specs::raw_metadata_pair(
                        pair_in, old(readers).ghost_meta_prev@, pair as nat, row as nat, width, height, maximum_u, initial,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        crate::specs::HtMetadataPairState {
                            readers: final(readers).view_state(),
                            quads: final(readers).ghost_quads@,
                            current: final(cur_pat_seq)@,
                            significant: final(readers).ghost_significant@,
                            left: *final(left_ctx),
                        },
                    )
            }),
    )
)]
#[inline(always)]
fn decode_fast_ht_pair(
    words: &mut [u64],
    readers: &mut FastCleanupReaders<'_>,
    magsgn: &mut FastMagSgn<'_>,
    prev_pat: &[u8; 36],
    cur_pat: &mut [u8; 36],
    prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    left_ctx: &mut u8,
    width: u16,
    height: u16,
    quads_per_row: usize,
    row: usize,
    pair: usize,
    initial: bool,
    maximum_u: u8,
    shift: u8,
    #[cfg(verus_keep_ghost)] cur_pat_seq: &mut Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] plane_start: Ghost<crate::specs::HtPlaneState>,
    #[cfg(verus_keep_ghost)] start_cur_exp: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost pair_in = crate::specs::HtMetadataPairState {
            readers: readers.view_state(),
            quads: readers.ghost_quads@,
            current: cur_pat_seq@,
            significant: readers.ghost_significant@,
            left: *left_ctx,
        };
    }

    let Some((w0, ctx0, sig0, w1, ctx1, sig1, u_vals)) = decode_fast_ht_pair_words(
        readers,
        prev_pat,
        cur_pat,
        left_ctx,
        quads_per_row,
        row,
        pair,
        initial,
        #[cfg(verus_keep_ghost)]
        cur_pat_seq,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
    ) else {
        return false;
    };

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost r_after_words = crate::specs::raw_metadata_words(
            pair_in.readers, pair_in.current, pair_in.left,
            readers.ghost_meta_prev@, pair as nat, initial,
        ).1;
        let ghost r_after_u = readers.view_state();
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(row * quads_per_row + pair < (row + 1) * quads_per_row) by (nonlinear_arith)
            requires pair < quads_per_row;
        if pair + 1 < quads_per_row {
            assert(row * quads_per_row + pair + 1 < (row + 1) * quads_per_row) by (nonlinear_arith)
                requires pair + 1 < quads_per_row;
        }
    }

    if !emit_and_decode_quad(
        words,
        readers,
        magsgn,
        prev_exp,
        cur_exp,
        width,
        height,
        quads_per_row,
        row,
        pair,
        maximum_u,
        shift,
        w0,
        ctx0,
        sig0,
        u_vals[0],
        initial,
        #[cfg(verus_keep_ghost)]
        plane_start,
        #[cfg(verus_keep_ghost)]
        start_cur_exp,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
    ) {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost r_after_e0 = readers.view_state();
        let ghost quads_after_e0 = readers.ghost_quads@;
        let ghost sig_after_e0 = readers.ghost_significant@;
    }
    let has_q1 = pair + 1 < quads_per_row;
    if has_q1
        && !emit_and_decode_quad(
            words,
            readers,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            quads_per_row,
            row,
            pair + 1,
            maximum_u,
            shift,
            w1,
            ctx1,
            sig1,
            u_vals[1],
            initial,
            #[cfg(verus_keep_ghost)]
            plane_start,
            #[cfg(verus_keep_ghost)]
            start_cur_exp,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        )
    {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::lemma_raw_metadata_pair_combine(
            pair_in, readers.ghost_meta_prev@, pair as nat, row as nat, width, height, maximum_u, initial,
            w0, ctx0, sig0, w1, ctx1, sig1, u_vals, cur_pat_seq@, *left_ctx,
            r_after_words, r_after_u,
            r_after_e0, quads_after_e0, sig_after_e0,
            readers.view_state(), readers.ghost_quads@, readers.ghost_significant@,
        );
    }
    true
}

#[allow(
    clippy::too_many_arguments,
    clippy::manual_swap,
    reason = "Single-pass quad-row decoder operates directly on stack arrays with Verus-friendly swaps."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(40),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(words).len() == (width as nat) * (height as nat),
            old(words).len() <= 4096,
            count@ == (width as nat) * (height as nat),
            quads_per_row == (width as nat + 1) / 2,
            quads_per_row <= 32,
            2 * row < height,
            1 <= maximum_u <= 32,
            shift <= 30,
            old(readers).wf(cleanup_len@, count@),
            old(readers).ghost_ticks@ == 2 * row * quads_per_row,
            old(readers).view_state().mel_events <= 2 * row * quads_per_row,
            old(magsgn).wf(cleanup_len@, count@, scanned_before(width, height, row, 0)),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned_before(width, height, row, 0),
            old(magsgn).ghost_stats@.coding_symbols <= scanned_before(width, height, row, 0),
            old(magsgn).ghost_stats@.newly_significant <= scanned_before(width, height, row, 0),
            old(readers).ghost_significant@ <= scanned_before(width, height, row, 0),
            words_unvisited_empty(old(words)@, width, height, row, 0),
            pat_matches_seq(old(prev_pat)@, old(readers).ghost_meta_prev@, quads_per_row),
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(prev_exp)@[k] <= 33u8,
            old(readers).ghost_quads@.len() == row * quads_per_row,
            crate::specs::ht_plane_quads(
                plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                quads_per_row as nat, old(readers).ghost_quads@.len(),
            ) == (
                Ok::<(), crate::DecodeError>(()),
                fast_plane_view(
                    width, height, old(words)@, old(magsgn).view_state(),
                    old(prev_exp)@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@,
                ),
            ),
        ensures
            final(words).len() == old(words).len(),
            result ==> ({
                let row_in = crate::specs::HtMetadataRowState {
                    readers: old(readers).view_state(),
                    quads: old(readers).ghost_quads@,
                    previous: old(readers).ghost_meta_prev@,
                    significant: old(readers).ghost_significant@,
                };
                let row_out = crate::specs::raw_metadata_row(row_in, row as nat, width, height, maximum_u);
                let next_scanned = scanned_before(width, height, (row + 1) as usize, 0);
                row_out.0 == Ok::<(), crate::DecodeError>(())
                    && row_out == (Ok::<(), crate::DecodeError>(()), row_out.1)
                    && final(readers).wf(cleanup_len@, count@)
                    && final(readers).view_state() == row_out.1.readers
                    && final(readers).ghost_ticks@ == 2 * (row + 1) * quads_per_row
                    && final(readers).view_state().mel_events <= 2 * (row + 1) * quads_per_row
                    && final(readers).ghost_quads@ == row_out.1.quads
                    && final(readers).ghost_quads@.len() == (row + 1) * quads_per_row
                    && final(readers).ghost_significant@ == row_out.1.significant
                    && final(readers).ghost_significant@ <= next_scanned
                    && final(readers).ghost_meta_prev@ == row_out.1.previous
                    && pat_matches_seq(final(prev_pat)@, final(readers).ghost_meta_prev@, quads_per_row)
                    && final(magsgn).wf(cleanup_len@, count@, next_scanned)
                    && final(magsgn).ghost_stats@.coefficients_scanned == next_scanned
                    && final(magsgn).ghost_stats@.coding_symbols <= next_scanned
                    && final(magsgn).ghost_stats@.newly_significant <= next_scanned
                    && words_unvisited_empty(final(words)@, width, height, (row + 1) as usize, 0)
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(prev_exp)@[k] <= 33u8)
                    && crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(
                            width, height, final(words)@, final(magsgn).view_state(),
                            final(prev_exp)@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@,
                        ),
                    )
            }),
    )
)]
fn decode_fast_ht_row(
    words: &mut [u64],
    readers: &mut FastCleanupReaders<'_>,
    magsgn: &mut FastMagSgn<'_>,
    prev_pat: &mut [u8; 36],
    cur_pat: &mut [u8; 36],
    prev_exp: &mut [u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    quads_per_row: usize,
    row: usize,
    maximum_u: u8,
    shift: u8,
    #[cfg(verus_keep_ghost)] plane_start: Ghost<crate::specs::HtPlaneState>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start_cur_exp = cur_exp@.subrange(0, (quads_per_row + 1) as int);
    }
    let initial = row == 0;
    *cur_pat = [0_u8; 36];
    *cur_exp = [0_u8; 34];
    let mut left_ctx = 0_u8;
    let mut pair = 0_usize;

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start_row = crate::specs::HtMetadataRowState {
            readers: readers.view_state(),
            quads: readers.ghost_quads@,
            previous: readers.ghost_meta_prev@,
            significant: readers.ghost_significant@,
        };
        let ghost start_pair = crate::specs::ht_metadata_row_initial(start_row);
    }
    #[cfg(verus_keep_ghost)]
    let mut cur_pat_seq: Ghost<Seq<u8>> =
        verus_exec_expr!(Ghost(Seq::new(quads_per_row as nat, |_i: int| 0u8)));
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::proofs::spec_properties::ht_quad_count_is_bounded_by_samples(width as nat, height as nat);
        assert(2 * (row * quads_per_row) == 2 * row * quads_per_row) by (nonlinear_arith);
        assert((row + 1) * quads_per_row <= (width as nat) * (height as nat)) by (nonlinear_arith)
            requires
                quads_per_row == (width as nat + 1) / 2,
                row + 1 <= (height as nat + 1) / 2,
                quads_per_row * ((height as nat + 1) / 2) <= (width as nat) * (height as nat);
        assert(pat_matches_seq(cur_pat@, cur_pat_seq@, quads_per_row));
        assert(cur_exp@.subrange(0, (quads_per_row + 1) as int)
            =~= Seq::new((quads_per_row + 1) as nat, |_i: int| 0u8));
        assert(crate::specs::HtPlaneState {
            current: start_cur_exp,
            ..fast_plane_view(
                width, height, words@, magsgn.view_state(),
                prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
            )
        } == fast_plane_view(
            width, height, old(words)@, old(magsgn).view_state(),
            old(prev_exp)@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@,
        ));
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                width > 0 && height > 0,
                words.len() == old(words).len(),
                words.len() == (width as nat) * (height as nat),
                words.len() <= 4096,
                count@ == (width as nat) * (height as nat),
                quads_per_row == (width as nat + 1) / 2,
                quads_per_row <= 32,
                2 * row < height,
                (row + 1) * quads_per_row <= count@,
                initial == (row == 0),
                1 <= maximum_u <= 32,
                shift <= 30,
                pair % 2 == 0,
                pair <= quads_per_row + 1,
                left_ctx <= 7,
                start_cur_exp.len() == quads_per_row + 1,
                readers.wf(cleanup_len@, count@),
                readers.ghost_meta_prev@ == old(readers).ghost_meta_prev@,
                readers.ghost_ticks@ == 2 * (row * quads_per_row + (if pair <= quads_per_row { pair } else { quads_per_row })),
                readers.view_state().mel_events <= 2 * (row * quads_per_row + (if pair <= quads_per_row { pair } else { quads_per_row })),
                readers.ghost_quads@.len() == row * quads_per_row + (if pair <= quads_per_row { pair } else { quads_per_row }),
                magsgn.wf(cleanup_len@, count@, scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row })),
                magsgn.ghost_stats@.coefficients_scanned == scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                magsgn.ghost_stats@.coding_symbols <= scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                magsgn.ghost_stats@.newly_significant <= scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                readers.ghost_significant@ <= scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                words_unvisited_empty(words@, width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                pair == 0 ==> crate::specs::ht_plane_quads(
                    plane_start@, readers.ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                    quads_per_row as nat, readers.ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    crate::specs::HtPlaneState {
                        current: start_cur_exp,
                        ..fast_plane_view(
                            width, height, words@, magsgn.view_state(),
                            prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
                        )
                    },
                ),
                0 < pair < quads_per_row ==> crate::specs::ht_plane_quads(
                    plane_start@, readers.ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                    quads_per_row as nat, readers.ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(
                        width, height, words@, magsgn.view_state(),
                        prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
                    ),
                ),
                pair >= quads_per_row ==> crate::specs::ht_plane_quads(
                    plane_start@, readers.ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                    quads_per_row as nat, readers.ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(
                        width, height, words@, magsgn.view_state(),
                        cur_exp@, prev_exp@, quads_per_row, magsgn.ghost_stats@,
                    ),
                ),
                pat_matches_seq(prev_pat@, readers.ghost_meta_prev@, quads_per_row),
                pat_matches_seq(cur_pat@, cur_pat_seq@, quads_per_row),
                forall|k: int| 0 <= k < quads_per_row + 1 ==> prev_exp@[k] <= 33u8,
                forall|k: int| 0 <= k < quads_per_row + 1 ==> cur_exp@[k] <= 33u8,
                pair == 0 ==> forall|k: int| 0 <= k < quads_per_row + 1 ==> cur_exp@[k] == 0u8,
                crate::specs::raw_metadata_pairs(
                    start_pair, readers.ghost_meta_prev@, row as nat, width, height, maximum_u, (pair / 2) as nat,
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    crate::specs::HtMetadataPairState {
                        readers: readers.view_state(),
                        quads: readers.ghost_quads@,
                        current: cur_pat_seq@,
                        significant: readers.ghost_significant@,
                        left: left_ctx,
                    },
                ),
            decreases (quads_per_row + 1) - pair,
        )
    )]
    while pair < quads_per_row {
        if !decode_fast_ht_pair(
            words,
            readers,
            magsgn,
            prev_pat,
            cur_pat,
            prev_exp,
            cur_exp,
            &mut left_ctx,
            width,
            height,
            quads_per_row,
            row,
            pair,
            initial,
            maximum_u,
            shift,
            #[cfg(verus_keep_ghost)]
            &mut cur_pat_seq,
            #[cfg(verus_keep_ghost)]
            plane_start,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(start_cur_exp)),
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        ) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(2 * (pair / 2) == pair);
        }
        pair += 2;
    }

    *prev_pat = *cur_pat;
    let tmp_exp = *prev_exp;
    *prev_exp = *cur_exp;
    *cur_exp = tmp_exp;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastCleanupReaders::wf);
        readers.ghost_meta_prev = Ghost(cur_pat_seq@);
        assert(
            row * quads_per_row + quads_per_row == (row + 1) * quads_per_row
                && 2 * (row * quads_per_row + quads_per_row) == 2 * (row + 1) * quads_per_row
        ) by (nonlinear_arith);
        assert(scanned_before(width, height, row, quads_per_row)
            == scanned_before(width, height, (row + 1) as usize, 0)) by (nonlinear_arith)
            requires width > 0, height > 0, 2 * row < height, quads_per_row == (width as nat + 1) / 2;
        assert(pair / 2 == (quads_per_row + 1) / 2);
        let row_out = crate::specs::raw_metadata_row(start_row, row as nat, width, height, maximum_u);
        assert(row_out == (Ok::<(), crate::DecodeError>(()), row_out.1));
        assert forall|k: int|
            0 <= k < words.len()
                && (k / (width as int) >= 2 * (row + 1) + 2
                    || (k / (width as int) >= 2 * (row + 1) && k % (width as int) >= 0))
            implies #[trigger] words@[k] == HT_COMPACT_EMPTY by {
            assert(k / (width as int) >= 2 * row + 2);
        }
        assert(words_unvisited_empty(words@, width, height, (row + 1) as usize, 0));
    }
    true
}

/// Verified single-pass zero-allocation 64-bit HTJ2K cleanup decoder writing compact `u64` words.
///
/// Combines #515 (64-bit SWAR bitbuffers, stack state, UVLC LUT, upfront work budget, single-pass
/// fusion) and #521 (early zero-quad MEL check, multi-word SWAR MagSgn refill, 48-bit single-refill
/// register-local quad fast path with branchless `sig == 0x0f` specialization).
#[allow(
    clippy::too_many_arguments,
    reason = "Matches decode_compact_ht_cleanup_scratch entry parameters directly."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(80),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            (width as nat) * (height as nat) <= 4096,
            significant_bitplanes > 0 && significant_bitplanes <= 31,
            zero_bitplanes < significant_bitplanes,
            ht_magnitude_bound > 0 && ht_magnitude_bound <= crate::tier1::tier1_max_ht_magnitude_bits(),
        ensures
            result ==> ({
                let work = crate::limits::resource_work_limit(limits);
                let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
                let max_passes = (3 * ((significant_bitplanes - zero_bitplanes) as nat) - 2) as u32;
                let max_u = crate::specs::part15_cleanup_u_bound(zero_bitplanes as nat, 0, ht_magnitude_bound as nat) as u8;
                let empty = crate::specs::tier1_empty_plane(width, height).get_Ok_0();
                let seg = crate::specs::ht_parse_block_segments(body@, None, byte_limit);
                let prep = crate::specs::ht_cleanup_prepare(empty, seg.get_Ok_0().cleanup, max_passes, max_u, 0, work);
                final(words).len() == (width as nat) * (height as nat)
                    && seg.is_ok()
                    && seg.get_Ok_0().refinement.is_none()
                    && prep.is_ok()
                    && prep.get_Ok_0().0 == crate::specs::compact_plane(width as usize, height as usize, final(words)@)
                    && prep.get_Ok_0().1 == crate::specs::compact_plane(width as usize, height as usize, final(words)@)
                    && prep.get_Ok_0().3 == (significant_bitplanes - zero_bitplanes) as u16
            }),
    )
)]
pub(super) fn decode_fast_ht_cleanup_words(
    width: u16,
    height: u16,
    significant_bitplanes: u16,
    zero_bitplanes: u16,
    ht_magnitude_bound: u8,
    body: &[u8],
    words: &mut Vec<u64>,
    limits: &ResourceLimits,
) -> bool {
    let eff_bp = significant_bitplanes - zero_bitplanes;
    let shift = (eff_bp - 1) as u8;
    let bound_raw = u32::from(zero_bitplanes) + 2_u32;
    let cap_limit = u32::from(ht_magnitude_bound) + 1_u32;
    let maximum_u_u32 = if bound_raw <= cap_limit {
        bound_raw
    } else {
        cap_limit
    };
    if maximum_u_u32 == 0 || maximum_u_u32 > 32 || maximum_u_u32 > u32::from(MAX_HT_MAGSGN_BITS) {
        return false;
    }
    let maximum_u = maximum_u_u32 as u8;

    let count = usize::from(width) * usize::from(height);
    #[allow(
        clippy::manual_div_ceil,
        reason = "Direct (w + 1) / 2 matches Verus spec arithmetic without div_ceil specs."
    )]
    let quads_per_row = (usize::from(width) + 1) / 2;
    #[allow(
        clippy::manual_div_ceil,
        reason = "Direct (h + 1) / 2 matches Verus spec arithmetic without div_ceil specs."
    )]
    let quad_rows = (usize::from(height) + 1) / 2;
    if quads_per_row > 32 {
        return false;
    }

    let Ok(segments) = parse_ht_block_segments(body, None, limits) else {
        return false;
    };
    let cleanup = segments.cleanup();
    let cleanup_len = cleanup.encoded().len();
    let budget = (count as u64) * 40 + (cleanup_len as u64) * 16 + 128;
    let max_work = limits.maximum_work_units();
    if budget > max_work {
        return false;
    }

    let Some(mut readers) = fast_cleanup_readers_new(
        cleanup.mel().bytes(),
        cleanup.vlc().bytes(),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(cleanup_len as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(count as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(max_work)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(quads_per_row as nat)),
    ) else {
        return false;
    };
    let mut magsgn = fast_magsgn_new(
        cleanup.mag_sgn().bytes(),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(cleanup_len as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(count as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(max_work)),
    );

    if words.len() == count {
        let mut wi = 0_usize;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    wi <= count,
                    words.len() == count,
                    forall|k: int| 0 <= k < wi ==> words@[k] == HT_COMPACT_EMPTY,
                decreases count - wi,
            )
        )]
        while wi < count {
            words[wi] = HT_COMPACT_EMPTY;
            wi += 1;
        }
    } else {
        words.clear();
        if crate::allocation::reserve_additional(words, count).is_err() {
            return false;
        }
        let mut wi = 0_usize;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    wi <= count,
                    words.len() == wi,
                    forall|k: int| 0 <= k < wi ==> words@[k] == HT_COMPACT_EMPTY,
                decreases count - wi,
            )
        )]
        while wi < count {
            words.push(HT_COMPACT_EMPTY);
            wi += 1;
        }
    }

    let mut prev_pat = [0_u8; 36];
    let mut cur_pat = [0_u8; 36];
    let mut prev_exp = [0_u8; 34];
    let mut cur_exp = [0_u8; 34];

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost initial_meta_row = crate::specs::HtMetadataRowState {
            readers: readers.view_state(),
            quads: Seq::empty(),
            previous: Seq::new(quads_per_row as nat, |_i: int| 0u8),
            significant: 0u16,
        };
        let ghost plane_start = fast_plane_view(
            width, height, words@, magsgn.view_state(), prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(crate::specs::raw_readers_wf(initial_meta_row.readers)) by {
            reveal(FastCleanupReaders::wf);
        };
        fast_ht_empty_coeff();
        let empty = crate::specs::tier1_empty_plane(width, height).get_Ok_0();
        assert(plane_start.output.coefficients =~= empty.coefficients);
        assert(plane_start.output == empty);
        assert(plane_start.previous =~= Seq::new((quads_per_row + 1) as nat, |_i: int| 0u8));
        assert(plane_start.current =~= Seq::new((quads_per_row + 1) as nat, |_i: int| 0u8));
        assert(0nat * (width as nat) == 0 && (if 2 <= height { 2nat } else { 1nat }) * 0nat == 0);
        assert(scanned_before(width, height, 0, 0) == 0);
        assert(pat_matches_seq(prev_pat@, readers.ghost_meta_prev@, quads_per_row));
        reveal_with_fuel(crate::specs::ht_plane_quads, 1);
    }

    let mut row = 0_usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                row <= quad_rows,
                width > 0 && height > 0,
                words.len() == count,
                count == (width as nat) * (height as nat),
                count <= 4096,
                quads_per_row == (width as nat + 1) / 2,
                quad_rows == (height as nat + 1) / 2,
                quads_per_row <= 32,
                1 <= maximum_u <= 32,
                shift <= 30,
                eff_bp == (shift + 1) as u16,
                crate::specs::raw_readers_wf(initial_meta_row.readers),
                readers.wf(cleanup_len as nat, count as nat),
                readers.ghost_ticks@ == 2 * row * quads_per_row,
                readers.view_state().mel_events <= 2 * row * quads_per_row,
                magsgn.wf(cleanup_len as nat, count as nat, scanned_before(width, height, row, 0)),
                magsgn.ghost_stats@.coefficients_scanned == scanned_before(width, height, row, 0),
                magsgn.ghost_stats@.coding_symbols <= scanned_before(width, height, row, 0),
                magsgn.ghost_stats@.newly_significant <= scanned_before(width, height, row, 0),
                readers.ghost_significant@ <= scanned_before(width, height, row, 0),
                words_unvisited_empty(words@, width, height, row, 0),
                pat_matches_seq(prev_pat@, readers.ghost_meta_prev@, quads_per_row),
                forall|k: int| 0 <= k < quads_per_row + 1 ==> prev_exp@[k] <= 33u8,
                readers.ghost_quads@.len() == row * quads_per_row,
                crate::specs::raw_metadata_rows(initial_meta_row, width, height, maximum_u, row as nat)
                    == (
                        Ok::<(), crate::DecodeError>(()),
                        crate::specs::HtMetadataRowState {
                            readers: readers.view_state(),
                            quads: readers.ghost_quads@,
                            previous: readers.ghost_meta_prev@,
                            significant: readers.ghost_significant@,
                        },
                    ),
                crate::specs::ht_plane_quads(
                    plane_start, readers.ghost_quads@, width, height, maximum_u, eff_bp,
                    quads_per_row as nat, readers.ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(
                        width, height, words@, magsgn.view_state(),
                        prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
                    ),
                ),
            decreases quad_rows - row,
        )
    )]
    while row < quad_rows {
        #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
        if crate::deadline::checkpoint_periodic(row).is_err() {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_row_state = crate::specs::HtMetadataRowState {
                readers: readers.view_state(),
                quads: readers.ghost_quads@,
                previous: readers.ghost_meta_prev@,
                significant: readers.ghost_significant@,
            };
        }
        if !decode_fast_ht_row(
            words.as_mut_slice(),
            &mut readers,
            &mut magsgn,
            &mut prev_pat,
            &mut cur_pat,
            &mut prev_exp,
            &mut cur_exp,
            width,
            height,
            quads_per_row,
            row,
            maximum_u,
            shift,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(plane_start)),
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(cleanup_len as nat)),
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(count as nat)),
        ) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(crate::specs::raw_metadata_rows(initial_meta_row, width, height, maximum_u, (row + 1) as nat)
                == crate::specs::raw_metadata_row(prev_row_state, row as nat, width, height, maximum_u));
        }
        row += 1;
    }

    if !readers.finish_claims(
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(cleanup_len as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(count as nat)),
    ) {
        return false;
    }
    if !magsgn.finish_check(
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(cleanup_len as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(count as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(scanned_before(width, height, quad_rows, 0))),
    ) {
        return false;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_ht_vlc_initial_ok();
        lemma_ht_vlc_non_initial_ok();
        let end_r = readers.view_state();
        crate::specs::raw_metadata_rows_mono(initial_meta_row, width, height, maximum_u, quad_rows as nat);
        assert(crate::specs::claims_bounded(end_r, end_r.mel_last_byte, end_r.vlc_last_byte));
        crate::specs::raw_metadata_rows_matches_real(
            initial_meta_row, width, height, maximum_u, quad_rows as nat,
            end_r.mel_last_byte, end_r.vlc_last_byte,
        );
        assert(((3 * (eff_bp as nat) - 2) + 2) / 3 == eff_bp as nat);
    }
    true
}

// ============================================================================
// Direct-to-i32-Mallat-Plane Single-Pass 64-bit HT Cleanup Decoder
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::opaque]
    spec fn plane_matches_direct_words(
        plane: Seq<i32>,
        orig_plane: Seq<i32>,
        words: Seq<u64>,
        stride: usize,
        dst_x: usize,
        dst_y: usize,
        width: u16,
        height: u16,
        step: i64,
        reversible: bool,
    ) -> bool {
        plane.len() == orig_plane.len()
            && words.len() == (width as nat) * (height as nat)
            && (forall|pr: int, pc: int| #![trigger plane[pr * (stride as int) + pc]]
                0 <= pr && 0 <= pc < stride && pr * (stride as int) + pc < plane.len()
                    && !(dst_y as int <= pr && pr < dst_y as int + height as int
                         && dst_x as int <= pc && pc < dst_x as int + width as int) ==>
                    plane[pr * (stride as int) + pc] == orig_plane[pr * (stride as int) + pc])
            && (forall|r: int, c: int| #![trigger plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)]]
                0 <= r < height && 0 <= c < width ==>
                    crate::specs::ht_direct_cell_matches(
                        plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)],
                        crate::specs::compact_coefficient(words[r * (width as int) + c]),
                        step,
                        reversible,
                    ))
    }

    #[verifier::opaque]
    spec fn plane_block_zero(
        plane: Seq<i32>,
        stride: usize,
        dst_x: usize,
        dst_y: usize,
        width: u16,
        height: u16,
    ) -> bool {
        forall|r: int, c: int| #![trigger plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)]]
            0 <= r < height && 0 <= c < width ==>
                plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32
    }

    #[verifier::spinoff_prover]
    proof fn plane_direct_init_matches(
        plane: Seq<i32>,
        stride: usize,
        dst_x: usize,
        dst_y: usize,
        width: u16,
        height: u16,
        step: i64,
        reversible: bool,
    )
        requires
            width > 0 && height > 0,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= plane.len(),
            step >= 0,
            reversible ==> step == 1,
            forall|r: int, c: int| #![trigger plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)]]
                0 <= r < height && 0 <= c < width ==>
                    plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
        ensures
            plane_block_zero(plane, stride, dst_x, dst_y, width, height),
            plane_matches_direct_words(
                plane,
                plane,
                Seq::new((width as nat) * (height as nat), |_k: int| HT_COMPACT_EMPTY),
                stride,
                dst_x,
                dst_y,
                width,
                height,
                step,
                reversible,
            ),
    {
        reveal(plane_matches_direct_words);
        reveal(plane_block_zero);
        crate::specs::ht_direct_empty_matches_fused(step, reversible);
        let words = Seq::new((width as nat) * (height as nat), |_k: int| HT_COMPACT_EMPTY);
        assert forall|r: int, c: int| #![trigger plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)]]
            0 <= r < height && 0 <= c < width implies
                crate::specs::ht_direct_cell_matches(
                    plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)],
                    crate::specs::compact_coefficient(words[r * (width as int) + c]),
                    step,
                    reversible,
                ) by {
            assert(0 <= r * (width as int) + c < (width as int) * (height as int)) by (nonlinear_arith)
                requires 0 <= r < height, 0 <= c < width;
            assert(words[r * (width as int) + c] == HT_COMPACT_EMPTY);
        }
        assert(words =~= Seq::new((width as nat) * (height as nat), |_k: int| HT_COMPACT_EMPTY));
    }

    #[verifier::spinoff_prover]
    proof fn plane_direct_update_preserves(
        before_plane: Seq<i32>,
        orig_plane: Seq<i32>,
        before_words: Seq<u64>,
        stride: usize,
        dst_x: usize,
        dst_y: usize,
        width: u16,
        height: u16,
        step: i64,
        reversible: bool,
        sx: u16,
        sy: u16,
        mag: u64,
        raw: u64,
    )
        requires
            width > 0 && height > 0,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= before_plane.len(),
            sx < width && sy < height,
            step >= 0,
            reversible ==> step == 1,
            1 <= mag <= crate::specs::ht_direct_max_mag(step, reversible),
            plane_matches_direct_words(
                before_plane, orig_plane, before_words, stride, dst_x, dst_y, width, height, step, reversible,
            ),
        ensures ({
            let dst_idx = (dst_y as int + sy as int) * (stride as int) + (dst_x as int + sx as int);
            let local_idx = (sy as int) * (width as int) + (sx as int);
            let new_word = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1u64) << 39u64);
            let sample = crate::specs::ht_direct_sample_i32(mag, raw, step, reversible);
            let after_plane = before_plane.update(dst_idx, sample);
            let after_words = before_words.update(local_idx, new_word);
            0 <= dst_idx < before_plane.len()
                && 0 <= local_idx < before_words.len()
                && plane_matches_direct_words(
                    after_plane, orig_plane, after_words, stride, dst_x, dst_y, width, height, step, reversible,
                )
                && (((!reversible && step == 0) && plane_block_zero(before_plane, stride, dst_x, dst_y, width, height))
                    ==> plane_block_zero(after_plane, stride, dst_x, dst_y, width, height))
        }),
    {
        reveal(plane_matches_direct_words);
        reveal(plane_block_zero);
        crate::specs::ht_direct_sample_matches_fused(mag, raw, step, reversible);
        let dst_idx = (dst_y as int + sy as int) * (stride as int) + (dst_x as int + sx as int);
        let local_idx = (sy as int) * (width as int) + (sx as int);
        let new_word = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1u64) << 39u64);
        let sample = crate::specs::ht_direct_sample_i32(mag, raw, step, reversible);
        let after_plane = before_plane.update(dst_idx, sample);
        let after_words = before_words.update(local_idx, new_word);

        assert(0 <= dst_idx < before_plane.len()) by (nonlinear_arith)
            requires
                dst_idx == (dst_y as int + sy as int) * (stride as int) + (dst_x as int + sx as int),
                0 <= sy < height, 0 <= sx < width,
                dst_x + (width as nat) <= stride,
                (dst_y + (height as nat)) * stride <= before_plane.len();
        assert(0 <= local_idx < before_words.len()) by (nonlinear_arith)
            requires
                local_idx == (sy as int) * (width as int) + (sx as int),
                0 <= sy < height, 0 <= sx < width,
                before_words.len() == (width as nat) * (height as nat);

        assert forall|pr: int, pc: int| #![trigger after_plane[pr * (stride as int) + pc]]
            0 <= pr && 0 <= pc < stride && pr * (stride as int) + pc < after_plane.len()
                && !(dst_y as int <= pr && pr < dst_y as int + height as int
                     && dst_x as int <= pc && pc < dst_x as int + width as int)
            implies after_plane[pr * (stride as int) + pc] == orig_plane[pr * (stride as int) + pc] by {
            crate::specs::rowwise_index(pr, pc, stride as int);
            crate::specs::rowwise_index(dst_y as int + sy as int, dst_x as int + sx as int, stride as int);
            assert(pr * (stride as int) + pc != dst_idx);
            let _ = before_plane[pr * (stride as int) + pc];
        }

        assert forall|r: int, c: int| #![trigger after_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)]]
            0 <= r < height && 0 <= c < width implies
                crate::specs::ht_direct_cell_matches(
                    after_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)],
                    crate::specs::compact_coefficient(after_words[r * (width as int) + c]),
                    step,
                    reversible,
                ) by {
            if r == sy as int && c == sx as int {
                assert(after_words[local_idx] == new_word);
                assert(after_plane[dst_idx] == sample);
            } else {
                crate::specs::rowwise_index(r, c, width as int);
                crate::specs::rowwise_index(sy as int, sx as int, width as int);
                crate::specs::rowwise_index(dst_y as int + r, dst_x as int + c, stride as int);
                crate::specs::rowwise_index(dst_y as int + sy as int, dst_x as int + sx as int, stride as int);
                assert(r * (width as int) + c != local_idx);
                assert((dst_y as int + r) * (stride as int) + (dst_x as int + c) != dst_idx);
                let _ = before_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)];
            }
        }

        if (!reversible && step == 0) && plane_block_zero(before_plane, stride, dst_x, dst_y, width, height) {
            assert(sample == 0i32);
            assert forall|r: int, c: int| #![trigger after_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)]]
                0 <= r < height && 0 <= c < width implies
                    after_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32 by {
                let _ = before_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)];
            }
        }
    }
}

/// Register-local single-sample direct-to-`i32`-plane extractor for `sig == 0x0f`.
#[allow(
    clippy::too_many_arguments,
    reason = "Always-inlined register-local direct-to-plane sample step compiles to straight-line code."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(40),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(ghost_words)@.len() == (width as nat) * (height as nat),
            old(ghost_words)@.len() <= 4096,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            step >= 0,
            REVERSIBLE ==> step == 1,
            max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
            quads_per_row <= 32,
            col < quads_per_row,
            sample < 4,
            1 <= completed_u <= 12,
            shift <= 30,
            quad@.x + 1 < width && quad@.y + 1 < height,
            quad@.significance == 0x0fu8,
            quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            dst_idx == ((dst_y + quad@.y as nat + (sample & 1u8) as nat) * (stride as nat)
                + (dst_x + quad@.x as nat + (sample >> 1u8) as nat)),
            dst_idx < old(plane).len(),
            old(ghost_words)@[((quad@.y as nat + (sample & 1u8) as nat) * (width as nat)
                + (quad@.x as nat + (sample >> 1u8) as nat)) as int] == HT_COMPACT_EMPTY,
            completed_u <= *old(mbits) <= 64,
            *old(mbits) < 64 ==> (*old(mbuf) >> (*old(mbits) as u64)) == 0u64,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            old(magsgn).buf == *old(mbuf) && old(magsgn).bits == *old(mbits),
            scanned@ + 1 <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
            plane_matches_direct_words(
                old(plane)@, orig_plane@, old(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
            ),
        ensures
            final(plane).len() == old(plane).len(),
            final(ghost_words)@.len() == old(ghost_words)@.len(),
            result ==> ({
                let local_idx = ((quad@.y as nat + (sample & 1u8) as nat) * (width as nat)
                    + (quad@.x as nat + (sample >> 1u8) as nat)) as int;
                final(magsgn).wf(cleanup_len@, count@, scanned@ + 1)
                    && *final(mbits) + completed_u >= *old(mbits)
                    && *final(mbits) <= *old(mbits)
                    && (*final(mbits) < 64 ==> (*final(mbuf) >> (*final(mbits) as u64)) == 0u64)
                    && final(magsgn).buf == *final(mbuf) && final(magsgn).bits == *final(mbits)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + 1
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + 1
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + 1
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(ghost_words)@.len() && k != local_idx
                        ==> final(ghost_words)@[k] == old(ghost_words)@[k])
                    && plane_matches_direct_words(
                        final(plane)@, orig_plane@, final(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                    )
                    && (((!REVERSIBLE && step == 0) && plane_block_zero(old(plane)@, stride, dst_x, dst_y, width, height))
                        ==> plane_block_zero(final(plane)@, stride, dst_x, dst_y, width, height))
                    && crate::specs::ht_plane_sample(
                        fast_plane_view(width, height, old(ghost_words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, sample,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(ghost_words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            }),
    )
)]
#[inline(always)]
fn decode_sample_48_all_sig_i32<const REVERSIBLE: bool>(
    plane: &mut [i32],
    magsgn: &mut FastMagSgn<'_>,
    mbuf: &mut u64,
    mbits: &mut u8,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] width: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] height: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] stride: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] dst_x: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] dst_y: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] quads_per_row: usize,
    col: usize,
    dst_idx: usize,
    sample: u8,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    step: i64,
    max_mag: u64,
    #[cfg(verus_keep_ghost)] ghost_words: &mut Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] orig_plane: Ghost<Seq<i32>>,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastMagSgn::wf);
        assert(((emb_k >> sample) & 1u8) <= 1u8) by (bit_vector) requires sample < 4u8;
    }
    let mn = completed_u - ((emb_k >> sample) & 1);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((1u64 << (mn as u64)) >= 1u64) by (bit_vector) requires mn <= 12u8;
    }
    let raw = *mbuf & ((1_u64 << u64::from(mn)) - 1);
    let bin = (raw | (u64::from((emb_1 >> sample) & 1) << u64::from(mn))) | 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        let mb = *mbuf;
        assert(1u64 <= bin && bin <= 0x1fffu64) by (bit_vector)
            requires sample < 4u8, mn <= 12u8, raw == (mb & sub(1u64 << (mn as u64), 1u64)),
                bin == ((raw | ((((emb_1 >> sample) & 1u8) as u64) << (mn as u64))) | 1u64);
    }
    let mag = ((bin + 2) << shift) >> 1;
    if mag > max_mag {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(mag >= 1u64) by (bit_vector)
            requires 1u64 <= bin && bin <= 0x1fffu64, shift <= 30u8,
                mag == ((add(bin, 2u64) << (shift as u64)) >> 1u64);
        crate::specs::ht_direct_sample_matches_fused(mag, raw, step, REVERSIBLE);
    }
    let abs_val: i32 = if REVERSIBLE {
        mag as i32
    } else {
        (((2_i64 * (mag as i64) + 1_i64) * step) >> 1) as i32
    };
    let val = if (raw & 1) != 0 { -abs_val } else { abs_val };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost p_before = plane@;
        let ghost w_before = ghost_words@;
        let ghost ce_before = cur_exp@;
    }
    plane[dst_idx] = val;
    if sample == 1 {
        let exp = (64 - bin.leading_zeros()) as u8;
        if exp > cur_exp[col] {
            cur_exp[col] = exp;
        }
    } else if sample == 3 {
        let exp = (64 - bin.leading_zeros()) as u8;
        cur_exp[col + 1] = exp;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let sx = (quad@.x as nat + (sample >> 1u8) as nat) as u16;
        let sy = (quad@.y as nat + (sample & 1u8) as nat) as u16;
        let local_idx = (sy as int) * (width as int) + (sx as int);
        assert(
            (0x0fu8 & (1u8 << sample)) != 0u8
                && (sample >> 1u8) <= 1u8 && (sample & 1u8) <= 1u8
                && (((emb_k >> sample) & 1u8) == if (emb_k & (1u8 << sample)) != 0u8 { 1u8 } else { 0u8 })
                && (((emb_1 >> sample) & 1u8) == if (emb_1 & (1u8 << sample)) != 0u8 { 1u8 } else { 0u8 })
                && ((1u64 << (mn as u64)) - 1u64) as u64 == crate::specs::low_mask_u64(mn)
                && ((((emb_1 >> sample) & 1u8) as u64) << (mn as u64))
                    == if (emb_1 & (1u8 << sample)) != 0u8 { 1u64 << (mn as u64) } else { 0u64 }
        ) by (bit_vector) requires sample < 4u8, mn <= 12u8;
        let new_word = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1u64) << 39u64);
        plane_direct_update_preserves(
            p_before, orig_plane@, w_before, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
            sx, sy, mag, raw,
        );
        *ghost_words = Ghost(w_before.update(local_idx, new_word));
        let g_exp = (64 - vstd::std_specs::bits::u64_leading_zeros(bin)) as u8;
        if sample == 1 {
            assert(cur_exp@ =~= ce_before.update(
                col as int,
                if g_exp > ce_before[col as int] { g_exp } else { ce_before[col as int] },
            ));
        }
        fast_sample_step_proof(
            width, height, w_before, ghost_words@, magsgn.ghost_state@, *mbuf, *mbits, prev_exp@, ce_before, cur_exp@,
            quads_per_row, magsgn.ghost_stats@, quad@, col, completed_u, shift, sample, mn, raw, mag, g_exp,
        );
        crate::specs::magsgn_read_bits_props(magsgn.ghost_state@, mn as nat);
        let old_b = *mbuf;
        let old_n = *mbits;
        if old_n - mn < 64 {
            assert(((old_b >> (mn as u64)) >> ((old_n - mn) as u64)) == 0u64) by (bit_vector)
                requires
                    mn <= 12u8, mn <= old_n, old_n <= 64u8,
                    sub(old_n as u64, mn as u64) < 64u64,
                    (old_n < 64u8 ==> (old_b >> (old_n as u64)) == 0u64);
        }
        magsgn.ghost_state = Ghost(crate::specs::magsgn_read_bits_spec(magsgn.ghost_state@, mn as nat).1);
        let st = magsgn.ghost_stats@;
        magsgn.ghost_stats = Ghost(super::Tier1PassStatistics {
            coefficients_scanned: (st.coefficients_scanned + 1) as u32,
            coding_symbols: (st.coding_symbols + 1) as u32,
            newly_significant: (st.newly_significant + 1) as u32,
            ..st
        });
    }
    *mbuf >>= u64::from(mn);
    *mbits -= mn;
    magsgn.buf = *mbuf;
    magsgn.bits = *mbits;
    true
}

/// Branchless `sig == 0x0f` direct-to-`i32`-plane 48-bit single-refill quad path.
#[allow(
    clippy::too_many_arguments,
    reason = "Register-local sig == 0x0f direct-to-plane quad path avoids branches and refills."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(40),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(ghost_words)@.len() == (width as nat) * (height as nat),
            old(ghost_words)@.len() <= 4096,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            row0_base == (dst_y + y as nat) * stride + dst_x,
            step >= 0,
            REVERSIBLE ==> step == 1,
            max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
            quads_per_row <= 32,
            col < quads_per_row,
            1 <= completed_u <= 12,
            shift <= 30,
            quad@.x == x && quad@.y == y && quad@.significance == 0x0fu8
                && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            x + 1 < width,
            y + 1 < height,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            old(magsgn).bits >= 4 * completed_u,
            scanned@ + 4 <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            old(ghost_words)@[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(ghost_words)@[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(ghost_words)@[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            old(ghost_words)@[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
            plane_matches_direct_words(
                old(plane)@, orig_plane@, old(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
            ),
        ensures
            final(plane).len() == old(plane).len(),
            final(ghost_words)@.len() == old(ghost_words)@.len(),
            result ==> (
                final(magsgn).wf(cleanup_len@, count@, scanned@ + 4)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + 4
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + 4
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + 4
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(ghost_words)@.len()
                        && k != (y as int * width as int + x as int)
                        && k != ((y as int + 1) * width as int + x as int)
                        && k != (y as int * width as int + x as int + 1)
                        && k != ((y as int + 1) * width as int + x as int + 1)
                        ==> final(ghost_words)@[k] == old(ghost_words)@[k])
                    && plane_matches_direct_words(
                        final(plane)@, orig_plane@, final(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                    )
                    && (((!REVERSIBLE && step == 0) && plane_block_zero(old(plane)@, stride, dst_x, dst_y, width, height))
                        ==> plane_block_zero(final(plane)@, stride, dst_x, dst_y, width, height))
                    && crate::specs::ht_plane_samples(
                        fast_plane_view(width, height, old(ghost_words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, 4,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(ghost_words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            ),
    )
)]
#[inline(always)]
fn decode_quad_fast_48_all_sig_i32<const REVERSIBLE: bool>(
    plane: &mut [i32],
    magsgn: &mut FastMagSgn<'_>,
    prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    row0_base: usize,
    quads_per_row: usize,
    col: usize,
    x: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] y: u16,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    step: i64,
    max_mag: u64,
    #[cfg(verus_keep_ghost)] ghost_words: &mut Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] orig_plane: Ghost<Seq<i32>>,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(magsgn.bits <= 64 && (magsgn.bits < 64 ==> (magsgn.buf >> (magsgn.bits as u64)) == 0u64)) by {
            reveal(FastMagSgn::wf);
        };
        assert(
            row0_base + (x as nat) < plane.len()
                && row0_base + (x as nat) + stride + 1 < plane.len()
                && (dst_y + (y as nat)) * stride + dst_x + (x as nat) + 1 < (dst_y + (y as nat) + 1) * stride + dst_x + (x as nat)
                && (dst_y + (y as nat) + 1) * stride + dst_x + (x as nat) + 1 < plane.len()
        ) by (nonlinear_arith)
            requires
                row0_base == (dst_y + y as nat) * stride + dst_x,
                x + 1 < width, y + 1 < height,
                dst_x + (width as nat) <= stride,
                (dst_y + (height as nat)) * stride <= plane.len();
        reveal_with_fuel(crate::specs::ht_plane_samples, 5);
        assert(
            (0u8 >> 1u8) == 0u8 && (0u8 & 1u8) == 0u8
                && (1u8 >> 1u8) == 0u8 && (1u8 & 1u8) == 1u8
                && (2u8 >> 1u8) == 1u8 && (2u8 & 1u8) == 0u8
                && (3u8 >> 1u8) == 1u8 && (3u8 & 1u8) == 1u8
        ) by (bit_vector);
    }
    let mut mbuf = magsgn.buf;
    let mut mbits = magsgn.bits;
    let row0 = row0_base + usize::from(x);
    let row1 = row0 + stride;
    if row1 + 1 >= plane.len() || row0 + 1 >= row1 {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let l0: int = (y as int) * (width as int) + (x as int);
        let l1: int = (y as int + 1) * (width as int) + (x as int);
        let l2: int = (y as int) * (width as int) + (x as int + 1);
        let l3: int = (y as int + 1) * (width as int) + (x as int + 1);
        assert(
            row1 == (dst_y + y as nat + 1) * stride + (dst_x + x as nat)
                && l0 < l2 && l2 < l1 && l1 < l3 && l3 < ghost_words@.len()
                && ((quad@.y as nat + (0u8 & 1u8) as nat) * (width as nat) + (quad@.x as nat + (0u8 >> 1u8) as nat)) as int == l0
                && ((quad@.y as nat + (1u8 & 1u8) as nat) * (width as nat) + (quad@.x as nat + (1u8 >> 1u8) as nat)) as int == l1
                && ((quad@.y as nat + (2u8 & 1u8) as nat) * (width as nat) + (quad@.x as nat + (2u8 >> 1u8) as nat)) as int == l2
                && ((quad@.y as nat + (3u8 & 1u8) as nat) * (width as nat) + (quad@.x as nat + (3u8 >> 1u8) as nat)) as int == l3
        ) by (nonlinear_arith)
            requires
                row0 == (dst_y + y as nat) * stride + dst_x + x as nat,
                row1 == row0 + stride,
                quad@.x == x, quad@.y == y,
                (0u8 >> 1u8) == 0u8 && (0u8 & 1u8) == 0u8,
                (1u8 >> 1u8) == 0u8 && (1u8 & 1u8) == 1u8,
                (2u8 >> 1u8) == 1u8 && (2u8 & 1u8) == 0u8,
                (3u8 >> 1u8) == 1u8 && (3u8 & 1u8) == 1u8,
                l0 == (y as int) * (width as int) + (x as int),
                l1 == (y as int + 1) * (width as int) + (x as int),
                l2 == (y as int) * (width as int) + (x as int + 1),
                l3 == (y as int + 1) * (width as int) + (x as int + 1),
                x + 1 < width, y + 1 < height,
                ghost_words@.len() == (width as nat) * (height as nat);
    }
    if !decode_sample_48_all_sig_i32::<REVERSIBLE>(
        plane,
        magsgn,
        &mut mbuf,
        &mut mbits,
        prev_exp,
        cur_exp,
        width,
        height,
        stride,
        dst_x,
        dst_y,
        quads_per_row,
        col,
        row0,
        0,
        emb_1,
        emb_k,
        completed_u,
        shift,
        step,
        max_mag,
        #[cfg(verus_keep_ghost)]
        ghost_words,
        #[cfg(verus_keep_ghost)]
        orig_plane,
        #[cfg(verus_keep_ghost)]
        quad,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
        #[cfg(verus_keep_ghost)]
        scanned,
    ) {
        return false;
    }
    if !decode_sample_48_all_sig_i32::<REVERSIBLE>(
        plane,
        magsgn,
        &mut mbuf,
        &mut mbits,
        prev_exp,
        cur_exp,
        width,
        height,
        stride,
        dst_x,
        dst_y,
        quads_per_row,
        col,
        row1,
        1,
        emb_1,
        emb_k,
        completed_u,
        shift,
        step,
        max_mag,
        #[cfg(verus_keep_ghost)]
        ghost_words,
        #[cfg(verus_keep_ghost)]
        orig_plane,
        #[cfg(verus_keep_ghost)]
        quad,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(scanned@ + 1)),
    ) {
        return false;
    }
    if !decode_sample_48_all_sig_i32::<REVERSIBLE>(
        plane,
        magsgn,
        &mut mbuf,
        &mut mbits,
        prev_exp,
        cur_exp,
        width,
        height,
        stride,
        dst_x,
        dst_y,
        quads_per_row,
        col,
        row0 + 1,
        2,
        emb_1,
        emb_k,
        completed_u,
        shift,
        step,
        max_mag,
        #[cfg(verus_keep_ghost)]
        ghost_words,
        #[cfg(verus_keep_ghost)]
        orig_plane,
        #[cfg(verus_keep_ghost)]
        quad,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(scanned@ + 2)),
    ) {
        return false;
    }
    decode_sample_48_all_sig_i32::<REVERSIBLE>(
        plane,
        magsgn,
        &mut mbuf,
        &mut mbits,
        prev_exp,
        cur_exp,
        width,
        height,
        stride,
        dst_x,
        dst_y,
        quads_per_row,
        col,
        row1 + 1,
        3,
        emb_1,
        emb_k,
        completed_u,
        shift,
        step,
        max_mag,
        #[cfg(verus_keep_ghost)]
        ghost_words,
        #[cfg(verus_keep_ghost)]
        orig_plane,
        #[cfg(verus_keep_ghost)]
        quad,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(scanned@ + 3)),
    )
}

/// Sparse 48-bit single-refill direct-to-`i32`-plane quad path.
#[allow(
    clippy::too_many_arguments,
    reason = "Register-local direct-to-plane quad path avoids per-sample refills."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(80),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(ghost_words)@.len() == (width as nat) * (height as nat),
            old(ghost_words)@.len() <= 4096,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            row0_base == (dst_y + y as nat) * stride + dst_x,
            step >= 0,
            REVERSIBLE ==> step == 1,
            max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
            quads_per_row <= 32,
            col < quads_per_row,
            1 <= completed_u <= 12,
            shift <= 30,
            quad@.x == x && quad@.y == y && quad@.significance == sig
                && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            x + 1 < width,
            y + 1 < height,
            sig <= 15,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            old(magsgn).bits >= 4 * completed_u,
            scanned@ + 4 <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            old(ghost_words)@[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(ghost_words)@[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(ghost_words)@[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            old(ghost_words)@[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
            plane_matches_direct_words(
                old(plane)@, orig_plane@, old(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
            ),
        ensures
            final(plane).len() == old(plane).len(),
            final(ghost_words)@.len() == old(ghost_words)@.len(),
            result ==> (
                final(magsgn).wf(cleanup_len@, count@, scanned@ + 4)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + 4
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + 4
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + 4
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(ghost_words)@.len()
                        && k != (y as int * width as int + x as int)
                        && k != ((y as int + 1) * width as int + x as int)
                        && k != (y as int * width as int + x as int + 1)
                        && k != ((y as int + 1) * width as int + x as int + 1)
                        ==> final(ghost_words)@[k] == old(ghost_words)@[k])
                    && plane_matches_direct_words(
                        final(plane)@, orig_plane@, final(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                    )
                    && (((!REVERSIBLE && step == 0) && plane_block_zero(old(plane)@, stride, dst_x, dst_y, width, height))
                        ==> plane_block_zero(final(plane)@, stride, dst_x, dst_y, width, height))
                    && crate::specs::ht_plane_samples(
                        fast_plane_view(width, height, old(ghost_words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, 4,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(ghost_words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            ),
    )
)]
#[inline(always)]
fn decode_quad_fast_48_sparse_i32<const REVERSIBLE: bool>(
    plane: &mut [i32],
    magsgn: &mut FastMagSgn<'_>,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] width: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] height: u16,
    stride: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] dst_x: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] dst_y: usize,
    row0_base: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] quads_per_row: usize,
    col: usize,
    x: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] y: u16,
    sig: u8,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    step: i64,
    max_mag: u64,
    #[cfg(verus_keep_ghost)] ghost_words: &mut Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] orig_plane: Ghost<Seq<i32>>,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastMagSgn::wf);
        assert(
            row0_base + (x as nat) < plane.len()
                && row0_base + (x as nat) + stride + 1 < plane.len()
                && (dst_y + (y as nat)) * stride + dst_x + (x as nat) + 1 < (dst_y + (y as nat) + 1) * stride + dst_x + (x as nat)
                && (dst_y + (y as nat) + 1) * stride + dst_x + (x as nat) + 1 < plane.len()
        ) by (nonlinear_arith)
            requires
                row0_base == (dst_y + y as nat) * stride + dst_x,
                x + 1 < width, y + 1 < height,
                dst_x + (width as nat) <= stride,
                (dst_y + (height as nat)) * stride <= plane.len();
        reveal_with_fuel(crate::specs::ht_plane_samples, 1);
    }
    let mut mbuf = magsgn.buf;
    let mut mbits = magsgn.bits;
    let row0 = row0_base + usize::from(x);
    let row1 = row0 + stride;
    if row1 + 1 >= plane.len() || row0 + 1 >= row1 {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(
            row1 == (dst_y + y as nat + 1) * stride + (dst_x + x as nat)
                && (y as nat) * (width as nat) + (x as nat) < (y as nat) * (width as nat) + (x as nat) + 1
                && (y as nat) * (width as nat) + (x as nat) + 1 < (y as nat + 1) * (width as nat) + (x as nat)
                && (y as nat + 1) * (width as nat) + (x as nat) < (y as nat + 1) * (width as nat) + (x as nat) + 1
                && (y as nat + 1) * (width as nat) + (x as nat) + 1 < ghost_words@.len()
        ) by (nonlinear_arith)
            requires
                row0 == (dst_y + y as nat) * stride + dst_x + x as nat,
                row1 == row0 + stride,
                x + 1 < width, y + 1 < height,
                ghost_words@.len() == (width as nat) * (height as nat);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut cur_ms = magsgn.ghost_state@;
        let ghost mut cur_stats = magsgn.ghost_stats@;
        let ghost init_zero = plane_block_zero(plane@, stride, dst_x, dst_y, width, height);
    }
    let mut s: u8 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                s <= 4,
                width > 0 && height > 0,
                plane.len() == old(plane).len(),
                ghost_words@.len() == old(ghost_words)@.len(),
                ghost_words@.len() == (width as nat) * (height as nat),
                ghost_words@.len() <= 4096,
                stride > 0,
                dst_x + (width as nat) <= stride,
                (dst_y + (height as nat)) * stride <= plane.len(),
                row0 == (dst_y + y as nat) * stride + (dst_x + x as nat),
                row1 == row0 + stride,
                row1 == (dst_y + y as nat + 1) * stride + (dst_x + x as nat),
                row0 + 1 < row1 && row1 + 1 < plane.len(),
                step >= 0,
                REVERSIBLE ==> step == 1,
                max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
                quads_per_row <= 32,
                col < quads_per_row,
                1 <= completed_u <= 12,
                shift <= 30,
                quad@.x == x && quad@.y == y && quad@.significance == sig
                    && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
                x + 1 < width && y + 1 < height,
                sig <= 15,
                mbits <= 64,
                mbits >= (4 - s) * completed_u,
                mbits < 64 ==> (mbuf >> (mbits as u64)) == 0u64,
                cur_ms.input == magsgn.input@,
                cur_ms.next_byte <= magsgn.input.len(),
                cur_ms.has_byte ==> cur_ms.last_bit < 8,
                (cur_ms.has_byte && cur_ms.current_is_physical) ==> cur_ms.next_byte >= 1,
                (cur_ms.has_byte && !cur_ms.current_is_physical) ==> cur_ms.next_byte == magsgn.input.len(),
                cur_ms.physical_bits_read + cur_ms.fill_bits_read == cur_ms.work_units,
                cur_ms.work_units <= (scanned@ + s) * 32,
                cur_ms.maximum_work_units == magsgn.ghost_state@.maximum_work_units,
                crate::specs::magsgn_read_bits_spec(cur_ms, mbits as nat)
                    == (
                        Ok::<u64, crate::DecodeError>(mbuf),
                        crate::specs::magsgn_read_bits_spec(magsgn.ghost_state@, magsgn.bits as nat).1,
                    ),
                cur_stats.coefficients_scanned == scanned@ + s,
                cur_stats.coding_symbols <= scanned@ + s,
                cur_stats.newly_significant <= scanned@ + s,
                scanned@ + 4 <= count@,
                count@ <= 4096,
                s == 0 ==> ghost_words@[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
                s <= 1 ==> ghost_words@[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
                s <= 2 ==> ghost_words@[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
                s <= 3 ==> ghost_words@[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
                forall|k: int| 0 <= k < quads_per_row + 1 ==> cur_exp@[k] <= 33u8,
                forall|k: int| 0 <= k < ghost_words@.len()
                    && k != (y as int * width as int + x as int)
                    && k != ((y as int + 1) * width as int + x as int)
                    && k != (y as int * width as int + x as int + 1)
                    && k != ((y as int + 1) * width as int + x as int + 1)
                    ==> ghost_words@[k] == old(ghost_words)@[k],
                plane_matches_direct_words(
                    plane@, orig_plane@, ghost_words@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                ),
                ((!REVERSIBLE && step == 0) && init_zero) ==> plane_block_zero(plane@, stride, dst_x, dst_y, width, height),
                crate::specs::ht_plane_samples(
                    fast_plane_view(width, height, old(ghost_words)@, magsgn.ghost_state@, prev_exp@, old(cur_exp)@, quads_per_row, magsgn.ghost_stats@),
                    quad@, width, height, col as nat, completed_u, (shift + 1) as u16, s as nat,
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(width, height, ghost_words@, cur_ms, prev_exp@, cur_exp@, quads_per_row, cur_stats),
                ),
            decreases 4 - s,
        )
    )]
    while s < 4 {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::ht_plane_samples, 2);
            assert(
                (s == 0u8 ==> ((s >> 1u8) == 0u8 && (s & 1u8) == 0u8))
                    && (s == 1u8 ==> ((s >> 1u8) == 0u8 && (s & 1u8) == 1u8))
                    && (s == 2u8 ==> ((s >> 1u8) == 1u8 && (s & 1u8) == 0u8))
                    && (s == 3u8 ==> ((s >> 1u8) == 1u8 && (s & 1u8) == 1u8))
            ) by (bit_vector) requires s < 4u8;
        }
        if (sig & (1_u8 << s)) != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(((emb_k >> s) & 1u8) <= 1u8) by (bit_vector) requires s < 4u8;
            }
            let mn = completed_u - ((emb_k >> s) & 1);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((1u64 << (mn as u64)) >= 1u64) by (bit_vector) requires mn <= 12u8;
            }
            let raw = mbuf & ((1_u64 << mn) - 1);
            let bin = (raw | (u64::from((emb_1 >> s) & 1) << mn)) | 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(1u64 <= bin && bin <= 0x1fffu64) by (bit_vector)
                    requires s < 4u8, mn <= 12u8, raw == (mbuf & sub(1u64 << (mn as u64), 1u64)),
                        bin == ((raw | ((((emb_1 >> s) & 1u8) as u64) << (mn as u64))) | 1u64);
            }
            let mag = ((bin + 2) << shift) >> 1;
            if mag > max_mag {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(mag >= 1u64) by (bit_vector)
                    requires 1u64 <= bin && bin <= 0x1fffu64, shift <= 30u8,
                        mag == ((add(bin, 2u64) << (shift as u64)) >> 1u64);
                crate::specs::ht_direct_sample_matches_fused(mag, raw, step, REVERSIBLE);
            }
            let abs_val: i32 = if REVERSIBLE {
                mag as i32
            } else {
                (((2_i64 * (mag as i64) + 1_i64) * step) >> 1) as i32
            };
            let val = if (raw & 1) != 0 { -abs_val } else { abs_val };
            let dst_idx = if s == 0 {
                row0
            } else if s == 1 {
                row1
            } else if s == 2 {
                row0 + 1
            } else {
                row1 + 1
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost p_before = plane@;
                let ghost w_before = ghost_words@;
                let ghost ce_before = cur_exp@;
            }
            plane[dst_idx] = val;
            let exp = if s == 1 || s == 3 {
                (64 - bin.leading_zeros()) as u8
            } else {
                0
            };
            if s == 1 {
                if exp > cur_exp[col] {
                    cur_exp[col] = exp;
                }
            } else if s == 3 {
                cur_exp[col + 1] = exp;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let sx = (x as nat + (s >> 1u8) as nat) as u16;
                let sy = (y as nat + (s & 1u8) as nat) as u16;
                let local_idx = (sy as int) * (width as int) + (sx as int);
                assert(
                    (s == 0u8 ==> (sx == x && sy == y))
                        && (s == 1u8 ==> (sx == x && sy == y + 1))
                        && (s == 2u8 ==> (sx == x + 1 && sy == y))
                        && (s == 3u8 ==> (sx == x + 1 && sy == y + 1))
                );
                assert(
                    (s < 1u8 ==> local_idx != ((y as int + 1) * (width as int) + (x as int)))
                        && (s < 2u8 ==> local_idx != ((y as int) * (width as int) + (x as int + 1)))
                        && (s < 3u8 ==> local_idx != ((y as int + 1) * (width as int) + (x as int + 1)))
                ) by (nonlinear_arith)
                    requires
                        width > 0, height > 0,
                        s < 4u8,
                        x + 1 < width, y + 1 < height,
                        local_idx == (sy as int) * (width as int) + (sx as int),
                        s == 0u8 ==> (sx == x && sy == y),
                        s == 1u8 ==> (sx == x && sy == y + 1),
                        s == 2u8 ==> (sx == x + 1 && sy == y),
                        s == 3u8 ==> (sx == x + 1 && sy == y + 1);
                assert(dst_idx as int == (dst_y as int + sy as int) * (stride as int) + (dst_x as int + sx as int));
                assert(
                    (((emb_k >> s) & 1u8) == if (emb_k & (1u8 << s)) != 0u8 { 1u8 } else { 0u8 })
                        && (((emb_1 >> s) & 1u8) == if (emb_1 & (1u8 << s)) != 0u8 { 1u8 } else { 0u8 })
                        && ((1u64 << (mn as u64)) - 1u64) as u64 == crate::specs::low_mask_u64(mn)
                        && ((((emb_1 >> s) & 1u8) as u64) << (mn as u64))
                            == if (emb_1 & (1u8 << s)) != 0u8 { 1u64 << (mn as u64) } else { 0u64 }
                ) by (bit_vector) requires s < 4u8, mn <= 12u8;
                assert(mbits >= completed_u && mbits - mn >= (4 - (s + 1)) * completed_u) by (nonlinear_arith)
                    requires s < 4u8, mbits >= (4 - s) * completed_u, mn <= completed_u;
                let new_word = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1u64) << 39u64);
                plane_direct_update_preserves(
                    p_before, orig_plane@, w_before, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                    sx, sy, mag, raw,
                );
                *ghost_words = Ghost(w_before.update(local_idx, new_word));
                let g_exp = (64 - vstd::std_specs::bits::u64_leading_zeros(bin)) as u8;
                if s == 1 {
                    assert(cur_exp@ =~= ce_before.update(
                        col as int,
                        if g_exp > ce_before[col as int] { g_exp } else { ce_before[col as int] },
                    ));
                }
                fast_sample_step_proof(
                    width, height, w_before, ghost_words@, cur_ms, mbuf, mbits, prev_exp@, ce_before, cur_exp@,
                    quads_per_row, cur_stats, quad@, col, completed_u, shift, s, mn, raw, mag, g_exp,
                );
                crate::specs::magsgn_read_bits_props(cur_ms, mn as nat);
                let next_ms = crate::specs::magsgn_read_bits_spec(cur_ms, mn as nat).1;
                let old_mbuf = mbuf;
                let old_mbits = mbits;
                if old_mbits - mn < 64 {
                    assert(((old_mbuf >> (mn as u64)) >> ((old_mbits - mn) as u64)) == 0u64) by (bit_vector)
                        requires
                            mn <= 12u8, mn <= old_mbits, old_mbits <= 64u8,
                            sub(old_mbits as u64, mn as u64) < 64u64,
                            (old_mbits < 64u8 ==> (old_mbuf >> (old_mbits as u64)) == 0u64);
                }
                cur_ms = next_ms;
                cur_stats = super::Tier1PassStatistics {
                    coefficients_scanned: (cur_stats.coefficients_scanned + 1) as u32,
                    coding_symbols: (cur_stats.coding_symbols + 1) as u32,
                    newly_significant: (cur_stats.newly_significant + 1) as u32,
                    ..cur_stats
                };
            }
            mbuf >>= u64::from(mn);
            mbits -= mn;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                cur_stats = super::Tier1PassStatistics {
                    coefficients_scanned: (cur_stats.coefficients_scanned + 1) as u32,
                    ..cur_stats
                };
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(mbits >= (4 - (s + 1)) * completed_u) by (nonlinear_arith)
                requires s < 4u8, mbits >= (4 - (s + 1)) * completed_u || mbits >= (4 - s) * completed_u;
        }
        s += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mbits < 64 {
            crate::specs::magsgn_read_bits_props(cur_ms, mbits as nat);
        }
        magsgn.ghost_state = Ghost(cur_ms);
        magsgn.ghost_stats = Ghost(cur_stats);
    }
    magsgn.buf = mbuf;
    magsgn.bits = mbits;
    true
}

/// 48-bit single-refill direct-to-`i32`-plane quad fast path with branchless `sig == 0x0f`.
#[allow(
    clippy::too_many_arguments,
    reason = "Register-local direct-to-plane quad fast path avoids indirection and per-sample refills."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(ghost_words)@.len() == (width as nat) * (height as nat),
            old(ghost_words)@.len() <= 4096,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            row0_base == (dst_y + y as nat) * stride + dst_x,
            step >= 0,
            REVERSIBLE ==> step == 1,
            max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
            quads_per_row <= 32,
            col < quads_per_row,
            1 <= completed_u <= 12,
            shift <= 30,
            quad@.x == x && quad@.y == y && quad@.significance == sig
                && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            x + 1 < width,
            y + 1 < height,
            sig <= 15,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            scanned@ + 4 <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            old(ghost_words)@[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(ghost_words)@[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            old(ghost_words)@[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            old(ghost_words)@[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
            plane_matches_direct_words(
                old(plane)@, orig_plane@, old(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
            ),
        ensures
            final(plane).len() == old(plane).len(),
            final(ghost_words)@.len() == old(ghost_words)@.len(),
            result ==> (
                final(magsgn).wf(cleanup_len@, count@, scanned@ + 4)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + 4
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + 4
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + 4
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(ghost_words)@.len()
                        && k != (y as int * width as int + x as int)
                        && k != ((y as int + 1) * width as int + x as int)
                        && k != (y as int * width as int + x as int + 1)
                        && k != ((y as int + 1) * width as int + x as int + 1)
                        ==> final(ghost_words)@[k] == old(ghost_words)@[k])
                    && plane_matches_direct_words(
                        final(plane)@, orig_plane@, final(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                    )
                    && (sig == 0 ==> final(plane)@ == old(plane)@)
                    && (((!REVERSIBLE && step == 0) && plane_block_zero(old(plane)@, stride, dst_x, dst_y, width, height))
                        ==> plane_block_zero(final(plane)@, stride, dst_x, dst_y, width, height))
                    && crate::specs::ht_plane_samples(
                        fast_plane_view(width, height, old(ghost_words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, 4,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(ghost_words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            ),
    )
)]
#[inline(always)]
fn decode_quad_fast_48_i32<const REVERSIBLE: bool>(
    plane: &mut [i32],
    magsgn: &mut FastMagSgn<'_>,
    prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    row0_base: usize,
    quads_per_row: usize,
    col: usize,
    x: u16,
    y: u16,
    sig: u8,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    step: i64,
    max_mag: u64,
    #[cfg(verus_keep_ghost)] ghost_words: &mut Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] orig_plane: Ghost<Seq<i32>>,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    if sig == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastMagSgn::wf);
            reveal_with_fuel(crate::specs::ht_plane_samples, 5);
            assert(
                (0u8 >> 1u8) == 0u8 && (0u8 & 1u8) == 0u8
                    && (1u8 >> 1u8) == 0u8 && (1u8 & 1u8) == 1u8
                    && (2u8 >> 1u8) == 1u8 && (2u8 & 1u8) == 0u8
                    && (3u8 >> 1u8) == 1u8 && (3u8 & 1u8) == 1u8
                    && (0u8 & (1u8 << 0u8)) == 0u8 && (0u8 & (1u8 << 1u8)) == 0u8
                    && (0u8 & (1u8 << 2u8)) == 0u8 && (0u8 & (1u8 << 3u8)) == 0u8
            ) by (bit_vector);
            let s0 = magsgn.ghost_stats@;
            magsgn.ghost_stats = Ghost(super::Tier1PassStatistics {
                coefficients_scanned: (s0.coefficients_scanned + 4) as u32,
                ..s0
            });
        }
        return true;
    }
    if magsgn.bits < 4 * completed_u
        && !magsgn.refill(
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            scanned,
        )
    {
        return false;
    }
    if sig == 0x0f {
        decode_quad_fast_48_all_sig_i32::<REVERSIBLE>(
            plane,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            stride,
            dst_x,
            dst_y,
            row0_base,
            quads_per_row,
            col,
            x,
            y,
            emb_1,
            emb_k,
            completed_u,
            shift,
            step,
            max_mag,
            #[cfg(verus_keep_ghost)]
            ghost_words,
            #[cfg(verus_keep_ghost)]
            orig_plane,
            #[cfg(verus_keep_ghost)]
            quad,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            scanned,
        )
    } else {
        decode_quad_fast_48_sparse_i32::<REVERSIBLE>(
            plane,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            stride,
            dst_x,
            dst_y,
            row0_base,
            quads_per_row,
            col,
            x,
            y,
            sig,
            emb_1,
            emb_k,
            completed_u,
            shift,
            step,
            max_mag,
            #[cfg(verus_keep_ghost)]
            ghost_words,
            #[cfg(verus_keep_ghost)]
            orig_plane,
            #[cfg(verus_keep_ghost)]
            quad,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            scanned,
        )
    }
}

/// General direct-to-`i32`-plane quad decoder handling boundary quads and `completed_u > 12`.
#[allow(
    clippy::too_many_arguments,
    reason = "Explicit state fields keep Verus invariants modular and fast."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(80),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(ghost_words)@.len() == (width as nat) * (height as nat),
            old(ghost_words)@.len() <= 4096,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            step >= 0,
            REVERSIBLE ==> step == 1,
            max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
            quads_per_row <= 32,
            col < quads_per_row,
            1 <= completed_u <= 32,
            shift <= 30,
            quad@.x == x && quad@.y == y && quad@.significance == sig
                && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
            x < width && y < height,
            sig <= 15,
            old(magsgn).wf(cleanup_len@, count@, scanned@),
            scanned@ + (if x + 1 < width { 2nat } else { 1nat }) * (if y + 1 < height { 2nat } else { 1nat }) <= count@,
            count@ == (width as nat) * (height as nat),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned@,
            old(magsgn).ghost_stats@.coding_symbols <= scanned@,
            old(magsgn).ghost_stats@.newly_significant <= scanned@,
            old(ghost_words)@[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            y + 1 < height ==> old(ghost_words)@[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
            x + 1 < width ==> old(ghost_words)@[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            (x + 1 < width && y + 1 < height) ==> old(ghost_words)@[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
            plane_matches_direct_words(
                old(plane)@, orig_plane@, old(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
            ),
        ensures
            final(plane).len() == old(plane).len(),
            final(ghost_words)@.len() == old(ghost_words)@.len(),
            result ==> ({
                let added: nat = (if x + 1 < width { 2nat } else { 1nat }) * (if y + 1 < height { 2nat } else { 1nat });
                final(magsgn).wf(cleanup_len@, count@, scanned@ + added)
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned@ + added
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned@ + added
                    && final(magsgn).ghost_stats@.newly_significant <= scanned@ + added
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (forall|k: int| 0 <= k < final(ghost_words)@.len()
                        && k != (y as int * width as int + x as int)
                        && (y + 1 >= height || k != ((y as int + 1) * width as int + x as int))
                        && (x + 1 >= width || k != (y as int * width as int + x as int + 1))
                        && (x + 1 >= width || y + 1 >= height || k != ((y as int + 1) * width as int + x as int + 1))
                        ==> final(ghost_words)@[k] == old(ghost_words)@[k])
                    && plane_matches_direct_words(
                        final(plane)@, orig_plane@, final(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                    )
                    && (sig == 0 ==> final(plane)@ == old(plane)@)
                    && (((!REVERSIBLE && step == 0) && plane_block_zero(old(plane)@, stride, dst_x, dst_y, width, height))
                        ==> plane_block_zero(final(plane)@, stride, dst_x, dst_y, width, height))
                    && crate::specs::ht_plane_samples(
                        fast_plane_view(width, height, old(ghost_words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                        quad@, width, height, col as nat, completed_u, (shift + 1) as u16, 4,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(ghost_words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    )
            }),
    )
)]
#[inline]
fn decode_quad_general_i32<const REVERSIBLE: bool>(
    plane: &mut [i32],
    magsgn: &mut FastMagSgn<'_>,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] quads_per_row: usize,
    col: usize,
    x: u16,
    y: u16,
    sig: u8,
    emb_1: u8,
    emb_k: u8,
    completed_u: u8,
    shift: u8,
    step: i64,
    max_mag: u64,
    #[cfg(verus_keep_ghost)] ghost_words: &mut Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] orig_plane: Ghost<Seq<i32>>,
    #[cfg(verus_keep_ghost)] quad: Ghost<super::HtQuadMetadata>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
    #[cfg(verus_keep_ghost)] scanned: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut cur_scanned = scanned@;
        let ghost init_zero = plane_block_zero(plane@, stride, dst_x, dst_y, width, height);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastMagSgn::wf);
        reveal_with_fuel(crate::specs::ht_plane_samples, 1);
    }
    let mut s: u8 = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                s <= 4,
                width > 0 && height > 0,
                plane.len() == old(plane).len(),
                ghost_words@.len() == old(ghost_words)@.len(),
                ghost_words@.len() == (width as nat) * (height as nat),
                ghost_words@.len() <= 4096,
                stride > 0,
                dst_x + (width as nat) <= stride,
                (dst_y + (height as nat)) * stride <= plane.len(),
                step >= 0,
                REVERSIBLE ==> step == 1,
                max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
                quads_per_row <= 32,
                col < quads_per_row,
                1 <= completed_u <= 32,
                shift <= 30,
                quad@.x == x && quad@.y == y && quad@.significance == sig
                    && quad@.embedded_magnitude == emb_1 && quad@.embedded_bit_mask == emb_k,
                x < width && y < height,
                sig <= 15,
                magsgn.wf(cleanup_len@, count@, cur_scanned),
                cur_scanned == scanned@
                    + (if s >= 1 { 1nat } else { 0nat })
                    + (if s >= 2 && y + 1 < height { 1nat } else { 0nat })
                    + (if s >= 3 && x + 1 < width { 1nat } else { 0nat })
                    + (if s >= 4 && x + 1 < width && y + 1 < height { 1nat } else { 0nat }),
                scanned@ + (if x + 1 < width { 2nat } else { 1nat }) * (if y + 1 < height { 2nat } else { 1nat }) <= count@,
                count@ == (width as nat) * (height as nat),
                magsgn.ghost_stats@.coefficients_scanned == cur_scanned,
                magsgn.ghost_stats@.coding_symbols <= cur_scanned,
                magsgn.ghost_stats@.newly_significant <= cur_scanned,
                forall|k: int| 0 <= k < quads_per_row + 1 ==> cur_exp@[k] <= 33u8,
                s == 0 ==> ghost_words@[(y as nat * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
                (s <= 1 && y + 1 < height) ==> ghost_words@[((y as nat + 1) * width as nat + x as nat) as int] == HT_COMPACT_EMPTY,
                (s <= 2 && x + 1 < width) ==> ghost_words@[(y as nat * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
                (s <= 3 && x + 1 < width && y + 1 < height) ==> ghost_words@[((y as nat + 1) * width as nat + x as nat + 1) as int] == HT_COMPACT_EMPTY,
                forall|k: int| 0 <= k < ghost_words@.len()
                    && k != (y as int * width as int + x as int)
                    && (y + 1 >= height || k != ((y as int + 1) * width as int + x as int))
                    && (x + 1 >= width || k != (y as int * width as int + x as int + 1))
                    && (x + 1 >= width || y + 1 >= height || k != ((y as int + 1) * width as int + x as int + 1))
                    ==> ghost_words@[k] == old(ghost_words)@[k],
                plane_matches_direct_words(
                    plane@, orig_plane@, ghost_words@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                ),
                sig == 0 ==> plane@ == old(plane)@,
                ((!REVERSIBLE && step == 0) && init_zero) ==> plane_block_zero(plane@, stride, dst_x, dst_y, width, height),
                crate::specs::ht_plane_samples(
                    fast_plane_view(width, height, old(ghost_words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
                    quad@, width, height, col as nat, completed_u, (shift + 1) as u16, s as nat,
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(width, height, ghost_words@, magsgn.view_state(), prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@),
                ),
            decreases 4 - s,
        )
    )]
    while s < 4 {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(FastMagSgn::wf);
            reveal_with_fuel(crate::specs::ht_plane_samples, 2);
            assert(
                (s == 0u8 ==> ((s >> 1u8) == 0u8 && (s & 1u8) == 0u8))
                    && (s == 1u8 ==> ((s >> 1u8) == 0u8 && (s & 1u8) == 1u8))
                    && (s == 2u8 ==> ((s >> 1u8) == 1u8 && (s & 1u8) == 0u8))
                    && (s == 3u8 ==> ((s >> 1u8) == 1u8 && (s & 1u8) == 1u8))
                    && (sig == 0u8 ==> (sig & (1u8 << s)) == 0u8)
            ) by (bit_vector) requires s < 4u8;
        }
        let sx = x + u16::from(s >> 1);
        let sy = y + u16::from(s & 1);
        if sx < width && sy < height {
            if (sig & (1_u8 << s)) != 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(((emb_k >> s) & 1u8) <= 1u8) by (bit_vector) requires s < 4u8;
                }
                let mn = completed_u - ((emb_k >> s) & 1);
                if magsgn.bits < mn
                    && !magsgn.refill(
                        #[cfg(verus_keep_ghost)]
                        cleanup_len,
                        #[cfg(verus_keep_ghost)]
                        count,
                        #[cfg(verus_keep_ghost)]
                        verus_exec_expr!(Ghost(cur_scanned)),
                    )
                {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((1u64 << (mn as u64)) >= 1u64) by (bit_vector) requires mn <= 32u8;
                }
                let raw = magsgn.buf & ((1_u64 << mn) - 1);
                let bin = (raw | (u64::from((emb_1 >> s) & 1) << mn)) | 1;
                #[cfg(verus_keep_ghost)]
                proof! {
                    let mb = magsgn.buf;
                    assert(1u64 <= bin && bin <= 0x1_ffff_ffffu64) by (bit_vector)
                        requires s < 4u8, mn <= 32u8, raw == (mb & sub(1u64 << (mn as u64), 1u64)),
                            bin == ((raw | ((((emb_1 >> s) & 1u8) as u64) << (mn as u64))) | 1u64);
                }
                let mag = ((bin + 2) << shift) >> 1;
                if mag > max_mag {
                    return false;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(mag >= 1u64) by (bit_vector)
                        requires 1u64 <= bin && bin <= 0x1_ffff_ffffu64, shift <= 30u8,
                            mag == ((add(bin, 2u64) << (shift as u64)) >> 1u64);
                    crate::specs::ht_direct_sample_matches_fused(mag, raw, step, REVERSIBLE);
                    assert(
                        dst_y + (sy as nat) <= dst_y + (height as nat)
                            && dst_y + (sy as nat) < plane.len()
                            && (dst_y + sy as nat) * stride <= plane.len()
                            && dst_x + (sx as nat) < stride
                            && (dst_y + sy as nat) * stride + (dst_x + sx as nat) < plane.len()
                            && (sy as nat) * (width as nat) + (sx as nat) < (width as nat) * (height as nat)
                    ) by (nonlinear_arith)
                        requires
                            stride > 0,
                            sx < width, sy < height,
                            dst_x + (width as nat) <= stride,
                            (dst_y + (height as nat)) * stride <= plane.len();
                    assert(
                        (s == 0u8 ==> (sx == x && sy == y))
                            && (s == 1u8 ==> (sx == x && sy == y + 1))
                            && (s == 2u8 ==> (sx == x + 1 && sy == y))
                            && (s == 3u8 ==> (sx == x + 1 && sy == y + 1))
                    );
                    assert(
                        (s < 1u8 ==> (sy as nat) * (width as nat) + (sx as nat) != ((y as nat + 1) * (width as nat) + (x as nat)))
                            && (s < 2u8 && x + 1 < width ==> (sy as nat) * (width as nat) + (sx as nat) != ((y as nat) * (width as nat) + (x as nat + 1)))
                            && (s < 3u8 && x + 1 < width ==> (sy as nat) * (width as nat) + (sx as nat) != ((y as nat + 1) * (width as nat) + (x as nat + 1)))
                    ) by (nonlinear_arith)
                        requires
                            width > 0, height > 0,
                            s < 4u8,
                            x < width, y < height,
                            s == 0u8 ==> (sx == x && sy == y),
                            s == 1u8 ==> (sx == x && sy == y + 1),
                            s == 2u8 ==> (sx == x + 1 && sy == y),
                            s == 3u8 ==> (sx == x + 1 && sy == y + 1);
                }
                let abs_val: i32 = if REVERSIBLE {
                    mag as i32
                } else {
                    (((2_i64 * (mag as i64) + 1_i64) * step) >> 1) as i32
                };
                let val = if (raw & 1) != 0 { -abs_val } else { abs_val };
                let dst_idx = (dst_y + usize::from(sy)) * stride + (dst_x + usize::from(sx));
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost p_before = plane@;
                    let ghost w_before = ghost_words@;
                    let ghost ce_before = cur_exp@;
                }
                plane[dst_idx] = val;
                let exp = if s == 1 || s == 3 {
                    (64 - bin.leading_zeros()) as u8
                } else {
                    0
                };
                if s == 1 {
                    if exp > cur_exp[col] {
                        cur_exp[col] = exp;
                    }
                } else if s == 3 {
                    cur_exp[col + 1] = exp;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    let local_idx = (sy as int) * (width as int) + (sx as int);
                    assert(
                        (((emb_k >> s) & 1u8) == if (emb_k & (1u8 << s)) != 0u8 { 1u8 } else { 0u8 })
                            && (((emb_1 >> s) & 1u8) == if (emb_1 & (1u8 << s)) != 0u8 { 1u8 } else { 0u8 })
                            && ((1u64 << (mn as u64)) - 1u64) as u64 == crate::specs::low_mask_u64(mn)
                            && ((((emb_1 >> s) & 1u8) as u64) << (mn as u64))
                                == if (emb_1 & (1u8 << s)) != 0u8 { 1u64 << (mn as u64) } else { 0u64 }
                    ) by (bit_vector) requires s < 4u8, mn <= 32u8;
                    let new_word = mag | HT_COMPACT_EMPTY_SIG | ((raw & 1u64) << 39u64);
                    plane_direct_update_preserves(
                        p_before, orig_plane@, w_before, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                        sx, sy, mag, raw,
                    );
                    *ghost_words = Ghost(w_before.update(local_idx, new_word));
                    let g_exp = (64 - vstd::std_specs::bits::u64_leading_zeros(bin)) as u8;
                    if s == 1 {
                        assert(cur_exp@ =~= ce_before.update(
                            col as int,
                            if g_exp > ce_before[col as int] { g_exp } else { ce_before[col as int] },
                        ));
                    }
                    fast_sample_step_proof(
                        width, height, w_before, ghost_words@, magsgn.ghost_state@, magsgn.buf, magsgn.bits,
                        prev_exp@, ce_before, cur_exp@, quads_per_row, magsgn.ghost_stats@, quad@, col, completed_u,
                        shift, s, mn, raw, mag, g_exp,
                    );
                    crate::specs::magsgn_read_bits_props(magsgn.ghost_state@, mn as nat);
                    let old_buf = magsgn.buf;
                    let old_bits = magsgn.bits;
                    if old_bits - mn < 64 {
                        assert(((old_buf >> (mn as u64)) >> ((old_bits - mn) as u64)) == 0u64) by (bit_vector)
                            requires
                                mn <= 32u8, mn <= old_bits, old_bits <= 64u8,
                                sub(old_bits as u64, mn as u64) < 64u64,
                                (old_bits < 64u8 ==> (old_buf >> (old_bits as u64)) == 0u64);
                    }
                    magsgn.ghost_state = Ghost(crate::specs::magsgn_read_bits_spec(magsgn.ghost_state@, mn as nat).1);
                    let st = magsgn.ghost_stats@;
                    magsgn.ghost_stats = Ghost(super::Tier1PassStatistics {
                        coefficients_scanned: (st.coefficients_scanned + 1) as u32,
                        coding_symbols: (st.coding_symbols + 1) as u32,
                        newly_significant: (st.newly_significant + 1) as u32,
                        ..st
                    });
                }
                magsgn.buf >>= u64::from(mn);
                magsgn.bits -= mn;
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let st = magsgn.ghost_stats@;
                    magsgn.ghost_stats = Ghost(super::Tier1PassStatistics {
                        coefficients_scanned: (st.coefficients_scanned + 1) as u32,
                        ..st
                    });
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                cur_scanned = cur_scanned + 1;
            }
        }
        s += 1;
    }
    true
}

/// Emit one quad and decode MagSgn samples directly into the `i32` Mallat plane.
#[allow(
    clippy::too_many_arguments,
    reason = "Single-pass direct-to-plane quad emitter links metadata and MagSgn on stack state."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(80),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(ghost_words)@.len() == (width as nat) * (height as nat),
            old(ghost_words)@.len() <= 4096,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            row0_base == (dst_y + 2 * row) * stride + dst_x,
            step >= 0,
            REVERSIBLE ==> step == 1,
            max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
            count@ == (width as nat) * (height as nat),
            quads_per_row == (width as nat + 1) / 2,
            quads_per_row <= 32,
            col < quads_per_row,
            2 * row < height,
            1 <= maximum_u <= 32,
            shift <= 30,
            u_val >= 1,
            sig == ((word >> 4u16) & 0x0fu16) as u8,
            initial == (row == 0),
            old(readers).wf(cleanup_len@, count@),
            old(readers).ghost_ticks@ < count@ * 2,
            old(magsgn).wf(cleanup_len@, count@, scanned_before(width, height, row, col)),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned_before(width, height, row, col),
            old(magsgn).ghost_stats@.coding_symbols <= scanned_before(width, height, row, col),
            old(magsgn).ghost_stats@.newly_significant <= scanned_before(width, height, row, col),
            old(readers).ghost_significant@ <= scanned_before(width, height, row, col),
            words_unvisited_empty(old(ghost_words)@, width, height, row, col),
            plane_matches_direct_words(
                old(plane)@, orig_plane@, old(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
            ),
            !*old(nonzero) ==> plane_block_zero(old(plane)@, stride, dst_x, dst_y, width, height),
            forall|k: int| 0 <= k < quads_per_row + 1 ==> prev_exp@[k] <= 33u8,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
            col == 0 ==> forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] == 0u8,
            old(readers).ghost_quads@.len() == row * quads_per_row + col,
            col > 0 ==> crate::specs::ht_plane_quads(
                plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                quads_per_row as nat, old(readers).ghost_quads@.len(),
            ) == (
                Ok::<(), crate::DecodeError>(()),
                fast_plane_view(width, height, old(ghost_words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@),
            ),
            col == 0 ==> (
                start_cur_exp@.len() == quads_per_row + 1
                && crate::specs::ht_plane_quads(
                    plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                    quads_per_row as nat, old(readers).ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    crate::specs::HtPlaneState {
                        current: start_cur_exp@,
                        ..fast_plane_view(width, height, old(ghost_words)@, old(magsgn).view_state(), prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@)
                    },
                )
            ),
        ensures
            final(plane).len() == old(plane).len(),
            final(ghost_words)@.len() == old(ghost_words)@.len(),
            result ==> ({
                let input = crate::specs::HtMetadataQuadInput {
                    index: col, row, width, height, maximum_u, word, context: ctx,
                    significance: sig, u_value: u_val, initial,
                };
                let emit = crate::specs::ht_metadata_emit(
                    old(readers).view_state(), old(readers).ghost_quads@, old(readers).ghost_significant@, input,
                );
                let next_scanned = scanned_before(width, height, row, (col + 1) as usize);
                emit.0 == Ok::<(), crate::DecodeError>(())
                    && final(readers).wf(cleanup_len@, count@)
                    && final(readers).view_state() == emit.1
                    && final(readers).ghost_ticks@ == old(readers).ghost_ticks@ + 1
                    && final(readers).ghost_quads@ == emit.2
                    && final(readers).ghost_meta_prev@ == old(readers).ghost_meta_prev@
                    && final(readers).ghost_significant@ == emit.3
                    && final(readers).ghost_significant@ <= next_scanned
                    && final(magsgn).wf(cleanup_len@, count@, next_scanned)
                    && final(magsgn).ghost_stats@.coefficients_scanned == next_scanned
                    && final(magsgn).ghost_stats@.coding_symbols <= next_scanned
                    && final(magsgn).ghost_stats@.newly_significant <= next_scanned
                    && words_unvisited_empty(final(ghost_words)@, width, height, row, (col + 1) as usize)
                    && plane_matches_direct_words(
                        final(plane)@, orig_plane@, final(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                    )
                    && (!*final(nonzero) ==> (!*old(nonzero) && plane_block_zero(final(plane)@, stride, dst_x, dst_y, width, height)))
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (col + 1 < quads_per_row ==> crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(ghost_words)@, final(magsgn).view_state(), prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@),
                    ))
                    && (col + 1 == quads_per_row ==> crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(width, height, final(ghost_words)@, final(magsgn).view_state(), final(cur_exp)@, prev_exp@, quads_per_row, final(magsgn).ghost_stats@),
                    ))
            }),
    )
)]
#[inline(always)]
fn emit_and_decode_quad_i32<const REVERSIBLE: bool>(
    plane: &mut [i32],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] readers: &mut FastCleanupReaders<
        '_,
    >,
    magsgn: &mut FastMagSgn<'_>,
    prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    row0_base: usize,
    quads_per_row: usize,
    row: usize,
    col: usize,
    maximum_u: u8,
    shift: u8,
    step: i64,
    max_mag: u64,
    nonzero: &mut bool,
    word: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] ctx: u8,
    sig: u8,
    u_val: u8,
    initial: bool,
    #[cfg(verus_keep_ghost)] ghost_words: &mut Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] orig_plane: Ghost<Seq<i32>>,
    #[cfg(verus_keep_ghost)] plane_start: Ghost<crate::specs::HtPlaneState>,
    #[cfg(verus_keep_ghost)] start_cur_exp: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
) -> bool {
    if u_val > maximum_u {
        return false;
    }
    let x = (col * 2) as u16;
    let y = (row * 2) as u16;
    let has_x1 = x + 1 < width;
    let has_y1 = y + 1 < height;
    if !has_x1 && (sig & 0x0c) != 0 {
        return false;
    }
    if !has_y1 && (sig & 0x0a) != 0 {
        return false;
    }

    let completed_u = if initial {
        u_val
    } else {
        let e = if prev_exp[col] > prev_exp[col + 1] {
            prev_exp[col]
        } else {
            prev_exp[col + 1]
        };
        let gamma = (sig & sig.wrapping_sub(1)) != 0;
        let kappa = if gamma && e > 2 { e - 2 } else { 0 };
        let cu = u_val + kappa;
        if cu > maximum_u {
            return false;
        }
        cu
    };

    if sig != 0 && (REVERSIBLE || step > 0) {
        *nonzero = true;
    }

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost new_quad = super::HtQuadMetadata {
            x, y, context: ctx, initial_row: initial, significance: sig,
            embedded_magnitude: ((word >> 8u16) & 0x0fu16) as u8,
            embedded_bit_mask: ((word >> 12u16) & 0x0fu16) as u8,
            u_offset: word & 8u16 != 0, u_base: u_val,
            codeword_bits: (word & 7u16) as u8,
        };
        let ghost before_quads = readers.ghost_quads@;
        let ghost before_scanned = scanned_before(width, height, row, col);
        let ghost before_words = ghost_words@;
    }

    let emb_1 = ((word >> 8) & 0x0f) as u8;
    let emb_k = ((word >> 12) & 0x0f) as u8;
    #[cfg(verus_keep_ghost)]
    proof! {
        scanned_before_props(width, height, row, col);
        assert(sig <= 15u8) by (bit_vector) requires sig == ((word >> 4u16) & 0x0fu16) as u8;
        assert(y * width + x < width * height) by (nonlinear_arith)
            requires x < width, y < height;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            (y as int) * (width as int) + (x as int), width as int, y as int, x as int,
        );
        if has_y1 {
            assert((y + 1) * width + x < width * height) by (nonlinear_arith)
                requires x < width, y + 1 < height;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                ((y + 1) as int) * (width as int) + (x as int), width as int, (y + 1) as int, x as int,
            );
        }
        if has_x1 {
            assert(y * width + (x + 1) < width * height) by (nonlinear_arith)
                requires x + 1 < width, y < height;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                (y as int) * (width as int) + ((x + 1) as int), width as int, y as int, (x + 1) as int,
            );
        }
        if has_x1 && has_y1 {
            assert((y + 1) * width + (x + 1) < width * height) by (nonlinear_arith)
                requires x + 1 < width, y + 1 < height;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                ((y + 1) as int) * (width as int) + ((x + 1) as int), width as int, (y + 1) as int, (x + 1) as int,
            );
        }
    }
    let ok = if completed_u <= 12 && has_x1 && has_y1 {
        decode_quad_fast_48_i32::<REVERSIBLE>(
            plane,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            stride,
            dst_x,
            dst_y,
            row0_base,
            quads_per_row,
            col,
            x,
            y,
            sig,
            emb_1,
            emb_k,
            completed_u,
            shift,
            step,
            max_mag,
            #[cfg(verus_keep_ghost)]
            ghost_words,
            #[cfg(verus_keep_ghost)]
            orig_plane,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(new_quad)),
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(before_scanned)),
        )
    } else {
        decode_quad_general_i32::<REVERSIBLE>(
            plane,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            stride,
            dst_x,
            dst_y,
            quads_per_row,
            col,
            x,
            y,
            sig,
            emb_1,
            emb_k,
            completed_u,
            shift,
            step,
            max_mag,
            #[cfg(verus_keep_ghost)]
            ghost_words,
            #[cfg(verus_keep_ghost)]
            orig_plane,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(new_quad)),
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(before_scanned)),
        )
    };
    if !ok {
        return false;
    }

    #[cfg(verus_keep_ghost)]
    readers.record_emit_quad(
        width,
        height,
        quads_per_row,
        row,
        col,
        maximum_u,
        sig,
        u_val,
        word,
        ctx,
        initial,
        cleanup_len,
        count,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        let k = before_quads.len();
        crate::specs::ht_plane_quads_prefix_indep(
            plane_start@, before_quads, readers.ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
            quads_per_row as nat, k,
        );
        reveal_with_fuel(crate::specs::ht_plane_quads, 2);
        assert(k == quads_per_row * row + col) by (nonlinear_arith)
            requires k == row * quads_per_row + col;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(row as int, col as int, quads_per_row as int);
        vstd::arithmetic::div_mod::lemma_small_mod(col as nat, quads_per_row as nat);
        assert((k as int) % (quads_per_row as int) == col as int);
        if col == 0 {
            assert(old(cur_exp)@.subrange(0, (quads_per_row + 1) as int)
                =~= Seq::new((quads_per_row + 1) as nat, |_i: int| 0u8));
            assert(Seq::new(start_cur_exp@.len(), |_i: int| 0u8)
                =~= old(cur_exp)@.subrange(0, (quads_per_row + 1) as int));
        }
        assert((sig & 0xf0u8) == 0u8) by (bit_vector) requires sig == ((word >> 4u16) & 0x0fu16) as u8;
        assert forall|ki: int|
            0 <= ki < ghost_words@.len()
                && (ki / (width as int) >= 2 * row + 2
                    || (ki / (width as int) >= 2 * row && ki % (width as int) >= 2 * (col + 1)))
            implies #[trigger] ghost_words@[ki] == HT_COMPACT_EMPTY by {
            let ky = ki / (width as int);
            let kx = ki % (width as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ki, width as int);
            assert(ki == ky * (width as int) + kx);
            assert(ki != (y as int * width as int + x as int));
            if has_y1 { assert(ki != ((y as int + 1) * width as int + x as int)); }
            if has_x1 { assert(ki != (y as int * width as int + x as int + 1)); }
            if has_x1 && has_y1 { assert(ki != ((y as int + 1) * width as int + x as int + 1)); }
            assert(ghost_words@[ki] == before_words[ki]);
        }
    }
    true
}

#[allow(
    clippy::too_many_arguments,
    reason = "Single-pass direct-to-plane quad-pair step operates directly on stack arrays."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(40),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(ghost_words)@.len() == (width as nat) * (height as nat),
            old(ghost_words)@.len() <= 4096,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            row0_base == (dst_y + 2 * row) * stride + dst_x,
            step >= 0,
            REVERSIBLE ==> step == 1,
            max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
            count@ == (width as nat) * (height as nat),
            quads_per_row == (width as nat + 1) / 2,
            quads_per_row <= 32,
            2 * row < height,
            (row + 1) * quads_per_row <= count@,
            initial == (row == 0),
            1 <= maximum_u <= 32,
            shift <= 30,
            pair % 2 == 0,
            pair < quads_per_row,
            *old(left_ctx) <= 7,
            start_cur_exp@.len() == quads_per_row + 1,
            old(readers).wf(cleanup_len@, count@),
            old(readers).ghost_ticks@ == 2 * (row * quads_per_row + pair),
            old(readers).view_state().mel_events <= 2 * (row * quads_per_row + pair),
            old(readers).ghost_quads@.len() == row * quads_per_row + pair,
            old(magsgn).wf(cleanup_len@, count@, scanned_before(width, height, row, pair)),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned_before(width, height, row, pair),
            old(magsgn).ghost_stats@.coding_symbols <= scanned_before(width, height, row, pair),
            old(magsgn).ghost_stats@.newly_significant <= scanned_before(width, height, row, pair),
            old(readers).ghost_significant@ <= scanned_before(width, height, row, pair),
            words_unvisited_empty(old(ghost_words)@, width, height, row, pair),
            plane_matches_direct_words(
                old(plane)@, orig_plane@, old(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
            ),
            !*old(nonzero) ==> plane_block_zero(old(plane)@, stride, dst_x, dst_y, width, height),
            pat_matches_seq(prev_pat@, old(readers).ghost_meta_prev@, quads_per_row),
            pat_matches_seq(old(cur_pat)@, old(cur_pat_seq)@, quads_per_row),
            forall|k: int| 0 <= k < quads_per_row + 1 ==> prev_exp@[k] <= 33u8,
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] <= 33u8,
            pair == 0 ==> forall|k: int| 0 <= k < quads_per_row + 1 ==> old(cur_exp)@[k] == 0u8,
            pair == 0 ==> crate::specs::ht_plane_quads(
                plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                quads_per_row as nat, old(readers).ghost_quads@.len(),
            ) == (
                Ok::<(), crate::DecodeError>(()),
                crate::specs::HtPlaneState {
                    current: start_cur_exp@,
                    ..fast_plane_view(
                        width, height, old(ghost_words)@, old(magsgn).view_state(),
                        prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@,
                    )
                },
            ),
            pair > 0 ==> crate::specs::ht_plane_quads(
                plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                quads_per_row as nat, old(readers).ghost_quads@.len(),
            ) == (
                Ok::<(), crate::DecodeError>(()),
                fast_plane_view(
                    width, height, old(ghost_words)@, old(magsgn).view_state(),
                    prev_exp@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@,
                ),
            ),
        ensures
            final(plane).len() == old(plane).len(),
            final(ghost_words)@.len() == old(ghost_words)@.len(),
            result ==> ({
                let next_q = if pair + 2 <= quads_per_row { (pair + 2) as usize } else { quads_per_row };
                let pair_in = crate::specs::HtMetadataPairState {
                    readers: old(readers).view_state(),
                    quads: old(readers).ghost_quads@,
                    current: old(cur_pat_seq)@,
                    significant: old(readers).ghost_significant@,
                    left: *old(left_ctx),
                };
                *final(left_ctx) <= 7
                    && final(readers).wf(cleanup_len@, count@)
                    && final(readers).ghost_meta_prev@ == old(readers).ghost_meta_prev@
                    && final(readers).ghost_ticks@ == 2 * (row * quads_per_row + next_q)
                    && final(readers).view_state().mel_events <= 2 * (row * quads_per_row + next_q)
                    && final(readers).ghost_quads@.len() == row * quads_per_row + next_q
                    && final(magsgn).wf(cleanup_len@, count@, scanned_before(width, height, row, next_q))
                    && final(magsgn).ghost_stats@.coefficients_scanned == scanned_before(width, height, row, next_q)
                    && final(magsgn).ghost_stats@.coding_symbols <= scanned_before(width, height, row, next_q)
                    && final(magsgn).ghost_stats@.newly_significant <= scanned_before(width, height, row, next_q)
                    && final(readers).ghost_significant@ <= scanned_before(width, height, row, next_q)
                    && words_unvisited_empty(final(ghost_words)@, width, height, row, next_q)
                    && plane_matches_direct_words(
                        final(plane)@, orig_plane@, final(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                    )
                    && (!*final(nonzero) ==> (!*old(nonzero) && plane_block_zero(final(plane)@, stride, dst_x, dst_y, width, height)))
                    && pat_matches_seq(final(cur_pat)@, final(cur_pat_seq)@, quads_per_row)
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(cur_exp)@[k] <= 33u8)
                    && (next_q < quads_per_row ==> crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(
                            width, height, final(ghost_words)@, final(magsgn).view_state(),
                            prev_exp@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@,
                        ),
                    ))
                    && (next_q == quads_per_row ==> crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(
                            width, height, final(ghost_words)@, final(magsgn).view_state(),
                            final(cur_exp)@, prev_exp@, quads_per_row, final(magsgn).ghost_stats@,
                        ),
                    ))
                    && crate::specs::raw_metadata_pair(
                        pair_in, old(readers).ghost_meta_prev@, pair as nat, row as nat, width, height, maximum_u, initial,
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        crate::specs::HtMetadataPairState {
                            readers: final(readers).view_state(),
                            quads: final(readers).ghost_quads@,
                            current: final(cur_pat_seq)@,
                            significant: final(readers).ghost_significant@,
                            left: *final(left_ctx),
                        },
                    )
            }),
    )
)]
#[inline(always)]
fn decode_fast_ht_pair_i32<const REVERSIBLE: bool>(
    plane: &mut [i32],
    readers: &mut FastCleanupReaders<'_>,
    magsgn: &mut FastMagSgn<'_>,
    prev_pat: &[u8; 36],
    cur_pat: &mut [u8; 36],
    prev_exp: &[u8; 34],
    cur_exp: &mut [u8; 34],
    left_ctx: &mut u8,
    width: u16,
    height: u16,
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    row0_base: usize,
    quads_per_row: usize,
    row: usize,
    pair: usize,
    initial: bool,
    maximum_u: u8,
    shift: u8,
    step: i64,
    max_mag: u64,
    nonzero: &mut bool,
    #[cfg(verus_keep_ghost)] ghost_words: &mut Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] orig_plane: Ghost<Seq<i32>>,
    #[cfg(verus_keep_ghost)] cur_pat_seq: &mut Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] plane_start: Ghost<crate::specs::HtPlaneState>,
    #[cfg(verus_keep_ghost)] start_cur_exp: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost pair_in = crate::specs::HtMetadataPairState {
            readers: readers.view_state(),
            quads: readers.ghost_quads@,
            current: cur_pat_seq@,
            significant: readers.ghost_significant@,
            left: *left_ctx,
        };
    }

    let Some((w0, ctx0, sig0, w1, ctx1, sig1, u_vals)) = decode_fast_ht_pair_words(
        readers,
        prev_pat,
        cur_pat,
        left_ctx,
        quads_per_row,
        row,
        pair,
        initial,
        #[cfg(verus_keep_ghost)]
        cur_pat_seq,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
    ) else {
        return false;
    };

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost r_after_words = crate::specs::raw_metadata_words(
            pair_in.readers, pair_in.current, pair_in.left,
            readers.ghost_meta_prev@, pair as nat, initial,
        ).1;
        let ghost r_after_u = readers.view_state();
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(row * quads_per_row + pair < (row + 1) * quads_per_row) by (nonlinear_arith)
            requires pair < quads_per_row;
        if pair + 1 < quads_per_row {
            assert(row * quads_per_row + pair + 1 < (row + 1) * quads_per_row) by (nonlinear_arith)
                requires pair + 1 < quads_per_row;
        }
    }

    if !emit_and_decode_quad_i32::<REVERSIBLE>(
        plane,
        readers,
        magsgn,
        prev_exp,
        cur_exp,
        width,
        height,
        stride,
        dst_x,
        dst_y,
        row0_base,
        quads_per_row,
        row,
        pair,
        maximum_u,
        shift,
        step,
        max_mag,
        nonzero,
        w0,
        ctx0,
        sig0,
        u_vals[0],
        initial,
        #[cfg(verus_keep_ghost)]
        ghost_words,
        #[cfg(verus_keep_ghost)]
        orig_plane,
        #[cfg(verus_keep_ghost)]
        plane_start,
        #[cfg(verus_keep_ghost)]
        start_cur_exp,
        #[cfg(verus_keep_ghost)]
        cleanup_len,
        #[cfg(verus_keep_ghost)]
        count,
    ) {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost r_after_e0 = readers.view_state();
        let ghost quads_after_e0 = readers.ghost_quads@;
        let ghost sig_after_e0 = readers.ghost_significant@;
    }
    let has_q1 = pair + 1 < quads_per_row;
    if has_q1
        && !emit_and_decode_quad_i32::<REVERSIBLE>(
            plane,
            readers,
            magsgn,
            prev_exp,
            cur_exp,
            width,
            height,
            stride,
            dst_x,
            dst_y,
            row0_base,
            quads_per_row,
            row,
            pair + 1,
            maximum_u,
            shift,
            step,
            max_mag,
            nonzero,
            w1,
            ctx1,
            sig1,
            u_vals[1],
            initial,
            #[cfg(verus_keep_ghost)]
            ghost_words,
            #[cfg(verus_keep_ghost)]
            orig_plane,
            #[cfg(verus_keep_ghost)]
            plane_start,
            #[cfg(verus_keep_ghost)]
            start_cur_exp,
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        )
    {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::lemma_raw_metadata_pair_combine(
            pair_in, readers.ghost_meta_prev@, pair as nat, row as nat, width, height, maximum_u, initial,
            w0, ctx0, sig0, w1, ctx1, sig1, u_vals, cur_pat_seq@, *left_ctx,
            r_after_words, r_after_u,
            r_after_e0, quads_after_e0, sig_after_e0,
            readers.view_state(), readers.ghost_quads@, readers.ghost_significant@,
        );
    }
    true
}

#[allow(
    clippy::too_many_arguments,
    clippy::manual_swap,
    reason = "Single-pass direct-to-plane quad-row decoder operates directly on stack arrays."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(40),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            old(ghost_words)@.len() == (width as nat) * (height as nat),
            old(ghost_words)@.len() <= 4096,
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            step >= 0,
            REVERSIBLE ==> step == 1,
            max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
            count@ == (width as nat) * (height as nat),
            quads_per_row == (width as nat + 1) / 2,
            quads_per_row <= 32,
            2 * row < height,
            1 <= maximum_u <= 32,
            shift <= 30,
            old(readers).wf(cleanup_len@, count@),
            old(readers).ghost_ticks@ == 2 * row * quads_per_row,
            old(readers).view_state().mel_events <= 2 * row * quads_per_row,
            old(magsgn).wf(cleanup_len@, count@, scanned_before(width, height, row, 0)),
            old(magsgn).ghost_stats@.coefficients_scanned == scanned_before(width, height, row, 0),
            old(magsgn).ghost_stats@.coding_symbols <= scanned_before(width, height, row, 0),
            old(magsgn).ghost_stats@.newly_significant <= scanned_before(width, height, row, 0),
            old(readers).ghost_significant@ <= scanned_before(width, height, row, 0),
            words_unvisited_empty(old(ghost_words)@, width, height, row, 0),
            plane_matches_direct_words(
                old(plane)@, orig_plane@, old(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
            ),
            !*old(nonzero) ==> plane_block_zero(old(plane)@, stride, dst_x, dst_y, width, height),
            pat_matches_seq(old(prev_pat)@, old(readers).ghost_meta_prev@, quads_per_row),
            forall|k: int| 0 <= k < quads_per_row + 1 ==> old(prev_exp)@[k] <= 33u8,
            old(readers).ghost_quads@.len() == row * quads_per_row,
            crate::specs::ht_plane_quads(
                plane_start@, old(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                quads_per_row as nat, old(readers).ghost_quads@.len(),
            ) == (
                Ok::<(), crate::DecodeError>(()),
                fast_plane_view(
                    width, height, old(ghost_words)@, old(magsgn).view_state(),
                    old(prev_exp)@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@,
                ),
            ),
        ensures
            final(plane).len() == old(plane).len(),
            final(ghost_words)@.len() == old(ghost_words)@.len(),
            result ==> ({
                let row_in = crate::specs::HtMetadataRowState {
                    readers: old(readers).view_state(),
                    quads: old(readers).ghost_quads@,
                    previous: old(readers).ghost_meta_prev@,
                    significant: old(readers).ghost_significant@,
                };
                let row_out = crate::specs::raw_metadata_row(row_in, row as nat, width, height, maximum_u);
                let next_scanned = scanned_before(width, height, (row + 1) as usize, 0);
                row_out.0 == Ok::<(), crate::DecodeError>(())
                    && row_out == (Ok::<(), crate::DecodeError>(()), row_out.1)
                    && final(readers).wf(cleanup_len@, count@)
                    && final(readers).view_state() == row_out.1.readers
                    && final(readers).ghost_ticks@ == 2 * (row + 1) * quads_per_row
                    && final(readers).view_state().mel_events <= 2 * (row + 1) * quads_per_row
                    && final(readers).ghost_quads@ == row_out.1.quads
                    && final(readers).ghost_quads@.len() == (row + 1) * quads_per_row
                    && final(readers).ghost_significant@ == row_out.1.significant
                    && final(readers).ghost_significant@ <= next_scanned
                    && final(readers).ghost_meta_prev@ == row_out.1.previous
                    && pat_matches_seq(final(prev_pat)@, final(readers).ghost_meta_prev@, quads_per_row)
                    && final(magsgn).wf(cleanup_len@, count@, next_scanned)
                    && final(magsgn).ghost_stats@.coefficients_scanned == next_scanned
                    && final(magsgn).ghost_stats@.coding_symbols <= next_scanned
                    && final(magsgn).ghost_stats@.newly_significant <= next_scanned
                    && words_unvisited_empty(final(ghost_words)@, width, height, (row + 1) as usize, 0)
                    && plane_matches_direct_words(
                        final(plane)@, orig_plane@, final(ghost_words)@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                    )
                    && (!*final(nonzero) ==> (!*old(nonzero) && plane_block_zero(final(plane)@, stride, dst_x, dst_y, width, height)))
                    && (forall|k: int| 0 <= k < quads_per_row + 1 ==> final(prev_exp)@[k] <= 33u8)
                    && crate::specs::ht_plane_quads(
                        plane_start@, final(readers).ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                        quads_per_row as nat, final(readers).ghost_quads@.len(),
                    ) == (
                        Ok::<(), crate::DecodeError>(()),
                        fast_plane_view(
                            width, height, final(ghost_words)@, final(magsgn).view_state(),
                            final(prev_exp)@, final(cur_exp)@, quads_per_row, final(magsgn).ghost_stats@,
                        ),
                    )
            }),
    )
)]
fn decode_fast_ht_row_i32<const REVERSIBLE: bool>(
    plane: &mut [i32],
    readers: &mut FastCleanupReaders<'_>,
    magsgn: &mut FastMagSgn<'_>,
    prev_pat: &mut [u8; 36],
    cur_pat: &mut [u8; 36],
    prev_exp: &mut [u8; 34],
    cur_exp: &mut [u8; 34],
    width: u16,
    height: u16,
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    quads_per_row: usize,
    row: usize,
    maximum_u: u8,
    shift: u8,
    step: i64,
    max_mag: u64,
    nonzero: &mut bool,
    #[cfg(verus_keep_ghost)] ghost_words: &mut Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] orig_plane: Ghost<Seq<i32>>,
    #[cfg(verus_keep_ghost)] plane_start: Ghost<crate::specs::HtPlaneState>,
    #[cfg(verus_keep_ghost)] cleanup_len: Ghost<nat>,
    #[cfg(verus_keep_ghost)] count: Ghost<nat>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start_cur_exp = cur_exp@.subrange(0, (quads_per_row + 1) as int);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(
            dst_y + 2 * row < plane.len()
                && (dst_y + 2 * row) * stride <= plane.len()
                && (dst_y + 2 * row) * stride + dst_x < plane.len()
        ) by (nonlinear_arith)
            requires
                stride > 0,
                2 * row < height, width > 0,
                dst_x + (width as nat) <= stride,
                (dst_y + (height as nat)) * stride <= plane.len();
    }
    let row0_base = (dst_y + 2 * row) * stride + dst_x;
    if quads_per_row > 32 || stride < usize::from(width) {
        return false;
    }
    let has_row1 = 2 * row + 1 < usize::from(height);
    #[cfg(verus_keep_ghost)]
    proof! {
        if has_row1 {
            assert(row0_base + stride + (width as nat) <= plane.len()) by (nonlinear_arith)
                requires
                    row0_base == (dst_y + 2 * row) * stride + dst_x,
                    2 * row + 1 < height,
                    dst_x + (width as nat) <= stride,
                    (dst_y + (height as nat)) * stride <= plane.len();
        } else {
            assert(row0_base + (width as nat) <= plane.len()) by (nonlinear_arith)
                requires
                    row0_base == (dst_y + 2 * row) * stride + dst_x,
                    2 * row < height,
                    dst_x + (width as nat) <= stride,
                    (dst_y + (height as nat)) * stride <= plane.len();
        }
    }
    let req_len = if has_row1 {
        row0_base + stride + usize::from(width)
    } else {
        row0_base + usize::from(width)
    };
    if req_len > plane.len() {
        return false;
    }
    let initial = row == 0;
    *cur_pat = [0_u8; 36];
    *cur_exp = [0_u8; 34];
    let mut left_ctx = 0_u8;
    let mut pair = 0_usize;

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost start_row = crate::specs::HtMetadataRowState {
            readers: readers.view_state(),
            quads: readers.ghost_quads@,
            previous: readers.ghost_meta_prev@,
            significant: readers.ghost_significant@,
        };
        let ghost start_pair = crate::specs::ht_metadata_row_initial(start_row);
    }
    #[cfg(verus_keep_ghost)]
    let mut cur_pat_seq: Ghost<Seq<u8>> =
        verus_exec_expr!(Ghost(Seq::new(quads_per_row as nat, |_i: int| 0u8)));
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::proofs::spec_properties::ht_quad_count_is_bounded_by_samples(width as nat, height as nat);
        assert(2 * (row * quads_per_row) == 2 * row * quads_per_row) by (nonlinear_arith);
        assert((row + 1) * quads_per_row <= (width as nat) * (height as nat)) by (nonlinear_arith)
            requires
                quads_per_row == (width as nat + 1) / 2,
                row + 1 <= (height as nat + 1) / 2,
                quads_per_row * ((height as nat + 1) / 2) <= (width as nat) * (height as nat);
        assert(pat_matches_seq(cur_pat@, cur_pat_seq@, quads_per_row));
        assert(cur_exp@.subrange(0, (quads_per_row + 1) as int)
            =~= Seq::new((quads_per_row + 1) as nat, |_i: int| 0u8));
        assert(crate::specs::HtPlaneState {
            current: start_cur_exp,
            ..fast_plane_view(
                width, height, ghost_words@, magsgn.view_state(),
                prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
            )
        } == fast_plane_view(
            width, height, old(ghost_words)@, old(magsgn).view_state(),
            old(prev_exp)@, old(cur_exp)@, quads_per_row, old(magsgn).ghost_stats@,
        ));
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                width > 0 && height > 0,
                plane.len() == old(plane).len(),
                ghost_words@.len() == old(ghost_words)@.len(),
                ghost_words@.len() == (width as nat) * (height as nat),
                ghost_words@.len() <= 4096,
                stride > 0,
                dst_x + (width as nat) <= stride,
                (dst_y + (height as nat)) * stride <= plane.len(),
                row0_base == (dst_y + 2 * row) * stride + dst_x,
                step >= 0,
                REVERSIBLE ==> step == 1,
                max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
                count@ == (width as nat) * (height as nat),
                quads_per_row == (width as nat + 1) / 2,
                quads_per_row <= 32,
                2 * row < height,
                (row + 1) * quads_per_row <= count@,
                initial == (row == 0),
                1 <= maximum_u <= 32,
                shift <= 30,
                pair % 2 == 0,
                pair <= quads_per_row + 1,
                left_ctx <= 7,
                start_cur_exp.len() == quads_per_row + 1,
                readers.wf(cleanup_len@, count@),
                readers.ghost_meta_prev@ == old(readers).ghost_meta_prev@,
                readers.ghost_ticks@ == 2 * (row * quads_per_row + (if pair <= quads_per_row { pair } else { quads_per_row })),
                readers.view_state().mel_events <= 2 * (row * quads_per_row + (if pair <= quads_per_row { pair } else { quads_per_row })),
                readers.ghost_quads@.len() == row * quads_per_row + (if pair <= quads_per_row { pair } else { quads_per_row }),
                magsgn.wf(cleanup_len@, count@, scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row })),
                magsgn.ghost_stats@.coefficients_scanned == scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                magsgn.ghost_stats@.coding_symbols <= scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                magsgn.ghost_stats@.newly_significant <= scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                readers.ghost_significant@ <= scanned_before(width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                words_unvisited_empty(ghost_words@, width, height, row, if pair <= quads_per_row { pair } else { quads_per_row }),
                plane_matches_direct_words(
                    plane@, orig_plane@, ghost_words@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                ),
                !*nonzero ==> (!*old(nonzero) && plane_block_zero(plane@, stride, dst_x, dst_y, width, height)),
                pair == 0 ==> crate::specs::ht_plane_quads(
                    plane_start@, readers.ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                    quads_per_row as nat, readers.ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    crate::specs::HtPlaneState {
                        current: start_cur_exp,
                        ..fast_plane_view(
                            width, height, ghost_words@, magsgn.view_state(),
                            prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
                        )
                    },
                ),
                0 < pair < quads_per_row ==> crate::specs::ht_plane_quads(
                    plane_start@, readers.ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                    quads_per_row as nat, readers.ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(
                        width, height, ghost_words@, magsgn.view_state(),
                        prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
                    ),
                ),
                pair >= quads_per_row ==> crate::specs::ht_plane_quads(
                    plane_start@, readers.ghost_quads@, width, height, maximum_u, (shift + 1) as u16,
                    quads_per_row as nat, readers.ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(
                        width, height, ghost_words@, magsgn.view_state(),
                        cur_exp@, prev_exp@, quads_per_row, magsgn.ghost_stats@,
                    ),
                ),
                pat_matches_seq(prev_pat@, readers.ghost_meta_prev@, quads_per_row),
                pat_matches_seq(cur_pat@, cur_pat_seq@, quads_per_row),
                forall|k: int| 0 <= k < quads_per_row + 1 ==> prev_exp@[k] <= 33u8,
                forall|k: int| 0 <= k < quads_per_row + 1 ==> cur_exp@[k] <= 33u8,
                pair == 0 ==> forall|k: int| 0 <= k < quads_per_row + 1 ==> cur_exp@[k] == 0u8,
                crate::specs::raw_metadata_pairs(
                    start_pair, readers.ghost_meta_prev@, row as nat, width, height, maximum_u, (pair / 2) as nat,
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    crate::specs::HtMetadataPairState {
                        readers: readers.view_state(),
                        quads: readers.ghost_quads@,
                        current: cur_pat_seq@,
                        significant: readers.ghost_significant@,
                        left: left_ctx,
                    },
                ),
            decreases (quads_per_row + 1) - pair,
        )
    )]
    while pair < quads_per_row {
        if !decode_fast_ht_pair_i32::<REVERSIBLE>(
            plane,
            readers,
            magsgn,
            prev_pat,
            cur_pat,
            prev_exp,
            cur_exp,
            &mut left_ctx,
            width,
            height,
            stride,
            dst_x,
            dst_y,
            row0_base,
            quads_per_row,
            row,
            pair,
            initial,
            maximum_u,
            shift,
            step,
            max_mag,
            nonzero,
            #[cfg(verus_keep_ghost)]
            ghost_words,
            #[cfg(verus_keep_ghost)]
            orig_plane,
            #[cfg(verus_keep_ghost)]
            &mut cur_pat_seq,
            #[cfg(verus_keep_ghost)]
            plane_start,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(start_cur_exp)),
            #[cfg(verus_keep_ghost)]
            cleanup_len,
            #[cfg(verus_keep_ghost)]
            count,
        ) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(2 * (pair / 2) == pair);
        }
        pair += 2;
    }

    *prev_pat = *cur_pat;
    let tmp_exp = *prev_exp;
    *prev_exp = *cur_exp;
    *cur_exp = tmp_exp;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(FastCleanupReaders::wf);
        readers.ghost_meta_prev = Ghost(cur_pat_seq@);
        assert(
            row * quads_per_row + quads_per_row == (row + 1) * quads_per_row
                && 2 * (row * quads_per_row + quads_per_row) == 2 * (row + 1) * quads_per_row
        ) by (nonlinear_arith);
        assert(scanned_before(width, height, row, quads_per_row)
            == scanned_before(width, height, (row + 1) as usize, 0)) by (nonlinear_arith)
            requires width > 0, height > 0, 2 * row < height, quads_per_row == (width as nat + 1) / 2;
        assert(pair / 2 == (quads_per_row + 1) / 2);
        let row_out = crate::specs::raw_metadata_row(start_row, row as nat, width, height, maximum_u);
        assert(row_out == (Ok::<(), crate::DecodeError>(()), row_out.1));
        assert forall|k: int|
            0 <= k < ghost_words@.len()
                && (k / (width as int) >= 2 * (row + 1) + 2
                    || (k / (width as int) >= 2 * (row + 1) && k % (width as int) >= 0))
            implies #[trigger] ghost_words@[k] == HT_COMPACT_EMPTY by {
            assert(k / (width as int) >= 2 * row + 2);
        }
        assert(words_unvisited_empty(ghost_words@, width, height, (row + 1) as usize, 0));
    }
    true
}

#[allow(
    clippy::too_many_arguments,
    reason = "Const-specialized direct-to-i32-plane HT cleanup decoder."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verifier::rlimit(80),
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            (width as nat) * (height as nat) <= 4096,
            significant_bitplanes > 0 && significant_bitplanes <= 31,
            zero_bitplanes < significant_bitplanes,
            ht_magnitude_bound > 0 && ht_magnitude_bound <= crate::tier1::tier1_max_ht_magnitude_bits(),
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            step >= 0,
            REVERSIBLE ==> step == 1,
            forall|r: int, c: int| 0 <= r < height && 0 <= c < width ==>
                #[trigger] old(plane)[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
        ensures
            final(plane).len() == old(plane).len(),
            result ==> ({
                let work = crate::limits::resource_work_limit(limits);
                let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
                let max_passes = (3 * ((significant_bitplanes - zero_bitplanes) as nat) - 2) as u32;
                let max_u = crate::specs::part15_cleanup_u_bound(zero_bitplanes as nat, 0, ht_magnitude_bound as nat) as u8;
                let empty = crate::specs::tier1_empty_plane(width, height).get_Ok_0();
                let seg = crate::specs::ht_parse_block_segments(body@, None, byte_limit);
                let prep = crate::specs::ht_cleanup_prepare(empty, seg.get_Ok_0().cleanup, max_passes, max_u, 0, work);
                let raw_plane = prep.get_Ok_0().0;
                seg.is_ok()
                    && seg.get_Ok_0().refinement.is_none()
                    && prep.is_ok()
                    && prep.get_Ok_0().1 == raw_plane
                    && prep.get_Ok_0().3 == (significant_bitplanes - zero_bitplanes) as u16
                    && raw_plane.width == width
                    && raw_plane.height == height
                    && raw_plane.coefficients.len() == (width as nat) * (height as nat)
                    && (forall|k: int| 0 <= k < raw_plane.coefficients.len() ==> #[trigger] raw_plane.coefficients[k].limbs.len() == 6)
                    && (forall|pr: int, pc: int| #![trigger final(plane)[pr * (stride as int) + pc]]
                        0 <= pr && 0 <= pc < stride && pr * (stride as int) + pc < final(plane).len()
                            && !(dst_y as int <= pr && pr < dst_y as int + height as int
                                 && dst_x as int <= pc && pc < dst_x as int + width as int) ==>
                            final(plane)[pr * (stride as int) + pc] == old(plane)[pr * (stride as int) + pc])
                    && (forall|r: int, c: int| #![trigger final(plane)[(dst_y as int + r) * (stride as int) + (dst_x as int + c)]]
                        0 <= r < height && 0 <= c < width ==>
                            crate::specs::ht_direct_cell_matches(
                                final(plane)[(dst_y as int + r) * (stride as int) + (dst_x as int + c)],
                                raw_plane.coefficients[r * (width as int) + c],
                                step,
                                REVERSIBLE,
                            )
                            && (!*final(nonzero) ==> final(plane)[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32))
                    && (!*final(nonzero) ==> !*old(nonzero))
            }),
    )
)]
#[inline(never)]
fn decode_fast_ht_cleanup_to_i32_plane_impl<const REVERSIBLE: bool>(
    width: u16,
    height: u16,
    significant_bitplanes: u16,
    zero_bitplanes: u16,
    ht_magnitude_bound: u8,
    body: &[u8],
    plane: &mut [i32],
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    step: i64,
    nonzero: &mut bool,
    limits: &ResourceLimits,
) -> bool {
    let eff_bp = significant_bitplanes - zero_bitplanes;
    let shift = (eff_bp - 1) as u8;
    let bound_raw = u32::from(zero_bitplanes) + 2_u32;
    let cap_limit = u32::from(ht_magnitude_bound) + 1_u32;
    let maximum_u_u32 = if bound_raw <= cap_limit {
        bound_raw
    } else {
        cap_limit
    };
    if maximum_u_u32 == 0 || maximum_u_u32 > 32 || maximum_u_u32 > u32::from(MAX_HT_MAGSGN_BITS) {
        return false;
    }
    let maximum_u = maximum_u_u32 as u8;

    let count = usize::from(width) * usize::from(height);
    #[allow(
        clippy::manual_div_ceil,
        reason = "Direct (w + 1) / 2 matches Verus spec arithmetic without div_ceil specs."
    )]
    let quads_per_row = (usize::from(width) + 1) / 2;
    #[allow(
        clippy::manual_div_ceil,
        reason = "Direct (h + 1) / 2 matches Verus spec arithmetic without div_ceil specs."
    )]
    let quad_rows = (usize::from(height) + 1) / 2;
    if quads_per_row > 32 {
        return false;
    }

    let max_mag: u64 = if REVERSIBLE {
        134_217_728_u64
    } else if step == 0 {
        0xffff_ffff_u64
    } else {
        let q = 134_217_729_i64 / step;
        if q == 0 { 0_u64 } else { ((q - 1) / 2) as u64 }
    };

    let Ok(segments) = parse_ht_block_segments(body, None, limits) else {
        return false;
    };
    let cleanup = segments.cleanup();
    let cleanup_len = cleanup.encoded().len();
    let budget = (count as u64) * 40 + (cleanup_len as u64) * 16 + 128;
    let max_work = limits.maximum_work_units();
    if budget > max_work {
        return false;
    }

    let Some(mut readers) = fast_cleanup_readers_new(
        cleanup.mel().bytes(),
        cleanup.vlc().bytes(),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(cleanup_len as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(count as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(max_work)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(quads_per_row as nat)),
    ) else {
        return false;
    };
    let mut magsgn = fast_magsgn_new(
        cleanup.mag_sgn().bytes(),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(cleanup_len as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(count as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(max_work)),
    );

    let mut prev_pat = [0_u8; 36];
    let mut cur_pat = [0_u8; 36];
    let mut prev_exp = [0_u8; 34];
    let mut cur_exp = [0_u8; 34];
    let mut nz = *nonzero;

    #[cfg(verus_keep_ghost)]
    let mut ghost_words: Ghost<Seq<u64>> =
        verus_exec_expr!(Ghost(Seq::new(count as nat, |_k: int| HT_COMPACT_EMPTY)));
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost orig_plane = plane@;
        let ghost initial_meta_row = crate::specs::HtMetadataRowState {
            readers: readers.view_state(),
            quads: Seq::empty(),
            previous: Seq::new(quads_per_row as nat, |_i: int| 0u8),
            significant: 0u16,
        };
        let ghost plane_start = fast_plane_view(
            width, height, ghost_words@, magsgn.view_state(), prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(crate::specs::raw_readers_wf(initial_meta_row.readers)) by {
            reveal(FastCleanupReaders::wf);
        };
        fast_ht_empty_coeff();
        let empty = crate::specs::tier1_empty_plane(width, height).get_Ok_0();
        assert(plane_start.output.coefficients =~= empty.coefficients);
        assert(plane_start.output == empty);
        assert(plane_start.previous =~= Seq::new((quads_per_row + 1) as nat, |_i: int| 0u8));
        assert(plane_start.current =~= Seq::new((quads_per_row + 1) as nat, |_i: int| 0u8));
        assert(0nat * (width as nat) == 0 && (if 2 <= height { 2nat } else { 1nat }) * 0nat == 0);
        assert(scanned_before(width, height, 0, 0) == 0);
        assert(pat_matches_seq(prev_pat@, readers.ghost_meta_prev@, quads_per_row));
        plane_direct_init_matches(plane@, stride, dst_x, dst_y, width, height, step, REVERSIBLE);
        reveal_with_fuel(crate::specs::ht_plane_quads, 1);
    }

    let mut row = 0_usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                row <= quad_rows,
                width > 0 && height > 0,
                orig_plane == old(plane)@,
                plane.len() == orig_plane.len(),
                ghost_words@.len() == count,
                count == (width as nat) * (height as nat),
                count <= 4096,
                stride > 0,
                dst_x + (width as nat) <= stride,
                (dst_y + (height as nat)) * stride <= plane.len(),
                step >= 0,
                REVERSIBLE ==> step == 1,
                max_mag == crate::specs::ht_direct_max_mag(step, REVERSIBLE),
                quads_per_row == (width as nat + 1) / 2,
                quad_rows == (height as nat + 1) / 2,
                quads_per_row <= 32,
                1 <= maximum_u <= 32,
                shift <= 30,
                eff_bp == (shift + 1) as u16,
                crate::specs::raw_readers_wf(initial_meta_row.readers),
                readers.wf(cleanup_len as nat, count as nat),
                readers.ghost_ticks@ == 2 * row * quads_per_row,
                readers.view_state().mel_events <= 2 * row * quads_per_row,
                magsgn.wf(cleanup_len as nat, count as nat, scanned_before(width, height, row, 0)),
                magsgn.ghost_stats@.coefficients_scanned == scanned_before(width, height, row, 0),
                magsgn.ghost_stats@.coding_symbols <= scanned_before(width, height, row, 0),
                magsgn.ghost_stats@.newly_significant <= scanned_before(width, height, row, 0),
                readers.ghost_significant@ <= scanned_before(width, height, row, 0),
                words_unvisited_empty(ghost_words@, width, height, row, 0),
                plane_matches_direct_words(
                    plane@, orig_plane, ghost_words@, stride, dst_x, dst_y, width, height, step, REVERSIBLE,
                ),
                !nz ==> (!*old(nonzero) && plane_block_zero(plane@, stride, dst_x, dst_y, width, height)),
                pat_matches_seq(prev_pat@, readers.ghost_meta_prev@, quads_per_row),
                forall|k: int| 0 <= k < quads_per_row + 1 ==> prev_exp@[k] <= 33u8,
                readers.ghost_quads@.len() == row * quads_per_row,
                crate::specs::raw_metadata_rows(initial_meta_row, width, height, maximum_u, row as nat)
                    == (
                        Ok::<(), crate::DecodeError>(()),
                        crate::specs::HtMetadataRowState {
                            readers: readers.view_state(),
                            quads: readers.ghost_quads@,
                            previous: readers.ghost_meta_prev@,
                            significant: readers.ghost_significant@,
                        },
                    ),
                crate::specs::ht_plane_quads(
                    plane_start, readers.ghost_quads@, width, height, maximum_u, eff_bp,
                    quads_per_row as nat, readers.ghost_quads@.len(),
                ) == (
                    Ok::<(), crate::DecodeError>(()),
                    fast_plane_view(
                        width, height, ghost_words@, magsgn.view_state(),
                        prev_exp@, cur_exp@, quads_per_row, magsgn.ghost_stats@,
                    ),
                ),
            decreases quad_rows - row,
        )
    )]
    while row < quad_rows {
        #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
        if crate::deadline::checkpoint_periodic(row).is_err() {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prev_row_state = crate::specs::HtMetadataRowState {
                readers: readers.view_state(),
                quads: readers.ghost_quads@,
                previous: readers.ghost_meta_prev@,
                significant: readers.ghost_significant@,
            };
        }
        if !decode_fast_ht_row_i32::<REVERSIBLE>(
            plane,
            &mut readers,
            &mut magsgn,
            &mut prev_pat,
            &mut cur_pat,
            &mut prev_exp,
            &mut cur_exp,
            width,
            height,
            stride,
            dst_x,
            dst_y,
            quads_per_row,
            row,
            maximum_u,
            shift,
            step,
            max_mag,
            &mut nz,
            #[cfg(verus_keep_ghost)]
            &mut ghost_words,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(orig_plane)),
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(plane_start)),
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(cleanup_len as nat)),
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(count as nat)),
        ) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(crate::specs::raw_metadata_rows(initial_meta_row, width, height, maximum_u, (row + 1) as nat)
                == crate::specs::raw_metadata_row(prev_row_state, row as nat, width, height, maximum_u));
        }
        row += 1;
    }

    if !readers.finish_claims(
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(cleanup_len as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(count as nat)),
    ) {
        return false;
    }
    if !magsgn.finish_check(
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(cleanup_len as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(count as nat)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(scanned_before(width, height, quad_rows, 0))),
    ) {
        return false;
    }

    *nonzero = nz;

    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(plane_matches_direct_words);
        reveal(plane_block_zero);
        lemma_ht_vlc_initial_ok();
        lemma_ht_vlc_non_initial_ok();
        let end_r = readers.view_state();
        crate::specs::raw_metadata_rows_mono(initial_meta_row, width, height, maximum_u, quad_rows as nat);
        assert(crate::specs::claims_bounded(end_r, end_r.mel_last_byte, end_r.vlc_last_byte));
        crate::specs::raw_metadata_rows_matches_real(
            initial_meta_row, width, height, maximum_u, quad_rows as nat,
            end_r.mel_last_byte, end_r.vlc_last_byte,
        );
        assert(((3 * (eff_bp as nat) - 2) + 2) / 3 == eff_bp as nat);
        let rp = crate::specs::compact_plane(width as usize, height as usize, ghost_words@);
        assert forall|k: int| 0 <= k < rp.coefficients.len() implies #[trigger] rp.coefficients[k].limbs.len() == 6 by {}
        assert forall|r: int, c: int| #![trigger plane@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)]]
            0 <= r < height && 0 <= c < width implies
                crate::specs::ht_direct_cell_matches(
                    plane@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)],
                    rp.coefficients[r * (width as int) + c],
                    step,
                    REVERSIBLE,
                )
                && (!nz ==> plane@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32) by {
            assert(0 <= r * (width as int) + c < (width as int) * (height as int)) by (nonlinear_arith)
                requires 0 <= r < height, 0 <= c < width;
            assert(rp.coefficients[r * (width as int) + c] == crate::specs::compact_coefficient(ghost_words@[r * (width as int) + c]));
            let _ = plane@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)];
        }
    }
    true
}

/// Verified single-pass zero-allocation 64-bit HTJ2K cleanup decoder writing dequantized `i32`
/// samples directly into a Mallat pyramid plane (`roi_shift == 0`), eliminating the intermediate
/// `Vec<u64>` scratch buffer and both placement passes.
#[allow(
    clippy::too_many_arguments,
    reason = "Direct-to-i32-plane HT cleanup decoder entry."
)]
#[cfg_attr(
    verus_keep_ghost,
    verifier::spinoff_prover,
    verus_spec(result =>
        requires
            width > 0 && height > 0,
            (width as nat) * (height as nat) <= 4096,
            significant_bitplanes > 0 && significant_bitplanes <= 31,
            zero_bitplanes < significant_bitplanes,
            ht_magnitude_bound > 0 && ht_magnitude_bound <= crate::tier1::tier1_max_ht_magnitude_bits(),
            stride > 0,
            dst_x + (width as nat) <= stride,
            (dst_y + (height as nat)) * stride <= old(plane).len(),
            step >= 0,
            reversible ==> step == 1,
            forall|r: int, c: int| 0 <= r < height && 0 <= c < width ==>
                #[trigger] old(plane)[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
        ensures
            final(plane).len() == old(plane).len(),
            result ==> ({
                let work = crate::limits::resource_work_limit(limits);
                let byte_limit = crate::limits::resource_code_block_byte_limit(limits);
                let max_passes = (3 * ((significant_bitplanes - zero_bitplanes) as nat) - 2) as u32;
                let max_u = crate::specs::part15_cleanup_u_bound(zero_bitplanes as nat, 0, ht_magnitude_bound as nat) as u8;
                let empty = crate::specs::tier1_empty_plane(width, height).get_Ok_0();
                let seg = crate::specs::ht_parse_block_segments(body@, None, byte_limit);
                let prep = crate::specs::ht_cleanup_prepare(empty, seg.get_Ok_0().cleanup, max_passes, max_u, 0, work);
                let raw_plane = prep.get_Ok_0().0;
                seg.is_ok()
                    && seg.get_Ok_0().refinement.is_none()
                    && prep.is_ok()
                    && prep.get_Ok_0().1 == raw_plane
                    && prep.get_Ok_0().3 == (significant_bitplanes - zero_bitplanes) as u16
                    && raw_plane.width == width
                    && raw_plane.height == height
                    && raw_plane.coefficients.len() == (width as nat) * (height as nat)
                    && (forall|k: int| 0 <= k < raw_plane.coefficients.len() ==> #[trigger] raw_plane.coefficients[k].limbs.len() == 6)
                    && (forall|pr: int, pc: int| #![trigger final(plane)[pr * (stride as int) + pc]]
                        0 <= pr && 0 <= pc < stride && pr * (stride as int) + pc < final(plane).len()
                            && !(dst_y as int <= pr && pr < dst_y as int + height as int
                                 && dst_x as int <= pc && pc < dst_x as int + width as int) ==>
                            final(plane)[pr * (stride as int) + pc] == old(plane)[pr * (stride as int) + pc])
                    && (forall|r: int, c: int| #![trigger final(plane)[(dst_y as int + r) * (stride as int) + (dst_x as int + c)]]
                        0 <= r < height && 0 <= c < width ==>
                            crate::specs::ht_direct_cell_matches(
                                final(plane)[(dst_y as int + r) * (stride as int) + (dst_x as int + c)],
                                raw_plane.coefficients[r * (width as int) + c],
                                step,
                                reversible,
                            )
                            && (!*final(nonzero) ==> final(plane)[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32))
                    && (!*final(nonzero) ==> !*old(nonzero))
            }),
    )
)]
pub(crate) fn decode_fast_ht_cleanup_to_i32_plane(
    width: u16,
    height: u16,
    significant_bitplanes: u16,
    zero_bitplanes: u16,
    ht_magnitude_bound: u8,
    body: &[u8],
    plane: &mut [i32],
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    step: i64,
    reversible: bool,
    nonzero: &mut bool,
    limits: &ResourceLimits,
) -> bool {
    if reversible {
        decode_fast_ht_cleanup_to_i32_plane_impl::<true>(
            width,
            height,
            significant_bitplanes,
            zero_bitplanes,
            ht_magnitude_bound,
            body,
            plane,
            stride,
            dst_x,
            dst_y,
            step,
            nonzero,
            limits,
        )
    } else {
        decode_fast_ht_cleanup_to_i32_plane_impl::<false>(
            width,
            height,
            significant_bitplanes,
            zero_bitplanes,
            ht_magnitude_bound,
            body,
            plane,
            stride,
            dst_x,
            dst_y,
            step,
            nonzero,
            limits,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tier1::CodeBlockPlane;
    use crate::tier1::compact_legacy::pack_word;
    use crate::tier1::ht_cleanup::prepare_ht_cleanup_symbols;
    use crate::tier1::ht_cleanup_readers::ht_cleanup_readers_from_inputs;
    use crate::tier1::ht_segments::parse_ht_block_segments;

    fn ref_uvlc_prefix(x: u8) -> (u8, u8, u8) {
        if (x & 1) != 0 {
            (1, 0, 1)
        } else if (x & 2) != 0 {
            (2, 0, 2)
        } else if (x & 4) != 0 {
            (3, 1, 3)
        } else {
            (5, 5, 3)
        }
    }

    #[test]
    fn uvlc_luts_match_reference_decoding() {
        for x in 0_u16..256 {
            let entry = uvlc_tables::lookup_single(usize::from(x));
            let (b, s, p) = ref_uvlc_prefix(x as u8);
            let suf = ((x as u8) >> p) & ((1_u8 << s) - 1);
            let expected_val = u16::from(b + suf);
            let expected_len = u16::from(p + s);
            assert_eq!(entry & 0xff, expected_val, "single val mismatch at {x}");
            assert_eq!(entry >> 8, expected_len, "single len mismatch at {x}");
        }
        for x in 0_u8..64 {
            let e = uvlc_tables::lookup_pair(usize::from(x));
            let (b0, s0, p0) = ref_uvlc_prefix(x);
            let (b1, s1, p1) = ref_uvlc_prefix(x >> p0);
            assert_eq!((e & 0x0f) as u8, p0 + p1);
            assert_eq!(((e >> 4) & 0x0f) as u8, b0);
            assert_eq!(((e >> 8) & 0x0f) as u8, s0);
            assert_eq!(((e >> 12) & 0x0f) as u8, b1);
            assert_eq!(((e >> 16) & 0x0f) as u8, s1);
            assert_eq!(((e >> 20) & 0x1f) as u8, p0 + p1 + s0 + s1);
        }
    }

    #[test]
    fn fast_magsgn_swar_unstuffing_and_finish_check() {
        // Non-0xff 4-byte SWAR followed by 0xff + 0x7f (7-bit unstuffed) + valid trailing 0xff/0x7f.
        let data = [0x12_u8, 0x34, 0x56, 0x78, 0xff, 0x7f, 0xff, 0x7f];
        let mut ms = fast_magsgn_new(&data);
        ms.refill();
        // First 4 bytes = 32 bits, then 0xff = 8 bits (40), 0x7f = 7 bits (47),
        // then 0xff = 8 bits => 55 bits (>= 48 refill target).
        assert_eq!(ms.bits, 55);
        assert_eq!(ms.buf & 0xffff_ffff, 0x7856_3412);
        // Consume first 40 bits (0x12, 0x34, 0x56, 0x78, 0xff); remaining buffered + unread bits are all 1s.
        ms.buf >>= 40;
        ms.bits -= 40;
        assert!(ms.finish_check());

        // 2-byte SWAR refill path when 33 <= bits < 48.
        let data2 = [
            0x11_u8, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa,
        ];
        let mut ms2 = fast_magsgn_new(&data2);
        ms2.refill();
        assert_eq!(ms2.bits, 64);
        assert_eq!(ms2.pos, 8);
        ms2.buf >>= 28;
        ms2.bits -= 28;
        assert_eq!(ms2.bits, 36);
        assert!(ms2.refill());
        assert_eq!(ms2.bits, 52);
        assert_eq!(ms2.pos, 10);
        assert_eq!((ms2.buf >> 36) & 0xffff, 0xaa99);

        // Trailing zero bit after consumed bits must be rejected by finish_check().
        let bad = [0x12_u8, 0x34, 0x56, 0x78, 0xfe];
        let mut ms_bad = fast_magsgn_new(&bad);
        ms_bad.refill();
        ms_bad.buf >>= 32;
        ms_bad.bits -= 32;
        assert!(!ms_bad.finish_check());
    }

    #[test]
    fn fast_rev_vlc_swar_unstuffing_and_last_claimed_byte() {
        // Reverse VLC reads backwards from index len-2 down to 0.
        // Index 7=0x44, 6=0x33, 5=0x22, 4=0x11 -> SWAR 4-byte bulk load (32 bits).
        // Index 3=0x80 (<= 0x8f) -> index 2=0x7f NOT unstuffed (8 bits).
        // Index 1=0x90 (> 0x8f) -> index 0=0x7f IS unstuffed (7 bits).
        let suffix = [
            0x7f_u8, 0x90, 0x7f, 0x80, 0x11, 0x22, 0x33, 0x44, 0x05, 0x10,
        ];
        let mel_slice = &suffix[..suffix.len() - 1];
        let mut fast = fast_cleanup_readers_new(mel_slice, &suffix).unwrap();
        let mut ref_r = ht_cleanup_readers_from_inputs(mel_slice, &suffix, 10_000).unwrap();

        let mut fast_bits = Vec::new();
        let mut ref_bits = Vec::new();
        for _ in 0..56 {
            if fast.vlc_bits == 0 {
                fast.refill_vlc();
            }
            if fast.vlc_bits == 0 {
                break;
            }
            let fb = (fast.vlc_buf & 1) != 0;
            assert!(fast.consume_vlc(1));
            fast_bits.push(fb);
            let rb = ref_r.read_vlc_bit().unwrap();
            ref_bits.push(rb);
            assert_eq!(
                fast.vlc_last_claimed_byte(),
                ref_r.vlc_last_byte,
                "last_claimed_byte diverged at bit {}",
                fast_bits.len()
            );
        }
        assert_eq!(fast_bits, ref_bits);
    }

    fn compare_fast_vs_reference(
        width: u16,
        height: u16,
        significant_bitplanes: u16,
        zero_bitplanes: u16,
        ht_magnitude_bound: u8,
        body: &[u8],
    ) {
        let limits = ResourceLimits::default();
        let max_passes = 3 * u32::from(significant_bitplanes - zero_bitplanes) - 2;
        let max_u = ht_magnitude_bound
            .saturating_sub(zero_bitplanes as u8)
            .clamp(1, 32);
        let empty = CodeBlockPlane::new(width, height).unwrap();
        let ref_res = parse_ht_block_segments(body, None, &limits).and_then(|seg| {
            prepare_ht_cleanup_symbols(
                &empty,
                seg.cleanup,
                max_passes,
                max_u,
                zero_bitplanes,
                &limits,
                false,
            )
        });

        let mut fast_words = Vec::new();
        let fast_ok = decode_fast_ht_cleanup_words(
            width,
            height,
            significant_bitplanes,
            zero_bitplanes,
            ht_magnitude_bound,
            body,
            &mut fast_words,
            &limits,
        );

        match ref_res {
            Ok((plane, _, _, _)) => {
                assert!(
                    fast_ok,
                    "fast HT path unexpectedly fell back on valid {width}x{height} block"
                );
                let expected: Vec<u64> = plane
                    .coefficients()
                    .iter()
                    .copied()
                    .map(pack_word)
                    .collect();
                assert_eq!(
                    fast_words, expected,
                    "bit-exact mismatch on {width}x{height} block"
                );
            }
            Err(_) => {
                assert!(
                    !fast_ok,
                    "fast HT path unexpectedly accepted malformed {width}x{height} block"
                );
            }
        }
    }

    #[test]
    fn fast_ht_cleanup_matches_reference_across_paths() {
        // 1. All-zero 4x4 block exercising early zero-quad MEL check (MEL=0x00, VLC=0x00, Scup=2).
        compare_fast_vs_reference(4, 4, 8, 0, 8, &[0x00, 0x02]);

        // 2. Odd-dimension 5x3 and 3x5 all-zero blocks.
        compare_fast_vs_reference(5, 3, 8, 0, 8, &[0x00, 0x02]);
        compare_fast_vs_reference(3, 5, 8, 0, 8, &[0x00, 0x02]);

        // 3. Dense significant 4x4 block exercising 48-bit register-local fast path (including
        //    sig == 0x0f and sparse quads) and MagSgn 0xff bit-stuffing.
        let dense_sig_0f_4x4 = [
            0xaa, 0x55, 0xff, 0x73, 0x1c, 0xe2, 0x49, 0x92, 0xff, 0x7f, 0xff, 0x7f, 0x00, 0x02,
        ];
        compare_fast_vs_reference(4, 4, 10, 0, 10, &dense_sig_0f_4x4);

        // 4. Explicit sig == 0x0f 2x2 and 3x3 blocks exercising 48-bit branchless sig == 0x0f
        //    and general boundary quad paths.
        let (vlc_code_0f, vlc_len_0f) = (0_u16..128)
            .find_map(|code| {
                let w = ht_vlc_lookup(true, usize::from(code));
                let sig = ((w >> 4) & 0x0f) as u8;
                let u_off = (w & 8) != 0;
                if sig == 0x0f && !u_off {
                    Some((code, (w & 7) as u8))
                } else {
                    None
                }
            })
            .expect("initial VLC table contains sig == 0x0f with u_off == 0");
        assert!(vlc_len_0f <= 7);
        let scup_lo = ((vlc_code_0f as u8) << 4) | 4;
        let vlc_hi = (vlc_code_0f >> 4) as u8;
        let sig_0f_2x2 = [0x5a_u8, 0x80, vlc_hi, scup_lo, 0x00];
        compare_fast_vs_reference(2, 2, 8, 0, 8, &sig_0f_2x2);

        let sig_0f_3x3 = [0x5a_u8, 0xff, 0x7f, 0x80, vlc_hi, scup_lo, 0x00];
        compare_fast_vs_reference(3, 3, 8, 0, 8, &sig_0f_3x3);

        // 5. Invalid trailing MagSgn byte (0x00 instead of 0xff fill) must fail identically.
        let bad_trailing_magsgn = [0x5a_u8, 0x00, 0x80, vlc_hi, scup_lo, 0x00];
        compare_fast_vs_reference(2, 2, 8, 0, 8, &bad_trailing_magsgn);

        // 6. Tight work budget must fall back cleanly (returns false).
        let tight = ResourceLimits::default()
            .with_maximum_work_units(32)
            .unwrap();
        let mut words = Vec::new();
        assert!(!decode_fast_ht_cleanup_words(
            4,
            4,
            8,
            0,
            8,
            &[0x00, 0x02],
            &mut words,
            &tight
        ));
    }

    #[test]
    fn direct_ht_cleanup_to_i32_plane_matches_words_and_quantization() {
        assert_eq!(134_217_728_i32, crate::transform::MAX_5_3_1D_INPUT);
        assert_eq!(67_108_864_i32, crate::transform::MAX_9_7_1D_INPUT);

        let limits = ResourceLimits::default();
        // Construct valid HTJ2K cleanup segments (Scup = (last << 4) | (prev & 0x0f)):
        // 1. All-zero 4x4 and odd 5x3: Scup=2, MEL byte 0 = 0xf2 (| 0x0f = 0xff -> 1-bits = zero runs).
        let zero_block = [0xf2_u8, 0x00];
        // 2. Valid 2x2 sig == 0x0f (u_off == 0, completed_u = 1):
        //    Scup = 3 (MEL+VLC = [mel_byte, (vlc_lo4 << 4) | 3, 0x00], MagSgn = [ms_byte]).
        //    Pick an initial VLC entry with sig == 0x0f, u_off == 0, len <= 4 so it fits in the
        //    terminal nibble (or len <= 7 across [vlc_hi, scup_lo, 0x00] with Scup = 4).
        let (vlc_code_0f, vlc_len_0f, emb_k_0f) = (0_u16..128)
            .find_map(|code| {
                let w = ht_vlc_lookup(true, usize::from(code));
                let sig = ((w >> 4) & 0x0f) as u8;
                let u_off = (w & 8) != 0;
                let len = (w & 7) as u8;
                if sig == 0x0f && !u_off && (code & 7) != 7 {
                    Some((code, len, ((w >> 12) & 0x0f) as u8))
                } else {
                    None
                }
            })
            .expect("initial VLC table contains sig == 0x0f with u_off == 0");
        assert!(vlc_len_0f <= 7);
        // MagSgn bits consumed = sum_{s=0..4}(1 - ((emb_k >> s) & 1)). Remaining high bits must be 1.
        let ms_bits_0f: u32 = (0..4).map(|s| 1 - u32::from((emb_k_0f >> s) & 1)).sum();
        let ms_byte_0f: u8 = (!((1_u8 << ms_bits_0f) - 1)) | (0x05_u8 & ((1_u8 << ms_bits_0f) - 1));
        // Scup = 4: MEL+VLC = [0x00 (MEL bit 0 = sig), vlc_hi, (vlc_lo << 4) | 4, 0x00]
        let vlc_lo_0f = (vlc_code_0f & 0x0f) as u8;
        let vlc_hi_0f = (vlc_code_0f >> 4) as u8;
        let scup4_lo = (vlc_lo_0f << 4) | 4;
        let sig_0f_2x2 = [ms_byte_0f, 0x00, vlc_hi_0f, scup4_lo, 0x00];

        // 3. Valid 3x3 sparse block with 1st quad sig == 0x01 (sample 0 only, u_off == 0) and
        //    remaining quads zero via MEL bit 1:
        let (vlc_code_01, emb_k_01) = (0_u16..128)
            .find_map(|code| {
                let w = ht_vlc_lookup(true, usize::from(code));
                let sig = ((w >> 4) & 0x0f) as u8;
                let u_off = (w & 8) != 0;
                if sig == 0x01 && !u_off && (code & 7) != 7 {
                    Some((code, ((w >> 12) & 0x0f) as u8))
                } else {
                    None
                }
            })
            .expect("initial VLC table contains sig == 0x01 with u_off == 0");
        let ms_bits_01: u32 = 1 - u32::from(emb_k_01 & 1);
        let ms_byte_01: u8 = (!((1_u8 << ms_bits_01) - 1)) | (0x01_u8 & ((1_u8 << ms_bits_01) - 1));
        // MEL byte 0 = 0x7f -> bit0=0 (quad 0 significant), bits 1..7 = 1 (subsequent quads zero).
        let sig_01_3x3 = [
            ms_byte_01,
            0x7f,
            (vlc_code_01 >> 4) as u8,
            (((vlc_code_01 & 0x0f) as u8) << 4) | 4,
            0x00,
        ];
        type DirectCase<'a> = (u16, u16, u16, u16, u8, &'a [u8], bool);
        // Also test 4x4 with same sparse quad 0 (exercises 48-bit sparse fast path!).
        let cases: &[DirectCase<'_>] = &[
            (4, 4, 8, 0, 8, &zero_block, false),
            (5, 3, 8, 0, 8, &zero_block, false),
            (2, 2, 8, 0, 8, &sig_0f_2x2, true),
            (3, 3, 8, 0, 8, &sig_01_3x3, true),
            (4, 4, 8, 0, 8, &sig_01_3x3, true),
        ];

        for &(w, h, bp, zbp, bound, body, expect_nz) in cases {
            let mut ref_words = Vec::new();
            assert!(
                decode_fast_ht_cleanup_words(w, h, bp, zbp, bound, body, &mut ref_words, &limits),
                "expected valid HT cleanup block for {w}x{h}"
            );

            // Test reversible (5/3), irreversible (9/7) with step > 0, and step == 0.
            for &(reversible, step) in &[(true, 1_i64), (false, 1024_i64), (false, 0_i64)] {
                let stride = usize::from(w) + 5;
                let dst_x = 2_usize;
                let dst_y = 3_usize;
                let plane_h = usize::from(h) + 6;
                let sentinel = 0x1234_5678_i32;
                let mut plane = vec![sentinel; stride * plane_h];
                for r in 0..usize::from(h) {
                    for c in 0..usize::from(w) {
                        plane[(dst_y + r) * stride + (dst_x + c)] = 0;
                    }
                }
                let mut nz = false;
                assert!(decode_fast_ht_cleanup_to_i32_plane(
                    w, h, bp, zbp, bound, body, &mut plane, stride, dst_x, dst_y, step, reversible,
                    &mut nz, &limits,
                ));
                assert_eq!(nz, expect_nz && (reversible || step > 0));
                for pr in 0..plane_h {
                    for pc in 0..stride {
                        let actual = plane[pr * stride + pc];
                        if pr >= dst_y
                            && pr < dst_y + usize::from(h)
                            && pc >= dst_x
                            && pc < dst_x + usize::from(w)
                        {
                            let r = pr - dst_y;
                            let c = pc - dst_x;
                            let word = ref_words[r * usize::from(w) + c];
                            let mag = word & 0xffff_ffff;
                            let neg = (word & (1_u64 << 39)) != 0;
                            let expected = crate::transform::quantize_bounded_magnitude(
                                mag, neg, step, reversible,
                            ) as i32;
                            assert_eq!(
                                actual, expected,
                                "mismatch at ({r},{c}) rev={reversible} step={step}"
                            );
                        } else {
                            assert_eq!(actual, sentinel, "frame clobbered at ({pr},{pc})");
                        }
                    }
                }
            }
        }

        // Bound rejection: irreversible step huge enough to exceed MAX_9_7_1D_INPUT on sig block.
        let mut plane = vec![0_i32; 16];
        let mut nz = false;
        assert!(!decode_fast_ht_cleanup_to_i32_plane(
            2,
            2,
            8,
            0,
            8,
            &sig_0f_2x2,
            &mut plane,
            4,
            0,
            0,
            200_000_000,
            false,
            &mut nz,
            &limits,
        ));

        // Malformed trailing MagSgn byte rejected cleanly.
        let bad_ms = [ms_byte_0f, 0x00, 0x00, vlc_hi_0f, scup4_lo, 0x00];
        let mut plane = vec![0_i32; 16];
        let mut nz = false;
        assert!(!decode_fast_ht_cleanup_to_i32_plane(
            2, 2, 8, 0, 8, &bad_ms, &mut plane, 4, 0, 0, 1, true, &mut nz, &limits,
        ));
    }
}
