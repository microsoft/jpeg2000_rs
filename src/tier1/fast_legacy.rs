use super::compact_legacy::{SIGN_TABLE, ZERO_HH, ZERO_HL, ZERO_NORMAL};
#[cfg(verus_keep_ghost)]
use super::compact_legacy::{sign_lut, zero_lut_hh, zero_lut_hl, zero_lut_normal};
use super::{SubbandOrientation, Tier1CodingStyle};
#[cfg(verus_keep_ghost)]
use super::{Tier1PassKind, Tier1PassStatistics};
use crate::ResourceLimits;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const EMPTY_WORD: u64 = 0x0000_003f_0000_0000;
const WORD_SIG: u64 = 0x0000_0040_0000_0000;
const WORD_NEG: u64 = 0x0000_0080_0000_0000;
const WORD_REFINED: u64 = 0x0000_0100_0000_0000;

const UNIFORM_QE_HI: u32 = 0x5601_0000;

const SELF_ZC: [u64; 4] = [
    0x0000_0000_0200_0000,
    0x0000_0002_0040_0000,
    0x0000_0200_4000_0000,
    0x0000_0040_0000_0000,
];
const LEFT_ZC: [u64; 4] = [
    0x0000_0000_0410_0000,
    0x0000_0004_1080_0000,
    0x0000_0410_8000_0000,
    0x0000_1080_0000_0000,
];
const RIGHT_ZC: [u64; 4] = [
    0x0000_0000_0108_0000,
    0x0000_0001_0820_0000,
    0x0000_0108_2000_0000,
    0x0000_0820_0000_0000,
];

const ABOVE_SE: u64 = 0x0000_8000_0000_0000;
const ABOVE_S: u64 = 0x0000_4000_0000_0000;
const ABOVE_SW: u64 = 0x0000_2000_0000_0000;
const BELOW_NE: u64 = 0x0000_0000_0004_0000;
const BELOW_N: u64 = 0x0000_0000_0002_0000;
const BELOW_NW: u64 = 0x0000_0000_0001_0000;

const FAST_MQ: [u64; 128] = [
    0x5601_0000_0000_0302,
    0x5601_0000_0000_0203,
    0x3401_0000_0000_0c04,
    0x3401_0000_0000_0d05,
    0x1801_0000_0000_1206,
    0x1801_0000_0000_1307,
    0x0ac1_0000_0000_1808,
    0x0ac1_0000_0000_1909,
    0x0521_0000_0000_3a0a,
    0x0521_0000_0000_3b0b,
    0x0221_0000_0000_424c,
    0x0221_0000_0000_434d,
    0x5601_0000_0000_0d0e,
    0x5601_0000_0000_0c0f,
    0x5401_0000_0000_1c10,
    0x5401_0000_0000_1d11,
    0x4801_0000_0000_1c12,
    0x4801_0000_0000_1d13,
    0x3801_0000_0000_1c14,
    0x3801_0000_0000_1d15,
    0x3001_0000_0000_2216,
    0x3001_0000_0000_2317,
    0x2401_0000_0000_2418,
    0x2401_0000_0000_2519,
    0x1c01_0000_0000_281a,
    0x1c01_0000_0000_291b,
    0x1601_0000_0000_2a3a,
    0x1601_0000_0000_2b3b,
    0x5601_0000_0000_1d1e,
    0x5601_0000_0000_1c1f,
    0x5401_0000_0000_1c20,
    0x5401_0000_0000_1d21,
    0x5101_0000_0000_1e22,
    0x5101_0000_0000_1f23,
    0x4801_0000_0000_2024,
    0x4801_0000_0000_2125,
    0x3801_0000_0000_2226,
    0x3801_0000_0000_2327,
    0x3401_0000_0000_2428,
    0x3401_0000_0000_2529,
    0x3001_0000_0000_262a,
    0x3001_0000_0000_272b,
    0x2801_0000_0000_262c,
    0x2801_0000_0000_272d,
    0x2401_0000_0000_282e,
    0x2401_0000_0000_292f,
    0x2201_0000_0000_2a30,
    0x2201_0000_0000_2b31,
    0x1c01_0000_0000_2c32,
    0x1c01_0000_0000_2d33,
    0x1801_0000_0000_2e34,
    0x1801_0000_0000_2f35,
    0x1601_0000_0000_3036,
    0x1601_0000_0000_3137,
    0x1401_0000_0000_3238,
    0x1401_0000_0000_3339,
    0x1201_0000_0000_343a,
    0x1201_0000_0000_353b,
    0x1101_0000_0000_363c,
    0x1101_0000_0000_373d,
    0x0ac1_0000_0000_383e,
    0x0ac1_0000_0000_393f,
    0x09c1_0000_0000_3a40,
    0x09c1_0000_0000_3b41,
    0x08a1_0000_0000_3c42,
    0x08a1_0000_0000_3d43,
    0x0521_0000_0000_3e44,
    0x0521_0000_0000_3f45,
    0x0441_0000_0000_4046,
    0x0441_0000_0000_4147,
    0x02a1_0000_0000_4248,
    0x02a1_0000_0000_4349,
    0x0221_0000_0000_444a,
    0x0221_0000_0000_454b,
    0x0141_0000_0000_464c,
    0x0141_0000_0000_474d,
    0x0111_0000_0000_484e,
    0x0111_0000_0000_494f,
    0x0085_0000_0000_4a50,
    0x0085_0000_0000_4b51,
    0x0049_0000_0000_4c52,
    0x0049_0000_0000_4d53,
    0x0025_0000_0000_4e54,
    0x0025_0000_0000_4f55,
    0x0015_0000_0000_5056,
    0x0015_0000_0000_5157,
    0x0009_0000_0000_5258,
    0x0009_0000_0000_5359,
    0x0005_0000_0000_545a,
    0x0005_0000_0000_555b,
    0x0001_0000_0000_565a,
    0x0001_0000_0000_575b,
    0x5601_0000_0000_5c5c,
    0x5601_0000_0000_5d5d,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
];

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::spinoff_prover]
    proof fn fast_mq_lut_lo(st: u8)
        requires st < 47u8,
        ensures FAST_MQ@[st as int] == crate::specs::fast_mq_table_entry(st),
    {
        assert(
            FAST_MQ@[0] == crate::specs::fast_mq_table_entry(0)
            && FAST_MQ@[1] == crate::specs::fast_mq_table_entry(1)
            && FAST_MQ@[2] == crate::specs::fast_mq_table_entry(2)
            && FAST_MQ@[3] == crate::specs::fast_mq_table_entry(3)
            && FAST_MQ@[4] == crate::specs::fast_mq_table_entry(4)
            && FAST_MQ@[5] == crate::specs::fast_mq_table_entry(5)
            && FAST_MQ@[6] == crate::specs::fast_mq_table_entry(6)
            && FAST_MQ@[7] == crate::specs::fast_mq_table_entry(7)
            && FAST_MQ@[8] == crate::specs::fast_mq_table_entry(8)
            && FAST_MQ@[9] == crate::specs::fast_mq_table_entry(9)
            && FAST_MQ@[10] == crate::specs::fast_mq_table_entry(10)
            && FAST_MQ@[11] == crate::specs::fast_mq_table_entry(11)
            && FAST_MQ@[12] == crate::specs::fast_mq_table_entry(12)
            && FAST_MQ@[13] == crate::specs::fast_mq_table_entry(13)
            && FAST_MQ@[14] == crate::specs::fast_mq_table_entry(14)
            && FAST_MQ@[15] == crate::specs::fast_mq_table_entry(15)
            && FAST_MQ@[16] == crate::specs::fast_mq_table_entry(16)
            && FAST_MQ@[17] == crate::specs::fast_mq_table_entry(17)
            && FAST_MQ@[18] == crate::specs::fast_mq_table_entry(18)
            && FAST_MQ@[19] == crate::specs::fast_mq_table_entry(19)
            && FAST_MQ@[20] == crate::specs::fast_mq_table_entry(20)
            && FAST_MQ@[21] == crate::specs::fast_mq_table_entry(21)
            && FAST_MQ@[22] == crate::specs::fast_mq_table_entry(22)
            && FAST_MQ@[23] == crate::specs::fast_mq_table_entry(23)
            && FAST_MQ@[24] == crate::specs::fast_mq_table_entry(24)
            && FAST_MQ@[25] == crate::specs::fast_mq_table_entry(25)
            && FAST_MQ@[26] == crate::specs::fast_mq_table_entry(26)
            && FAST_MQ@[27] == crate::specs::fast_mq_table_entry(27)
            && FAST_MQ@[28] == crate::specs::fast_mq_table_entry(28)
            && FAST_MQ@[29] == crate::specs::fast_mq_table_entry(29)
            && FAST_MQ@[30] == crate::specs::fast_mq_table_entry(30)
            && FAST_MQ@[31] == crate::specs::fast_mq_table_entry(31)
            && FAST_MQ@[32] == crate::specs::fast_mq_table_entry(32)
            && FAST_MQ@[33] == crate::specs::fast_mq_table_entry(33)
            && FAST_MQ@[34] == crate::specs::fast_mq_table_entry(34)
            && FAST_MQ@[35] == crate::specs::fast_mq_table_entry(35)
            && FAST_MQ@[36] == crate::specs::fast_mq_table_entry(36)
            && FAST_MQ@[37] == crate::specs::fast_mq_table_entry(37)
            && FAST_MQ@[38] == crate::specs::fast_mq_table_entry(38)
            && FAST_MQ@[39] == crate::specs::fast_mq_table_entry(39)
            && FAST_MQ@[40] == crate::specs::fast_mq_table_entry(40)
            && FAST_MQ@[41] == crate::specs::fast_mq_table_entry(41)
            && FAST_MQ@[42] == crate::specs::fast_mq_table_entry(42)
            && FAST_MQ@[43] == crate::specs::fast_mq_table_entry(43)
            && FAST_MQ@[44] == crate::specs::fast_mq_table_entry(44)
            && FAST_MQ@[45] == crate::specs::fast_mq_table_entry(45)
            && FAST_MQ@[46] == crate::specs::fast_mq_table_entry(46)
        ) by (compute);
        assert(st == 0u8 || st == 1u8 || st == 2u8 || st == 3u8 || st == 4u8 || st == 5u8 || st == 6u8 || st == 7u8
            || st == 8u8 || st == 9u8 || st == 10u8 || st == 11u8 || st == 12u8 || st == 13u8 || st == 14u8 || st == 15u8
            || st == 16u8 || st == 17u8 || st == 18u8 || st == 19u8 || st == 20u8 || st == 21u8 || st == 22u8 || st == 23u8
            || st == 24u8 || st == 25u8 || st == 26u8 || st == 27u8 || st == 28u8 || st == 29u8 || st == 30u8 || st == 31u8
            || st == 32u8 || st == 33u8 || st == 34u8 || st == 35u8 || st == 36u8 || st == 37u8 || st == 38u8 || st == 39u8
            || st == 40u8 || st == 41u8 || st == 42u8 || st == 43u8 || st == 44u8 || st == 45u8 || st == 46u8);
    }

    #[verifier::spinoff_prover]
    proof fn fast_mq_lut_hi(st: u8)
        requires 47u8 <= st && st < 94u8,
        ensures FAST_MQ@[st as int] == crate::specs::fast_mq_table_entry(st),
    {
        assert(
            FAST_MQ@[47] == crate::specs::fast_mq_table_entry(47)
            && FAST_MQ@[48] == crate::specs::fast_mq_table_entry(48)
            && FAST_MQ@[49] == crate::specs::fast_mq_table_entry(49)
            && FAST_MQ@[50] == crate::specs::fast_mq_table_entry(50)
            && FAST_MQ@[51] == crate::specs::fast_mq_table_entry(51)
            && FAST_MQ@[52] == crate::specs::fast_mq_table_entry(52)
            && FAST_MQ@[53] == crate::specs::fast_mq_table_entry(53)
            && FAST_MQ@[54] == crate::specs::fast_mq_table_entry(54)
            && FAST_MQ@[55] == crate::specs::fast_mq_table_entry(55)
            && FAST_MQ@[56] == crate::specs::fast_mq_table_entry(56)
            && FAST_MQ@[57] == crate::specs::fast_mq_table_entry(57)
            && FAST_MQ@[58] == crate::specs::fast_mq_table_entry(58)
            && FAST_MQ@[59] == crate::specs::fast_mq_table_entry(59)
            && FAST_MQ@[60] == crate::specs::fast_mq_table_entry(60)
            && FAST_MQ@[61] == crate::specs::fast_mq_table_entry(61)
            && FAST_MQ@[62] == crate::specs::fast_mq_table_entry(62)
            && FAST_MQ@[63] == crate::specs::fast_mq_table_entry(63)
            && FAST_MQ@[64] == crate::specs::fast_mq_table_entry(64)
            && FAST_MQ@[65] == crate::specs::fast_mq_table_entry(65)
            && FAST_MQ@[66] == crate::specs::fast_mq_table_entry(66)
            && FAST_MQ@[67] == crate::specs::fast_mq_table_entry(67)
            && FAST_MQ@[68] == crate::specs::fast_mq_table_entry(68)
            && FAST_MQ@[69] == crate::specs::fast_mq_table_entry(69)
            && FAST_MQ@[70] == crate::specs::fast_mq_table_entry(70)
            && FAST_MQ@[71] == crate::specs::fast_mq_table_entry(71)
            && FAST_MQ@[72] == crate::specs::fast_mq_table_entry(72)
            && FAST_MQ@[73] == crate::specs::fast_mq_table_entry(73)
            && FAST_MQ@[74] == crate::specs::fast_mq_table_entry(74)
            && FAST_MQ@[75] == crate::specs::fast_mq_table_entry(75)
            && FAST_MQ@[76] == crate::specs::fast_mq_table_entry(76)
            && FAST_MQ@[77] == crate::specs::fast_mq_table_entry(77)
            && FAST_MQ@[78] == crate::specs::fast_mq_table_entry(78)
            && FAST_MQ@[79] == crate::specs::fast_mq_table_entry(79)
            && FAST_MQ@[80] == crate::specs::fast_mq_table_entry(80)
            && FAST_MQ@[81] == crate::specs::fast_mq_table_entry(81)
            && FAST_MQ@[82] == crate::specs::fast_mq_table_entry(82)
            && FAST_MQ@[83] == crate::specs::fast_mq_table_entry(83)
            && FAST_MQ@[84] == crate::specs::fast_mq_table_entry(84)
            && FAST_MQ@[85] == crate::specs::fast_mq_table_entry(85)
            && FAST_MQ@[86] == crate::specs::fast_mq_table_entry(86)
            && FAST_MQ@[87] == crate::specs::fast_mq_table_entry(87)
            && FAST_MQ@[88] == crate::specs::fast_mq_table_entry(88)
            && FAST_MQ@[89] == crate::specs::fast_mq_table_entry(89)
            && FAST_MQ@[90] == crate::specs::fast_mq_table_entry(90)
            && FAST_MQ@[91] == crate::specs::fast_mq_table_entry(91)
            && FAST_MQ@[92] == crate::specs::fast_mq_table_entry(92)
            && FAST_MQ@[93] == crate::specs::fast_mq_table_entry(93)
        ) by (compute);
        assert(st == 47u8 || st == 48u8 || st == 49u8 || st == 50u8 || st == 51u8 || st == 52u8 || st == 53u8 || st == 54u8
            || st == 55u8 || st == 56u8 || st == 57u8 || st == 58u8 || st == 59u8 || st == 60u8 || st == 61u8 || st == 62u8
            || st == 63u8 || st == 64u8 || st == 65u8 || st == 66u8 || st == 67u8 || st == 68u8 || st == 69u8 || st == 70u8
            || st == 71u8 || st == 72u8 || st == 73u8 || st == 74u8 || st == 75u8 || st == 76u8 || st == 77u8 || st == 78u8
            || st == 79u8 || st == 80u8 || st == 81u8 || st == 82u8 || st == 83u8 || st == 84u8 || st == 85u8 || st == 86u8
            || st == 87u8 || st == 88u8 || st == 89u8 || st == 90u8 || st == 91u8 || st == 92u8 || st == 93u8);
    }

    proof fn fast_mq_lut(st: u8)
        requires st < 94u8,
        ensures FAST_MQ@[st as int] == crate::specs::fast_mq_table_entry(st),
    {
        if st < 47u8 { fast_mq_lut_lo(st); } else { fast_mq_lut_hi(st); }
    }
}

/// Outcome of attempting direct fast Legacy Tier-1 decode into an `i32` Mallat plane.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub(crate) enum FastLegacyDirectStatus {
    /// Decoded and placed directly into the `i32` Mallat plane in one row-major pass.
    Placed,
    /// Fast path declined before mutating `plane` (e.g. tight work budget, MQ overflow, or unsupported mode).
    Declined,
    /// A decoded sample exceeded the `i32` fast-DWT input bound (`MAX_5_3_1D_INPUT` / `MAX_9_7_1D_INPUT`).
    Overflow,
}

/// Inline `flags` capacity covering all standard `<= 64x64` code-blocks
/// (`(64 + 2) * (64 / 4 + 2) = 66 * 18 = 1188` words, 9,504 bytes).
const INLINE_FLAGS_CAP: usize = 1188;
/// Inline `mag` capacity covering all `w * h <= 4096` code-blocks (16,384 bytes).
const INLINE_MAG_CAP: usize = 4096;
/// Inline sentinel-padded MQ payload capacity (`input.len() + 2 <= 4096` bytes).
const INLINE_PADDED_CAP: usize = 4096;

/// Reusable scratch buffers for the fast 4-row packed Legacy Tier-1 decoder.
pub(crate) struct FastLegacyScratch {
    flags_inline: [u64; INLINE_FLAGS_CAP],
    mag_inline: [u32; INLINE_MAG_CAP],
    padded_inline: [u8; INLINE_PADDED_CAP],
    flags: Vec<u64>,
    mag: Vec<u32>,
    padded: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl FastLegacyScratch {
        closed spec fn use_inline_plane(w: usize, h: usize) -> bool {
            let f_len = (w + 2) * ((h + 3) / 4 + 2);
            let count = w * h;
            f_len <= INLINE_FLAGS_CAP && count <= INLINE_MAG_CAP
        }

        closed spec fn active_flags(&self, w: usize, h: usize) -> Seq<u64> {
            let f_len = (w + 2) * ((h + 3) / 4 + 2);
            if Self::use_inline_plane(w, h) {
                self.flags_inline@.subrange(0, f_len as int)
            } else {
                self.flags@
            }
        }

        closed spec fn active_mag(&self, w: usize, h: usize) -> Seq<u32> {
            let count = w * h;
            if Self::use_inline_plane(w, h) {
                self.mag_inline@.subrange(0, count as int)
            } else {
                self.mag@
            }
        }
    }
}

impl FastLegacyScratch {
    pub(crate) fn new() -> Self {
        Self {
            flags_inline: [0_u64; INLINE_FLAGS_CAP],
            mag_inline: [0_u32; INLINE_MAG_CAP],
            padded_inline: [0_u8; INLINE_PADDED_CAP],
            flags: Vec::new(),
            mag: Vec::new(),
            padded: Vec::new(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            w > 0 && h > 0 && w * h <= 4096,
        ensures
            ret@ == self.active_flags(w, h),
    ))]
    #[inline]
    fn flags_slice(&self, w: usize, h: usize) -> &[u64] {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(w <= 4096 && h <= 4096) by (nonlinear_arith)
                requires w > 0, h > 0, w * h <= 4096;
        }
        let fw = w + 2;
        #[allow(clippy::manual_div_ceil)]
        let fh = (h + 3) / 4 + 2;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(fw * fh <= 4098 * 1026) by (nonlinear_arith)
                requires fw == w + 2, w <= 4096, fh == (h + 3) / 4 + 2, h <= 4096;
        }
        let f_len = fw * fh;
        let count = w * h;
        if f_len <= INLINE_FLAGS_CAP && count <= INLINE_MAG_CAP {
            &self.flags_inline[..f_len]
        } else {
            &self.flags
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        requires
            w > 0 && h > 0 && w * h <= 4096,
        ensures
            ret@ == self.active_mag(w, h),
    ))]
    #[inline]
    fn mag_slice(&self, w: usize, h: usize) -> &[u32] {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(w <= 4096 && h <= 4096) by (nonlinear_arith)
                requires w > 0, h > 0, w * h <= 4096;
        }
        let fw = w + 2;
        #[allow(clippy::manual_div_ceil)]
        let fh = (h + 3) / 4 + 2;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(fw * fh <= 4098 * 1026) by (nonlinear_arith)
                requires fw == w + 2, w <= 4096, fh == (h + 3) / 4 + 2, h <= 4096;
        }
        let f_len = fw * fh;
        let count = w * h;
        if f_len <= INLINE_FLAGS_CAP && count <= INLINE_MAG_CAP {
            &self.mag_inline[..count]
        } else {
            &self.mag
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(flags).len() >= f_len,
    ensures
        final(flags).len() == old(flags).len(),
        forall|i: int| 0 <= i < f_len ==> #[trigger] final(flags)@[i] == 0u64,
))]
#[inline]
fn zero_flags_prefix(flags: &mut [u64], f_len: usize) {
    let mut fi = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            fi <= f_len,
            flags@.len() == old(flags)@.len(),
            flags@.len() >= f_len,
            forall|i: int| 0 <= i < fi ==> #[trigger] flags@[i] == 0u64,
        decreases f_len - fi,
    ))]
    while fi < f_len {
        flags[fi] = 0;
        fi += 1;
    }
}

#[derive(Clone, Copy)]
struct FastMq<'a> {
    padded: &'a [u8],
    pos: usize,
    a_hi: u32,
    c: u32,
    ct: u32,
    ctx: [u8; 32],
    ov_mask: u32,
    #[cfg(verus_keep_ghost)]
    ghost_mq: Ghost<crate::specs::Part1MqState>,
    #[cfg(verus_keep_ghost)]
    ghost_plane: Ghost<crate::specs::Tier1RawPlane>,
    #[cfg(verus_keep_ghost)]
    ghost_bp: Ghost<crate::specs::Part1LegacyBitplane>,
    #[cfg(verus_keep_ghost)]
    ghost_stats: Ghost<Tier1PassStatistics>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl FastMq<'_> {
        closed spec fn mq_ok(&self) -> bool {
            crate::specs::fast_mq_valid(
                self.padded@,
                self.pos,
                self.a_hi,
                self.c,
                self.ct,
                self.ctx@,
                self.ov_mask,
                self.ghost_mq@,
            )
        }

        closed spec fn frame(&self) -> crate::specs::Part1LegacyFrame {
            crate::specs::Part1LegacyFrame {
                plane: self.ghost_plane@,
                state: self.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(self.ghost_mq@),
                statistics: self.ghost_stats@,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        crate::specs::fast_mq_padded(padded@, ghost_s@.input),
        ghost_s@.input.len() <= 0xffff_fffdu64 as nat,
        pos <= ghost_s@.input.len(),
        ct <= 8u32,
        1u32 <= rem && rem <= 15u32,
        rem > ct,
        ov_mask == 0u32 ==> (
            pos == ghost_s@.byte_index
            && c == ghost_s@.c
            && ct == ghost_s@.ct as u32
            && 1u32 <= ghost_s@.a && ghost_s@.a < 0x8000u32
            && ((ghost_s@.a << 16u32) << rem) >= 0x8000_0000u32
            && ((ghost_s@.a << 16u32) >> ((32u32 - rem) as u32)) == 0u32
            && (ghost_s@.work_units as nat + rem as nat) <= ghost_s@.maximum_work_units as nat
            && (ghost_s@.work_units as nat + rem as nat) < u64::MAX
            && ghost_s@.marker_padding_count <= ghost_s@.work_units + 1
        ),
    ensures
        result.0 <= ghost_s@.input.len(),
        result.2 <= 8u32,
        ov_mask != 0u32 ==> result.3 != 0u32,
        result.3 == 0u32 ==> ({
            let ren = crate::specs::part1_mq_renormalize(ghost_s@, 16);
            ren.0 == Ok::<(), crate::DecodeError>(())
                && ren.1.input == ghost_s@.input
                && ren.1.contexts == ghost_s@.contexts
                && ren.1.maximum_work_units == ghost_s@.maximum_work_units
                && ren.1.byte_index == result.0
                && ren.1.a == (ghost_s@.a << rem)
                && 0x8000u32 <= ren.1.a && ren.1.a <= 0xffffu32
                && ren.1.c == result.1
                && ren.1.ct == result.2 as u8
                && ren.1.work_units == (ghost_s@.work_units + rem as u64) as u64
                && ren.1.marker_padding_count <= ren.1.work_units + 1
        }),
))]
#[cold]
#[inline(never)]
fn renorm_slow(
    padded: &[u8],
    mut pos: usize,
    mut c: u32,
    mut ct: u32,
    mut rem: u32,
    mut ov_mask: u32,
    #[cfg(verus_keep_ghost)] ghost_s: Ghost<crate::specs::Part1MqState>,
) -> (usize, u32, u32, u32) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut cur_s = ghost_s@;
        let ghost mut budget: nat = 16;
        let ghost orig_shift = rem;
        let ghost init_ov = ov_mask;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            crate::specs::fast_mq_padded(padded@, ghost_s@.input),
            ghost_s@.input.len() <= 0xffff_fffdu64 as nat,
            pos <= ghost_s@.input.len(),
            ct <= 8u32,
            1u32 <= rem && rem <= orig_shift && orig_shift <= 15u32,
            budget == (16 - (orig_shift - rem)) as nat,
            init_ov != 0u32 ==> ov_mask != 0u32,
            ov_mask == 0u32 ==> (
                pos == cur_s.byte_index
                && c == cur_s.c
                && ct == cur_s.ct as u32
                && cur_s.input == ghost_s@.input
                && cur_s.contexts == ghost_s@.contexts
                && cur_s.maximum_work_units == ghost_s@.maximum_work_units
                && 1u32 <= cur_s.a && cur_s.a <= 0xffffu32
                && ((cur_s.a << 16u32) << rem) >= 0x8000_0000u32
                && ((cur_s.a << 16u32) >> ((32u32 - rem) as u32)) == 0u32
                && (cur_s.a << rem) == (ghost_s@.a << orig_shift)
                && (ghost_s@.work_units as nat + orig_shift as nat) < u64::MAX
                && cur_s.work_units == (ghost_s@.work_units + (orig_shift - rem) as u64) as u64
                && (cur_s.work_units as nat + rem as nat) <= cur_s.maximum_work_units as nat
                && (cur_s.work_units as nat + rem as nat) < u64::MAX
                && cur_s.marker_padding_count <= cur_s.work_units + 1 + if ct > 0u32 { 1u64 } else { 0u64 }
                && crate::specs::part1_mq_renormalize(ghost_s@, 16)
                    == crate::specs::part1_mq_renormalize(cur_s, budget)
            ),
        decreases rem, if ct == 0u32 { 1nat } else { 0nat },
    ))]
    while rem > ct {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost old_ov = ov_mask; }
        let s = ct;
        if s > 0 {
            let shifted_out = (u64::from(c) >> (32 - s)) as u32;
            ov_mask |= shifted_out;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(old_ov != 0u32 ==> ov_mask != 0u32) by (bit_vector)
                    requires ov_mask == (old_ov | shifted_out);
                if ov_mask == 0u32 {
                    assert(old_ov == 0u32 && shifted_out == 0u32) by (bit_vector)
                        requires (old_ov | shifted_out) == 0u32;
                    assert(((c as u64) >> ((32u32 - s) as u64)) == 0u64) by (bit_vector)
                        requires 1u32 <= s, s <= 8u32, shifted_out == ((c as u64) >> ((32u32 - s) as u64)) as u32,
                            shifted_out == 0u32;
                    crate::specs::fast_mq_renorm_chunk(cur_s, s, rem, budget);
                    let next_s = crate::specs::Part1MqState {
                        a: cur_s.a << s,
                        c: cur_s.c << s,
                        ct: (cur_s.ct as u32 - s) as u8,
                        work_units: (cur_s.work_units + s as u64) as u64,
                        ..cur_s
                    };
                    let ca = cur_s.a;
                    assert(((ca << s) << ((rem - s) as u32)) == (ca << rem)) by (bit_vector)
                        requires 1u32 <= s, s < rem, rem <= 15u32;
                    assert((orig_shift - (rem - s)) == (orig_shift - rem) + s);
                    cur_s = next_s;
                }
                budget = (budget - s) as nat;
            }
            #[allow(clippy::assign_op_pattern)]
            {
                c = c << s;
            }
            rem -= s;
            #[cfg(verus_keep_ghost)]
            proof! {
                if ov_mask == 0u32 {
                    assert(cur_s.work_units == (ghost_s@.work_units + (orig_shift - rem) as u64) as u64);
                }
            }
        }
        let cur = padded[pos];
        let nxt = padded[pos + 1];
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre_byte_ov = ov_mask;
            let ghost pre_byte_pos = pos;
            let ghost pre_byte_c = c;
        }
        let addend: u32 = if cur == 0xff {
            if nxt > 0x8f {
                ct = 8;
                0xff00
            } else {
                pos += 1;
                ct = 7;
                u32::from(nxt) << 9
            }
        } else {
            pos += 1;
            ct = 8;
            u32::from(nxt) << 8
        };
        let sum = u64::from(c) + u64::from(addend);
        c = sum as u32;
        let carry = (sum >> 32) as u32;
        ov_mask |= carry;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(pos <= ghost_s@.input.len()) by {
                if !(cur == 0xffu8 && nxt > 0x8fu8) {
                    if pre_byte_pos == ghost_s@.input.len() {
                        assert(cur == 0xffu8 && nxt == 0xffu8);
                    }
                }
            }
            assert(old_ov != 0u32 ==> ov_mask != 0u32) by (bit_vector)
                requires ov_mask == (pre_byte_ov | carry),
                    old_ov != 0u32 ==> pre_byte_ov != 0u32;
            if ov_mask == 0u32 {
                assert(pre_byte_ov == 0u32 && carry == 0u32) by (bit_vector)
                    requires (pre_byte_ov | carry) == 0u32;
                assert(cur_s.ct == 0u8);
                assert(cur_s.c == pre_byte_c && cur_s.byte_index == pre_byte_pos);
                assert(cur_s.marker_padding_count <= cur_s.work_units + 1);
                assert(sum <= 0xffff_ffffu64 && c == pre_byte_c.wrapping_add(addend)) by (bit_vector)
                    requires sum == (pre_byte_c as u64) + (addend as u64),
                        ((sum >> 32u64) as u32) == 0u32,
                        c == (sum as u32);
                let ca = cur_s.a;
                let tc: u32 = (32u32 - rem) as u32;
                assert(ca < 0x8000u32) by (bit_vector)
                    requires 1u32 <= ca, ca <= 0xffffu32, 1u32 <= rem, rem <= 15u32, tc == (32u32 - rem),
                        ((ca << 16u32) >> tc) == 0u32;
                crate::specs::fast_mq_byte_in_equiv(padded@, cur_s, pos, c, ct, false);
                crate::specs::fast_mq_renorm_byte_in_step(cur_s, budget);
                cur_s = crate::specs::part1_mq_byte_in(cur_s).1;
                assert(pos == cur_s.byte_index);
                assert(c == cur_s.c);
                assert(ct == cur_s.ct as u32);
                assert(1u32 <= cur_s.a && cur_s.a <= 0xffffu32);
                assert(((cur_s.a << 16u32) << rem) >= 0x8000_0000u32);
                assert(((cur_s.a << 16u32) >> ((32u32 - rem) as u32)) == 0u32);
                assert((cur_s.a << rem) == (ghost_s@.a << orig_shift));
                assert(cur_s.work_units == (ghost_s@.work_units + (orig_shift - rem) as u64) as u64);
                assert(cur_s.marker_padding_count <= cur_s.work_units + 1 + if ct > 0u32 { 1u64 } else { 0u64 });
                assert(crate::specs::part1_mq_renormalize(ghost_s@, 16)
                    == crate::specs::part1_mq_renormalize(cur_s, budget));
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost final_pre_ov = ov_mask; }
    let shifted_out = (u64::from(c) >> (32 - rem)) as u32;
    ov_mask |= shifted_out;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(final_pre_ov != 0u32 ==> ov_mask != 0u32) by (bit_vector)
            requires ov_mask == (final_pre_ov | shifted_out);
        if ov_mask == 0u32 {
            assert(final_pre_ov == 0u32 && shifted_out == 0u32) by (bit_vector)
                requires (final_pre_ov | shifted_out) == 0u32;
            assert(((c as u64) >> ((32u32 - rem) as u64)) == 0u64) by (bit_vector)
                requires 1u32 <= rem, rem <= 15u32, shifted_out == ((c as u64) >> ((32u32 - rem) as u64)) as u32,
                    shifted_out == 0u32;
            crate::specs::fast_mq_renorm_chunk(cur_s, rem, rem, budget);
            let done_s = crate::specs::Part1MqState {
                a: cur_s.a << rem,
                c: cur_s.c << rem,
                ct: (cur_s.ct as u32 - rem) as u8,
                work_units: (cur_s.work_units + rem as u64) as u64,
                ..cur_s
            };
            crate::specs::fast_mq_renorm_done(done_s, (budget - rem) as nat);
        }
    }
    #[allow(clippy::assign_op_pattern)]
    {
        c = c << rem;
    }
    ct -= rem;
    (pos, c, ct, ov_mask)
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn fast_mq_inline_refill_1byte(
    padded: Seq<u8>,
    after_pre: crate::specs::Part1MqState,
    pos: usize,
    c_next: u32,
    ct: u32,
    shift: u32,
    b_next: u8,
    pre_ov: u32,
    new_ov: u32,
)
    requires
        crate::specs::fast_mq_padded(padded, after_pre.input),
        after_pre.input.len() <= 0xffff_fffdu64 as nat,
        pos < padded.len() && pos + 1 < padded.len(),
        padded[pos as int] != 0xffu8,
        b_next == padded[(pos + 1) as int],
        ct <= 8u32,
        ct < shift && shift <= ct + 8u32 && shift <= 15u32,
        ({
            let c64: u64 = (((c_next as u64) << (ct as u64)) + ((b_next as u64) << 8u64)) as u64;
            let rem: u32 = (shift - ct) as u32;
            let c_final: u64 = c64 << (rem as u64);
            new_ov == (pre_ov | ((c_final >> 32u64) as u32))
        }),
        pre_ov == 0u32 ==> (
            pos == after_pre.byte_index
            && c_next == after_pre.c
            && ct == after_pre.ct as u32
            && 1u32 <= after_pre.a && after_pre.a <= 0xffffu32
            && ((after_pre.a << 16u32) << shift) >= 0x8000_0000u32
            && ((after_pre.a << 16u32) >> ((32u32 - shift) as u32)) == 0u32
            && (after_pre.work_units as nat + shift as nat) <= after_pre.maximum_work_units as nat
            && (after_pre.work_units as nat + shift as nat) < u64::MAX
            && after_pre.marker_padding_count <= after_pre.work_units + 1
        ),
    ensures
        pre_ov != 0u32 ==> new_ov != 0u32,
        pos < after_pre.input.len(),
        new_ov == 0u32 ==> ({
            let c64: u64 = (((c_next as u64) << (ct as u64)) + ((b_next as u64) << 8u64)) as u64;
            let rem: u32 = (shift - ct) as u32;
            let c_final: u64 = c64 << (rem as u64);
            let done_s = crate::specs::Part1MqState {
                a: after_pre.a << shift,
                c: c_final as u32,
                ct: (8u32 - rem) as u8,
                byte_index: (pos + 1) as usize,
                work_units: (after_pre.work_units + shift as u64) as u64,
                ..after_pre
            };
            crate::specs::part1_mq_renormalize(after_pre, 16)
                == (Ok::<(), crate::DecodeError>(()), done_s)
                && done_s.marker_padding_count <= done_s.work_units + 1
        }),
{
    let c64: u64 = (((c_next as u64) << (ct as u64)) + ((b_next as u64) << 8u64)) as u64;
    let rem: u32 = (shift - ct) as u32;
    let c_final: u64 = c64 << (rem as u64);
    let hi: u32 = (c_final >> 32u64) as u32;
    assert(pre_ov != 0u32 ==> new_ov != 0u32) by (bit_vector)
        requires new_ov == (pre_ov | hi);
    if pos >= after_pre.input.len() {
        assert(padded[pos as int] == 0xffu8);
        assert(false);
    }
    if new_ov == 0u32 {
        assert(pre_ov == 0u32 && hi == 0u32) by (bit_vector)
            requires (pre_ov | hi) == 0u32;
        assert(((c_next as u64) << (ct as u64)) < 0x100_0000_0000u64 && ((b_next as u64) << 8u64) < 0x1_0000u64) by (bit_vector)
            requires ct <= 8u32;
        let c1_32: u32 = c_next << ct;
        let b_sh: u32 = (b_next as u32) << 8u32;
        let c2_32: u32 = c1_32.wrapping_add(b_sh);
        assert(c64 == ((c_next as u64) << (ct as u64)).wrapping_add((b_next as u64) << 8u64));
        assert(
            ((ct > 0u32) ==> (((c_next as u64) >> ((32u32 - ct) as u64)) == 0u64))
            && ((c1_32 as u64) + (b_sh as u64) < 0x1_0000_0000u64)
            && ((c2_32 as u64) == ((c1_32 as u64) + (b_sh as u64)))
            && (((c2_32 as u64) >> ((32u32 - rem) as u64)) == 0u64)
            && ((c2_32 << rem) == (c_final as u32))
        ) by (bit_vector)
            requires
                ct <= 8u32, 1u32 <= rem, rem <= 8u32,
                c1_32 == (c_next << ct),
                b_sh == ((b_next as u32) << 8u32),
                c2_32 == c1_32.wrapping_add(b_sh),
                c64 == ((c_next as u64) << (ct as u64)).wrapping_add((b_next as u64) << 8u64),
                c_final == (c64 << (rem as u64)),
                ((c_final >> 32u64) as u32) == 0u32;
        let s1 = if ct > 0u32 {
            crate::specs::fast_mq_renorm_chunk(after_pre, ct, shift, 16);
            crate::specs::Part1MqState {
                a: after_pre.a << ct,
                c: c1_32,
                ct: 0u8,
                work_units: (after_pre.work_units + ct as u64) as u64,
                ..after_pre
            }
        } else {
            let ca = after_pre.a;
            assert((ca << 0u32) == ca && (c_next << 0u32) == c_next) by (bit_vector);
            assert(c1_32 == c_next);
            after_pre
        };
        assert(s1.c == c1_32 && s1.ct == 0u8 && s1.byte_index == pos);
        let a0 = after_pre.a;
        let ca = s1.a;
        let tc = (32u32 - rem) as u32;
        assert(1u32 <= ca && ca <= 0xffffu32 && ((ca << 16u32) << rem) >= 0x8000_0000u32 && ((ca << 16u32) >> tc) == 0u32 && ca < 0x8000u32 && (ca << rem) == (a0 << shift)) by (bit_vector)
            requires
                1u32 <= a0, a0 <= 0xffffu32,
                ct <= 8u32, 1u32 <= rem, rem <= 8u32, shift == (ct + rem), shift <= 15u32,
                ((a0 << 16u32) << shift) >= 0x8000_0000u32,
                ((a0 << 16u32) >> ((32u32 - shift) as u32)) == 0u32,
                ca == (a0 << ct), tc == (32u32 - rem);
        crate::specs::fast_mq_byte_in_equiv(padded, s1, (pos + 1) as usize, c2_32, 8u32, false);
        crate::specs::fast_mq_renorm_byte_in_step(s1, (16 - ct) as nat);
        let s2 = crate::specs::part1_mq_byte_in(s1).1;
        assert(s2.a == s1.a && s2.c == c2_32 && s2.ct == 8u8 && s2.byte_index == pos + 1 && s2.work_units == s1.work_units && s2.marker_padding_count == s1.marker_padding_count);
        crate::specs::fast_mq_renorm_chunk(s2, rem, rem, (16 - ct) as nat);
        let done_s = crate::specs::Part1MqState {
            a: s2.a << rem,
            c: s2.c << rem,
            ct: (8u32 - rem) as u8,
            work_units: (s2.work_units + rem as u64) as u64,
            ..s2
        };
        crate::specs::fast_mq_renorm_done(done_s, (16 - shift) as nat);
        assert(done_s == crate::specs::Part1MqState {
            a: after_pre.a << shift,
            c: c_final as u32,
            ct: (8u32 - rem) as u8,
            byte_index: (pos + 1) as usize,
            work_units: (after_pre.work_units + shift as u64) as u64,
            ..after_pre
        });
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        crate::specs::fast_mq_padded(padded@, ghost_input@),
        ghost_input@.len() > 0 && ghost_input@.len() <= 0xffff_fffdu64 as nat,
        ghost_input@.len() <= max_input as nat,
        max_work >= 64u64,
    ensures
        match result {
            None => true,
            Some(mq) => {
                let init = crate::specs::part1_mq_initial(ghost_input@, max_input, max_work);
                init.is_ok()
                    && mq.ov_mask == 0u32
                    && mq.ghost_mq@ == crate::specs::part1_legacy_initialized(init.get_Ok_0())
                    && mq.mq_ok()
                    && mq.ghost_mq@.work_units == 0u64
                    && mq.ghost_mq@.maximum_work_units == max_work
                    && mq.ghost_mq@.marker_padding_count <= 1u64
            },
        },
))]
fn fast_mq_init<'a>(
    padded: &'a [u8],
    #[cfg(verus_keep_ghost)] ghost_input: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] max_input: u64,
    #[cfg(verus_keep_ghost)] max_work: u64,
) -> Option<FastMq<'a>> {
    let b0 = padded[0];
    let b1 = padded[1];
    let mut pos = 0_usize;
    let mut c = u32::from(b0) << 16;
    let ct_loaded: u32;
    if b0 == 0xff {
        if b1 > 0x8f {
            c = c.checked_add(0xff00)?;
            ct_loaded = 8;
        } else {
            pos = 1;
            c = c.checked_add(u32::from(b1) << 9)?;
            ct_loaded = 7;
        }
    } else {
        pos = 1;
        c = c.checked_add(u32::from(b1) << 8)?;
        ct_loaded = 8;
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost c_pre_mul = c; }
    c = c.checked_mul(128)?;
    let ct = ct_loaded - 7;
    let mut ctx = [0_u8; 32];
    ctx[0] = 8;
    ctx[17] = 6;
    ctx[18] = 92;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost before = crate::specs::Part1MqState {
            input: ghost_input@,
            byte_index: 0,
            a: 0x8000u32,
            c: (ghost_input@[0] as u32) << 16u32,
            ct: 0u8,
            contexts: Seq::new(19, |_i: int| (0u8, false)),
            work_units: 0u64,
            maximum_work_units: max_work,
            marker_padding_count: 0u64,
        };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part1_mq_initial);
        crate::specs::fast_mq_byte_in_equiv(padded@, before, pos, c_pre_mul, ct_loaded, false);
        assert((0x8000u32 << 16u32) == 0x8000_0000u32 && (0x8000_0000u32 & 0xffffu32) == 0u32) by (bit_vector);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost g_mq = crate::specs::part1_legacy_initialized(
            crate::specs::part1_mq_initial(ghost_input@, max_input, max_work).get_Ok_0(),
        );
        let ghost g_plane = crate::specs::private_legacy_empty_plane(1, 1);
        let ghost g_bp = crate::specs::Part1LegacyBitplane {
            width: 1,
            height: 1,
            bitplane: 0,
            significant_before: Seq::empty(),
            significance_visited: Seq::empty(),
            significance_propagation_complete: false,
            magnitude_refinement_complete: false,
            cleanup_complete: false,
        };
        let ghost g_stats = crate::specs::tier1_statistics_zero();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < 19 implies {
            let st = #[trigger] ctx@[i];
            let cc = g_mq.contexts[i];
            cc.0 < 47u8 && st == (((cc.0 as u8) << 1u8) | if cc.1 { 1u8 } else { 0u8 })
        } by {
            if i == 0 {
                assert(ctx@[0] == 8u8 && g_mq.contexts[0] == (4u8, false));
                assert(((4u8 << 1u8) | 0u8) == 8u8) by (bit_vector);
            } else if i == 17 {
                assert(ctx@[17] == 6u8 && g_mq.contexts[17] == (3u8, false));
                assert(((3u8 << 1u8) | 0u8) == 6u8) by (bit_vector);
            } else if i == 18 {
                assert(ctx@[18] == 92u8 && g_mq.contexts[18] == (46u8, false));
                assert(((46u8 << 1u8) | 0u8) == 92u8) by (bit_vector);
            } else {
                assert(ctx@[i] == 0u8 && g_mq.contexts[i] == (0u8, false));
                assert(((0u8 << 1u8) | 0u8) == 0u8) by (bit_vector);
            }
        }
    }
    Some(FastMq {
        padded,
        pos,
        a_hi: 0x8000_0000,
        c,
        ct,
        ctx,
        ov_mask: 0,
        #[cfg(verus_keep_ghost)]
        ghost_mq: verus_exec_expr!(Ghost(g_mq)),
        #[cfg(verus_keep_ghost)]
        ghost_plane: verus_exec_expr!(Ghost(g_plane)),
        #[cfg(verus_keep_ghost)]
        ghost_bp: verus_exec_expr!(Ghost(g_bp)),
        #[cfg(verus_keep_ghost)]
        ghost_stats: verus_exec_expr!(Ghost(g_stats)),
    })
}

impl<'a> FastMq<'a> {
    /// Branchless CSEL + CLZ MQ decode for high-entropy ~50/50 contexts (SigProp, MagRef, Sign).
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires
            old(self).mq_ok(),
            cx < 18,
            old(self).ov_mask == 0u32 ==> (
                (old(self).ghost_mq@.work_units as nat + 16nat) <= old(self).ghost_mq@.maximum_work_units as nat
                && (old(self).ghost_mq@.work_units as nat + 16nat) < u64::MAX
            ),
        ensures
            final(self).mq_ok(),
            final(self).padded@ == old(self).padded@,
            final(self).ghost_mq@.input == old(self).ghost_mq@.input,
            final(self).ghost_mq@.maximum_work_units == old(self).ghost_mq@.maximum_work_units,
            final(self).ghost_plane@ == old(self).ghost_plane@,
            final(self).ghost_bp@ == old(self).ghost_bp@,
            final(self).ghost_stats@ == old(self).ghost_stats@,
            old(self).ov_mask != 0u32 ==> final(self).ov_mask != 0u32,
            final(self).ov_mask == 0u32 ==> (
                crate::specs::part1_mq_decode(old(self).ghost_mq@, cx)
                    == (Ok::<bool, crate::DecodeError>(result), final(self).ghost_mq@)
                && final(self).ghost_mq@.work_units <= old(self).ghost_mq@.work_units + 16u64
            ),
    ))]
    #[inline(always)]
    fn decode_branchless(&mut self, cx: usize) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((cx & 31usize) == cx) by (bit_vector) requires cx < 18usize;
        }
        let st = self.ctx[cx & 31];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((st & 127u8) == st) by (bit_vector) requires st < 94u8;
            fast_mq_lut(st);
            crate::specs::fast_mq_table_entry_fields(st);
        }
        let entry = FAST_MQ[usize::from(st & 127)];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((entry as u8) == ((entry & 0xffu64) as u8)
                && ((entry >> 8u64) as u8) == (((entry >> 8u64) & 0xffu64) as u8)) by (bit_vector);
        }
        let qe_hi = (entry >> 32) as u32;
        let a_new = self.a_hi.wrapping_sub(qe_hi);
        let c_lt_qe = self.c < qe_hi;
        let a_lt_qe = a_new < qe_hi;
        let c_lt_u32: u32 = if c_lt_qe { 1 } else { 0 };
        let a_lt_u32: u32 = if a_lt_qe { 1 } else { 0 };
        let is_lps_u32 = c_lt_u32 ^ a_lt_u32;
        let is_lps = is_lps_u32 != 0;
        let c_mask = 0_u32.wrapping_sub(c_lt_u32);
        let c_next = self.c.wrapping_sub(qe_hi & !c_mask);
        let a_ren = (qe_hi & c_mask) | (a_new & !c_mask);
        let no_renorm_u32 = (c_lt_u32 ^ 1) & (a_new >> 31);
        #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
        let no_renorm = no_renorm_u32 != 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(is_lps_u32 <= 1u32 && (is_lps_u32 << 3u32) <= 8u32) by (bit_vector)
                requires c_lt_u32 <= 1u32, a_lt_u32 <= 1u32, is_lps_u32 == (c_lt_u32 ^ a_lt_u32);
        }
        let ren_st = (entry >> (is_lps_u32 << 3)) as u8;
        let nr_mask = 0_u8.wrapping_sub(no_renorm_u32 as u8);
        let next_st = (st & nr_mask) | (ren_st & !nr_mask);
        self.ctx[cx & 31] = next_st;
        let shift = a_ren.leading_zeros();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre_ov = self.ov_mask;
            let ghost pre_mq = self.ghost_mq@;
            let ghost mut after_pre = self.ghost_mq@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let cur_c = self.c;
            assert(
                is_lps == (c_lt_qe != a_lt_qe)
                && c_next == (if c_lt_qe { cur_c } else { cur_c.wrapping_sub(qe_hi) })
                && a_ren == (if c_lt_qe { qe_hi } else { a_new })
                && no_renorm == (!c_lt_qe && (a_new as i32) < 0i32)
                && ren_st == (if is_lps { (entry >> 8u64) as u8 } else { entry as u8 })
                && next_st == (if no_renorm { st } else { ren_st })
            ) by (bit_vector)
                requires
                    c_lt_u32 == (if c_lt_qe { 1u32 } else { 0u32 }),
                    a_lt_u32 == (if a_lt_qe { 1u32 } else { 0u32 }),
                    is_lps_u32 == (c_lt_u32 ^ a_lt_u32),
                    is_lps == (is_lps_u32 != 0u32),
                    c_mask == 0u32.wrapping_sub(c_lt_u32),
                    c_next == cur_c.wrapping_sub(qe_hi & !c_mask),
                    a_ren == ((qe_hi & c_mask) | (a_new & !c_mask)),
                    no_renorm_u32 == ((c_lt_u32 ^ 1u32) & (a_new >> 31u32)),
                    no_renorm == (no_renorm_u32 != 0u32),
                    ren_st == ((entry >> (is_lps_u32 << 3u32)) as u8),
                    nr_mask == 0u8.wrapping_sub(no_renorm_u32 as u8),
                    next_st == ((st & nr_mask) | (ren_st & !nr_mask));
            let a_u16 = a_ren >> 16u32;
            let cur_a_hi = self.a_hi;
            assert(1u32 <= a_u16 && a_u16 <= 0xffffu32 && (a_u16 << 16u32) == a_ren) by (bit_vector)
                requires
                    cur_a_hi >= 0x8000_0000u32, (cur_a_hi & 0xffffu32) == 0u32,
                    0x0001_0000u32 <= qe_hi, qe_hi <= 0x5601_0000u32, (qe_hi & 0xffffu32) == 0u32,
                    a_new == cur_a_hi.wrapping_sub(qe_hi),
                    a_ren == (if c_lt_qe { qe_hi } else { a_new }),
                    a_u16 == (a_ren >> 16u32);
            crate::specs::fast_mq_leading_zeros_shift(a_u16);
            if pre_ov == 0u32 {
                crate::specs::fast_mq_decode_pre_renorm(pre_mq, cx, st, entry);
                assert((next_st >> 1u8) < 47u8
                    && next_st == (((next_st >> 1u8) << 1u8) | if (next_st & 1u8) != 0u8 { 1u8 } else { 0u8 })) by (bit_vector)
                    requires next_st < 94u8;
                after_pre = crate::specs::Part1MqState {
                    a: a_u16,
                    c: c_next,
                    contexts: pre_mq.contexts.update(cx as int, ((next_st >> 1u8) as u8, (next_st & 1u8) != 0u8)),
                    work_units: (pre_mq.work_units + 1u64) as u64,
                    ..pre_mq
                };
            }
        }
        self.a_hi = a_ren << shift;
        if shift <= self.ct {
            let c64 = u64::from(c_next) << shift;
            let shifted_out = (c64 >> 32) as u32;
            self.ov_mask |= shifted_out;
            self.c = c64 as u32;
            self.ct -= shift;
            #[cfg(verus_keep_ghost)]
            proof! {
                let cur_ov = self.ov_mask;
                assert(pre_ov != 0u32 ==> cur_ov != 0u32) by (bit_vector)
                    requires cur_ov == (pre_ov | shifted_out);
                if self.ov_mask == 0u32 {
                    assert(pre_ov == 0u32 && shifted_out == 0u32) by (bit_vector)
                        requires (pre_ov | shifted_out) == 0u32;
                    if no_renorm {
                        assert(shift == 0u32);
                        let a_u16 = a_ren >> 16u32;
                        assert((c64 as u32) == c_next && (a_u16 << 0u32) == a_u16 && (a_ren << 0u32) == a_ren) by (bit_vector)
                            requires c64 == ((c_next as u64) << 0u64);
                        self.ghost_mq@ = after_pre;
                    } else {
                        assert(1u32 <= shift && shift <= 15u32);
                        assert(((c_next as u64) >> ((32u32 - shift) as u64)) == 0u64 && (c64 as u32) == (c_next << shift)) by (bit_vector)
                            requires 1u32 <= shift, shift <= 15u32,
                                c64 == ((c_next as u64) << (shift as u64)),
                                shifted_out == ((c64 >> 32u64) as u32),
                                shifted_out == 0u32;
                        crate::specs::fast_mq_renorm_chunk(after_pre, shift, shift, 16);
                        let done_s = crate::specs::Part1MqState {
                            a: after_pre.a << shift,
                            c: after_pre.c << shift,
                            ct: (after_pre.ct as u32 - shift) as u8,
                            work_units: (after_pre.work_units + shift as u64) as u64,
                            ..after_pre
                        };
                        crate::specs::fast_mq_renorm_done(done_s, (16 - shift) as nat);
                        self.ghost_mq@ = done_s;
                    }
                }
            }
        } else if shift <= self.ct + 8
            && self.pos + 1 < self.padded.len()
            && self.padded[self.pos] != 0xff
        {
            let b_next = self.padded[self.pos + 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                let cur_ct = self.ct;
                assert(((c_next as u64) << (cur_ct as u64)) < 0x100_0000_0000u64 && ((b_next as u64) << 8u64) < 0x1_0000u64) by (bit_vector)
                    requires cur_ct <= 8u32;
            }
            let c64 = (u64::from(c_next) << self.ct) + (u64::from(b_next) << 8);
            let rem = shift - self.ct;
            let c_final = c64 << rem;
            self.ov_mask |= (c_final >> 32) as u32;
            self.c = c_final as u32;
            #[cfg(verus_keep_ghost)]
            proof! {
                fast_mq_inline_refill_1byte(
                    self.padded@, after_pre, self.pos, c_next, self.ct, shift, b_next, pre_ov, self.ov_mask,
                );
                if self.ov_mask == 0u32 {
                    assert(!no_renorm);
                    self.ghost_mq@ = crate::specs::part1_mq_renormalize(after_pre, 16).1;
                    assert(self.ghost_mq@.contexts == after_pre.contexts);
                }
            }
            self.ct = 8 - rem;
            self.pos += 1;
        } else {
            let (new_pos, new_c, new_ct, new_ov) = renorm_slow(
                self.padded,
                self.pos,
                c_next,
                self.ct,
                shift,
                self.ov_mask,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(after_pre)),
            );
            self.pos = new_pos;
            self.c = new_c;
            self.ct = new_ct;
            self.ov_mask = new_ov;
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.ov_mask == 0u32 {
                    assert(!no_renorm);
                    self.ghost_mq@ = crate::specs::part1_mq_renormalize(after_pre, 16).1;
                    assert(self.ghost_mq@.contexts == after_pre.contexts);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.ctx@[18] == 92u8);
            assert forall|i: int| 0 <= i < 19 implies #[trigger] self.ctx@[i] < 94u8 by {
                if i == cx as int {
                    assert(self.ctx@[i] == next_st);
                } else {
                    assert(self.ctx@[i] == old(self).ctx@[i]);
                }
            }
            if self.ov_mask == 0u32 {
                assert(pre_ov == 0u32);
                assert forall|i: int| 0 <= i < 19 implies {
                    let s_i = #[trigger] self.ctx@[i];
                    let c_i = self.ghost_mq@.contexts[i];
                    c_i.0 < 47u8 && s_i == (((c_i.0 as u8) << 1u8) | if c_i.1 { 1u8 } else { 0u8 })
                } by {
                    if i == cx as int {
                        assert(self.ctx@[i] == next_st);
                    } else {
                        assert(self.ctx@[i] == old(self).ctx@[i]);
                        assert(self.ghost_mq@.contexts[i] == pre_mq.contexts[i]);
                    }
                }
                assert((((st & 1u8) != 0u8) != is_lps) == (((st & 1u8) ^ if is_lps { 1u8 } else { 0u8 }) != 0u8)) by (bit_vector);
                assert(crate::specs::part1_mq_decode(pre_mq, cx)
                    == (Ok::<bool, crate::DecodeError>((((st & 1u8) != 0u8) != is_lps)), self.ghost_mq@));
            }
            assert(crate::specs::fast_mq_ctx_safe(self.ctx@));
            assert(self.a_hi >= 0x8000_0000u32 && (self.a_hi & 0xffffu32) == 0u32);
            assert(self.ct <= 8u32 && self.pos <= self.ghost_mq@.input.len());
            if self.ov_mask == 0u32 {
                assert(self.pos == self.ghost_mq@.byte_index);
                assert(self.a_hi == ((self.ghost_mq@.a as u32) << 16u32));
                assert(self.c == self.ghost_mq@.c && self.ct == self.ghost_mq@.ct as u32);
                assert(crate::specs::fast_mq_ctx_match(self.ctx@, self.ghost_mq@.contexts));
                assert(self.ghost_mq@.marker_padding_count <= self.ghost_mq@.work_units + 1);
            }
            assert(self.mq_ok());
        }
        ((st & 1) != 0) != is_lps
    }

    /// Branchless CSEL + CLZ MQ decode operating on a pass-hoisted context-16 state register (`st16`).
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires
            *old(st_reg) < 94u8,
            crate::specs::fast_mq_valid(
                old(self).padded@,
                old(self).pos,
                old(self).a_hi,
                old(self).c,
                old(self).ct,
                old(self).ctx@.update(16int, *old(st_reg)),
                old(self).ov_mask,
                old(self).ghost_mq@,
            ),
            old(self).ov_mask == 0u32 ==> (
                (old(self).ghost_mq@.work_units as nat + 16nat) <= old(self).ghost_mq@.maximum_work_units as nat
                && (old(self).ghost_mq@.work_units as nat + 16nat) < u64::MAX
            ),
        ensures
            *final(st_reg) < 94u8,
            crate::specs::fast_mq_valid(
                final(self).padded@,
                final(self).pos,
                final(self).a_hi,
                final(self).c,
                final(self).ct,
                final(self).ctx@.update(16int, *final(st_reg)),
                final(self).ov_mask,
                final(self).ghost_mq@,
            ),
            final(self).ctx@ == old(self).ctx@,
            final(self).padded@ == old(self).padded@,
            final(self).ghost_mq@.input == old(self).ghost_mq@.input,
            final(self).ghost_mq@.maximum_work_units == old(self).ghost_mq@.maximum_work_units,
            final(self).ghost_plane@ == old(self).ghost_plane@,
            final(self).ghost_bp@ == old(self).ghost_bp@,
            final(self).ghost_stats@ == old(self).ghost_stats@,
            old(self).ov_mask != 0u32 ==> final(self).ov_mask != 0u32,
            final(self).ov_mask == 0u32 ==> (
                crate::specs::part1_mq_decode(old(self).ghost_mq@, 16usize)
                    == (Ok::<bool, crate::DecodeError>(result), final(self).ghost_mq@)
                && final(self).ghost_mq@.work_units <= old(self).ghost_mq@.work_units + 16u64
            ),
    ))]
    #[inline(always)]
    fn decode_branchless_cx16(&mut self, st_reg: &mut u8) -> bool {
        let st = *st_reg;
        #[cfg(verus_keep_ghost)]
        proof! {
            let pre_ctx = self.ctx@.update(16int, st);
            assert(pre_ctx[16] == st);
            assert((st & 127u8) == st) by (bit_vector) requires st < 94u8;
            fast_mq_lut(st);
            crate::specs::fast_mq_table_entry_fields(st);
        }
        let entry = FAST_MQ[usize::from(st & 127)];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((entry as u8) == ((entry & 0xffu64) as u8)
                && ((entry >> 8u64) as u8) == (((entry >> 8u64) & 0xffu64) as u8)) by (bit_vector);
        }
        let qe_hi = (entry >> 32) as u32;
        let a_new = self.a_hi.wrapping_sub(qe_hi);
        let c_lt_qe = self.c < qe_hi;
        let a_lt_qe = a_new < qe_hi;
        let c_lt_u32: u32 = if c_lt_qe { 1 } else { 0 };
        let a_lt_u32: u32 = if a_lt_qe { 1 } else { 0 };
        let is_lps_u32 = c_lt_u32 ^ a_lt_u32;
        let is_lps = is_lps_u32 != 0;
        let c_mask = 0_u32.wrapping_sub(c_lt_u32);
        let c_next = self.c.wrapping_sub(qe_hi & !c_mask);
        let a_ren = (qe_hi & c_mask) | (a_new & !c_mask);
        let no_renorm_u32 = (c_lt_u32 ^ 1) & (a_new >> 31);
        #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
        let no_renorm = no_renorm_u32 != 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(is_lps_u32 <= 1u32 && (is_lps_u32 << 3u32) <= 8u32) by (bit_vector)
                requires c_lt_u32 <= 1u32, a_lt_u32 <= 1u32, is_lps_u32 == (c_lt_u32 ^ a_lt_u32);
        }
        let ren_st = (entry >> (is_lps_u32 << 3)) as u8;
        let nr_mask = 0_u8.wrapping_sub(no_renorm_u32 as u8);
        let next_st = (st & nr_mask) | (ren_st & !nr_mask);
        *st_reg = next_st;
        let shift = a_ren.leading_zeros();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre_ov = self.ov_mask;
            let ghost pre_mq = self.ghost_mq@;
            let ghost mut after_pre = self.ghost_mq@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let cur_c = self.c;
            assert(
                is_lps == (c_lt_qe != a_lt_qe)
                && c_next == (if c_lt_qe { cur_c } else { cur_c.wrapping_sub(qe_hi) })
                && a_ren == (if c_lt_qe { qe_hi } else { a_new })
                && no_renorm == (!c_lt_qe && (a_new as i32) < 0i32)
                && ren_st == (if is_lps { (entry >> 8u64) as u8 } else { entry as u8 })
                && next_st == (if no_renorm { st } else { ren_st })
            ) by (bit_vector)
                requires
                    c_lt_u32 == (if c_lt_qe { 1u32 } else { 0u32 }),
                    a_lt_u32 == (if a_lt_qe { 1u32 } else { 0u32 }),
                    is_lps_u32 == (c_lt_u32 ^ a_lt_u32),
                    is_lps == (is_lps_u32 != 0u32),
                    c_mask == 0u32.wrapping_sub(c_lt_u32),
                    c_next == cur_c.wrapping_sub(qe_hi & !c_mask),
                    a_ren == ((qe_hi & c_mask) | (a_new & !c_mask)),
                    no_renorm_u32 == ((c_lt_u32 ^ 1u32) & (a_new >> 31u32)),
                    no_renorm == (no_renorm_u32 != 0u32),
                    ren_st == ((entry >> (is_lps_u32 << 3u32)) as u8),
                    nr_mask == 0u8.wrapping_sub(no_renorm_u32 as u8),
                    next_st == ((st & nr_mask) | (ren_st & !nr_mask));
            let a_u16 = a_ren >> 16u32;
            let cur_a_hi = self.a_hi;
            assert(1u32 <= a_u16 && a_u16 <= 0xffffu32 && (a_u16 << 16u32) == a_ren) by (bit_vector)
                requires
                    cur_a_hi >= 0x8000_0000u32, (cur_a_hi & 0xffffu32) == 0u32,
                    0x0001_0000u32 <= qe_hi, qe_hi <= 0x5601_0000u32, (qe_hi & 0xffffu32) == 0u32,
                    a_new == cur_a_hi.wrapping_sub(qe_hi),
                    a_ren == (if c_lt_qe { qe_hi } else { a_new }),
                    a_u16 == (a_ren >> 16u32);
            crate::specs::fast_mq_leading_zeros_shift(a_u16);
            if pre_ov == 0u32 {
                crate::specs::fast_mq_decode_pre_renorm(pre_mq, 16usize, st, entry);
                assert((next_st >> 1u8) < 47u8
                    && next_st == (((next_st >> 1u8) << 1u8) | if (next_st & 1u8) != 0u8 { 1u8 } else { 0u8 })) by (bit_vector)
                    requires next_st < 94u8;
                after_pre = crate::specs::Part1MqState {
                    a: a_u16,
                    c: c_next,
                    contexts: pre_mq.contexts.update(16int, ((next_st >> 1u8) as u8, (next_st & 1u8) != 0u8)),
                    work_units: (pre_mq.work_units + 1u64) as u64,
                    ..pre_mq
                };
            }
        }
        self.a_hi = a_ren << shift;
        if shift <= self.ct {
            let c64 = u64::from(c_next) << shift;
            let shifted_out = (c64 >> 32) as u32;
            self.ov_mask |= shifted_out;
            self.c = c64 as u32;
            self.ct -= shift;
            #[cfg(verus_keep_ghost)]
            proof! {
                let cur_ov = self.ov_mask;
                assert(pre_ov != 0u32 ==> cur_ov != 0u32) by (bit_vector)
                    requires cur_ov == (pre_ov | shifted_out);
                if self.ov_mask == 0u32 {
                    assert(pre_ov == 0u32 && shifted_out == 0u32) by (bit_vector)
                        requires (pre_ov | shifted_out) == 0u32;
                    if no_renorm {
                        assert(shift == 0u32);
                        let a_u16 = a_ren >> 16u32;
                        assert((c64 as u32) == c_next && (a_u16 << 0u32) == a_u16 && (a_ren << 0u32) == a_ren) by (bit_vector)
                            requires c64 == ((c_next as u64) << 0u64);
                        self.ghost_mq@ = after_pre;
                    } else {
                        assert(1u32 <= shift && shift <= 15u32);
                        assert(((c_next as u64) >> ((32u32 - shift) as u64)) == 0u64 && (c64 as u32) == (c_next << shift)) by (bit_vector)
                            requires 1u32 <= shift, shift <= 15u32,
                                c64 == ((c_next as u64) << (shift as u64)),
                                shifted_out == ((c64 >> 32u64) as u32),
                                shifted_out == 0u32;
                        crate::specs::fast_mq_renorm_chunk(after_pre, shift, shift, 16);
                        let done_s = crate::specs::Part1MqState {
                            a: after_pre.a << shift,
                            c: after_pre.c << shift,
                            ct: (after_pre.ct as u32 - shift) as u8,
                            work_units: (after_pre.work_units + shift as u64) as u64,
                            ..after_pre
                        };
                        crate::specs::fast_mq_renorm_done(done_s, (16 - shift) as nat);
                        self.ghost_mq@ = done_s;
                    }
                }
            }
        } else if shift <= self.ct + 8
            && self.pos + 1 < self.padded.len()
            && self.padded[self.pos] != 0xff
        {
            let b_next = self.padded[self.pos + 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                let cur_ct = self.ct;
                assert(((c_next as u64) << (cur_ct as u64)) < 0x100_0000_0000u64 && ((b_next as u64) << 8u64) < 0x1_0000u64) by (bit_vector)
                    requires cur_ct <= 8u32;
            }
            let c64 = (u64::from(c_next) << self.ct) + (u64::from(b_next) << 8);
            let rem = shift - self.ct;
            let c_final = c64 << rem;
            self.ov_mask |= (c_final >> 32) as u32;
            self.c = c_final as u32;
            #[cfg(verus_keep_ghost)]
            proof! {
                fast_mq_inline_refill_1byte(
                    self.padded@, after_pre, self.pos, c_next, self.ct, shift, b_next, pre_ov, self.ov_mask,
                );
                if self.ov_mask == 0u32 {
                    assert(!no_renorm);
                    self.ghost_mq@ = crate::specs::part1_mq_renormalize(after_pre, 16).1;
                    assert(self.ghost_mq@.contexts == after_pre.contexts);
                }
            }
            self.ct = 8 - rem;
            self.pos += 1;
        } else {
            let (new_pos, new_c, new_ct, new_ov) = renorm_slow(
                self.padded,
                self.pos,
                c_next,
                self.ct,
                shift,
                self.ov_mask,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(after_pre)),
            );
            self.pos = new_pos;
            self.c = new_c;
            self.ct = new_ct;
            self.ov_mask = new_ov;
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.ov_mask == 0u32 {
                    assert(!no_renorm);
                    self.ghost_mq@ = crate::specs::part1_mq_renormalize(after_pre, 16).1;
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let pre_ctx = old(self).ctx@.update(16int, st);
            let updated_ctx = self.ctx@.update(16int, *st_reg);
            assert(updated_ctx =~= pre_ctx.update(16int, *st_reg));
            assert(updated_ctx[18] == 92u8);
            if self.ov_mask == 0u32 {
                assert(pre_ov == 0u32);
                assert(updated_ctx.len() == 32 && updated_ctx[18] == 92u8 && self.ghost_mq@.contexts.len() == 19);
                assert forall|i: int| 0 <= i < 19 implies
                    crate::specs::fast_mq_ctx_item_ok(#[trigger] updated_ctx[i], self.ghost_mq@.contexts[i]) by {
                    if i == 16int {
                        assert(updated_ctx[i] == next_st);
                    } else {
                        assert(updated_ctx[i] == pre_ctx[i]);
                        assert(self.ghost_mq@.contexts[i] == pre_mq.contexts[i]);
                    }
                }
                assert((((st & 1u8) != 0u8) != is_lps) == (((st & 1u8) ^ if is_lps { 1u8 } else { 0u8 }) != 0u8)) by (bit_vector);
                assert(crate::specs::fast_mq_ctx_match(updated_ctx, self.ghost_mq@.contexts));
                assert(crate::specs::part1_mq_decode(pre_mq, 16usize)
                    == (Ok::<bool, crate::DecodeError>((((st & 1u8) != 0u8) != is_lps)), self.ghost_mq@));
            }
        }
        ((st & 1) != 0) != is_lps
    }

    /// Fast-MPS + branchless-CLZ renorm MQ decode for skewed Cleanup zero & run-length contexts.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires
            old(self).mq_ok(),
            cx < 18,
            old(self).ov_mask == 0u32 ==> (
                (old(self).ghost_mq@.work_units as nat + 16nat) <= old(self).ghost_mq@.maximum_work_units as nat
                && (old(self).ghost_mq@.work_units as nat + 16nat) < u64::MAX
            ),
        ensures
            final(self).mq_ok(),
            final(self).padded@ == old(self).padded@,
            final(self).ghost_mq@.input == old(self).ghost_mq@.input,
            final(self).ghost_mq@.maximum_work_units == old(self).ghost_mq@.maximum_work_units,
            final(self).ghost_plane@ == old(self).ghost_plane@,
            final(self).ghost_bp@ == old(self).ghost_bp@,
            final(self).ghost_stats@ == old(self).ghost_stats@,
            old(self).ov_mask != 0u32 ==> final(self).ov_mask != 0u32,
            final(self).ov_mask == 0u32 ==> (
                crate::specs::part1_mq_decode(old(self).ghost_mq@, cx)
                    == (Ok::<bool, crate::DecodeError>(result), final(self).ghost_mq@)
                && final(self).ghost_mq@.work_units <= old(self).ghost_mq@.work_units + 16u64
            ),
    ))]
    #[inline(always)]
    fn decode_fast_mps(&mut self, cx: usize) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((cx & 31usize) == cx) by (bit_vector) requires cx < 18usize;
        }
        let st = self.ctx[cx & 31];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((st & 127u8) == st) by (bit_vector) requires st < 94u8;
            fast_mq_lut(st);
            crate::specs::fast_mq_table_entry_fields(st);
        }
        let entry = FAST_MQ[usize::from(st & 127)];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((entry as u8) == ((entry & 0xffu64) as u8)
                && ((entry >> 8u64) as u8) == (((entry >> 8u64) & 0xffu64) as u8)) by (bit_vector);
        }
        let qe_hi = (entry >> 32) as u32;
        let a_new = self.a_hi.wrapping_sub(qe_hi);
        if self.c >= qe_hi && (a_new as i32) < 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.ov_mask == 0u32 {
                    crate::specs::fast_mq_decode_pre_renorm(self.ghost_mq@, cx, st, entry);
                    assert((((st & 1u8) ^ 0u8) != 0u8) == ((st & 1u8) != 0u8)) by (bit_vector);
                    self.ghost_mq@ = crate::specs::Part1MqState {
                        a: a_new >> 16u32,
                        c: self.c.wrapping_sub(qe_hi),
                        work_units: (self.ghost_mq@.work_units + 1u64) as u64,
                        ..self.ghost_mq@
                    };
                }
                let cur_a_hi = self.a_hi;
                assert(a_new >= 0x8000_0000u32 && (a_new & 0xffffu32) == 0u32) by (bit_vector)
                    requires
                        cur_a_hi >= 0x8000_0000u32, (cur_a_hi & 0xffffu32) == 0u32,
                        0x0001_0000u32 <= qe_hi, qe_hi <= 0x5601_0000u32, (qe_hi & 0xffffu32) == 0u32,
                        a_new == cur_a_hi.wrapping_sub(qe_hi), (a_new as i32) < 0i32;
            }
            self.a_hi = a_new;
            self.c = self.c.wrapping_sub(qe_hi);
            return (st & 1) != 0;
        }
        let c_lt_qe = self.c < qe_hi;
        let c_next = if c_lt_qe {
            self.c
        } else {
            self.c.wrapping_sub(qe_hi)
        };
        let is_lps = c_lt_qe != (a_new < qe_hi);
        let next_st = if is_lps {
            (entry >> 8) as u8
        } else {
            entry as u8
        };
        self.ctx[cx & 31] = next_st;
        let a_ren = if c_lt_qe { qe_hi } else { a_new };
        let shift = a_ren.leading_zeros();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre_ov = self.ov_mask;
            let ghost pre_mq = self.ghost_mq@;
            let ghost mut after_pre = self.ghost_mq@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let a_u16 = a_ren >> 16u32;
            let cur_a_hi = self.a_hi;
            let cur_c = self.c;
            assert(1u32 <= a_u16 && a_u16 < 0x8000u32 && (a_u16 << 16u32) == a_ren) by (bit_vector)
                requires
                    cur_a_hi >= 0x8000_0000u32, (cur_a_hi & 0xffffu32) == 0u32,
                    0x0001_0000u32 <= qe_hi, qe_hi <= 0x5601_0000u32, (qe_hi & 0xffffu32) == 0u32,
                    a_new == cur_a_hi.wrapping_sub(qe_hi),
                    !(cur_c >= qe_hi && (a_new as i32) < 0i32),
                    c_lt_qe == (cur_c < qe_hi),
                    a_ren == (if c_lt_qe { qe_hi } else { a_new }),
                    a_u16 == (a_ren >> 16u32);
            crate::specs::fast_mq_leading_zeros_shift(a_u16);
            if pre_ov == 0u32 {
                crate::specs::fast_mq_decode_pre_renorm(pre_mq, cx, st, entry);
                assert((next_st >> 1u8) < 47u8
                    && next_st == (((next_st >> 1u8) << 1u8) | if (next_st & 1u8) != 0u8 { 1u8 } else { 0u8 })) by (bit_vector)
                    requires next_st < 94u8;
                after_pre = crate::specs::Part1MqState {
                    a: a_u16,
                    c: c_next,
                    contexts: pre_mq.contexts.update(cx as int, ((next_st >> 1u8) as u8, (next_st & 1u8) != 0u8)),
                    work_units: (pre_mq.work_units + 1u64) as u64,
                    ..pre_mq
                };
            }
        }
        self.a_hi = a_ren << shift;
        if shift <= self.ct {
            let c64 = u64::from(c_next) << shift;
            let shifted_out = (c64 >> 32) as u32;
            self.ov_mask |= shifted_out;
            self.c = c64 as u32;
            self.ct -= shift;
            #[cfg(verus_keep_ghost)]
            proof! {
                let cur_ov = self.ov_mask;
                assert(pre_ov != 0u32 ==> cur_ov != 0u32) by (bit_vector)
                    requires cur_ov == (pre_ov | shifted_out);
                if self.ov_mask == 0u32 {
                    assert(pre_ov == 0u32 && shifted_out == 0u32) by (bit_vector)
                        requires (pre_ov | shifted_out) == 0u32;
                    assert(((c_next as u64) >> ((32u32 - shift) as u64)) == 0u64 && (c64 as u32) == (c_next << shift)) by (bit_vector)
                        requires 1u32 <= shift, shift <= 15u32,
                            c64 == ((c_next as u64) << (shift as u64)),
                            shifted_out == ((c64 >> 32u64) as u32),
                            shifted_out == 0u32;
                    crate::specs::fast_mq_renorm_chunk(after_pre, shift, shift, 16);
                    let done_s = crate::specs::Part1MqState {
                        a: after_pre.a << shift,
                        c: after_pre.c << shift,
                        ct: (after_pre.ct as u32 - shift) as u8,
                        work_units: (after_pre.work_units + shift as u64) as u64,
                        ..after_pre
                    };
                    crate::specs::fast_mq_renorm_done(done_s, (16 - shift) as nat);
                    self.ghost_mq@ = done_s;
                }
            }
        } else if shift <= self.ct + 8
            && self.pos + 1 < self.padded.len()
            && self.padded[self.pos] != 0xff
        {
            let b_next = self.padded[self.pos + 1];
            #[cfg(verus_keep_ghost)]
            proof! {
                let cur_ct = self.ct;
                assert(((c_next as u64) << (cur_ct as u64)) < 0x100_0000_0000u64 && ((b_next as u64) << 8u64) < 0x1_0000u64) by (bit_vector)
                    requires cur_ct <= 8u32;
            }
            let c64 = (u64::from(c_next) << self.ct) + (u64::from(b_next) << 8);
            let rem = shift - self.ct;
            let c_final = c64 << rem;
            self.ov_mask |= (c_final >> 32) as u32;
            self.c = c_final as u32;
            #[cfg(verus_keep_ghost)]
            proof! {
                fast_mq_inline_refill_1byte(
                    self.padded@, after_pre, self.pos, c_next, self.ct, shift, b_next, pre_ov, self.ov_mask,
                );
                if self.ov_mask == 0u32 {
                    self.ghost_mq@ = crate::specs::part1_mq_renormalize(after_pre, 16).1;
                    assert(self.ghost_mq@.contexts == after_pre.contexts);
                }
            }
            self.ct = 8 - rem;
            self.pos += 1;
        } else {
            let (new_pos, new_c, new_ct, new_ov) = renorm_slow(
                self.padded,
                self.pos,
                c_next,
                self.ct,
                shift,
                self.ov_mask,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(after_pre)),
            );
            self.pos = new_pos;
            self.c = new_c;
            self.ct = new_ct;
            self.ov_mask = new_ov;
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.ov_mask == 0u32 {
                    self.ghost_mq@ = crate::specs::part1_mq_renormalize(after_pre, 16).1;
                    assert(self.ghost_mq@.contexts == after_pre.contexts);
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.ctx@[18] == 92u8);
            assert forall|i: int| 0 <= i < 19 implies #[trigger] self.ctx@[i] < 94u8 by {
                if i == cx as int {
                    assert(self.ctx@[i] == next_st);
                } else {
                    assert(self.ctx@[i] == old(self).ctx@[i]);
                }
            }
            if self.ov_mask == 0u32 {
                assert(pre_ov == 0u32);
                assert forall|i: int| 0 <= i < 19 implies {
                    let s_i = #[trigger] self.ctx@[i];
                    let c_i = self.ghost_mq@.contexts[i];
                    c_i.0 < 47u8 && s_i == (((c_i.0 as u8) << 1u8) | if c_i.1 { 1u8 } else { 0u8 })
                } by {
                    if i == cx as int {
                        assert(self.ctx@[i] == next_st);
                    } else {
                        assert(self.ctx@[i] == old(self).ctx@[i]);
                        assert(self.ghost_mq@.contexts[i] == pre_mq.contexts[i]);
                    }
                }
                assert((((st & 1u8) != 0u8) != is_lps) == (((st & 1u8) ^ if is_lps { 1u8 } else { 0u8 }) != 0u8)) by (bit_vector);
                assert(crate::specs::part1_mq_decode(pre_mq, cx)
                    == (Ok::<bool, crate::DecodeError>((((st & 1u8) != 0u8) != is_lps)), self.ghost_mq@));
            }
            assert(crate::specs::fast_mq_ctx_safe(self.ctx@));
            assert(self.a_hi >= 0x8000_0000u32 && (self.a_hi & 0xffffu32) == 0u32);
            assert(self.ct <= 8u32 && self.pos <= self.ghost_mq@.input.len());
            if self.ov_mask == 0u32 {
                assert(self.pos == self.ghost_mq@.byte_index);
                assert(self.a_hi == ((self.ghost_mq@.a as u32) << 16u32));
                assert(self.c == self.ghost_mq@.c && self.ct == self.ghost_mq@.ct as u32);
                assert(self.ctx@.len() == 32 && self.ctx@[18] == 92u8 && self.ghost_mq@.contexts.len() == 19);
                assert(crate::specs::fast_mq_ctx_match(self.ctx@, self.ghost_mq@.contexts));
                assert(self.ghost_mq@.marker_padding_count <= self.ghost_mq@.work_units + 1);
            }
            assert(self.mq_ok());
        }
        ((st & 1) != 0) != is_lps
    }

    /// Specialized branchless uniform context decoder (context 18, fixed state 46, qe=0x5601, mps=0).
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires
            old(self).mq_ok(),
            old(self).ov_mask == 0u32 ==> (
                (old(self).ghost_mq@.work_units as nat + 3nat) <= old(self).ghost_mq@.maximum_work_units as nat
                && (old(self).ghost_mq@.work_units as nat + 3nat) < u64::MAX
            ),
        ensures
            final(self).mq_ok(),
            final(self).padded@ == old(self).padded@,
            final(self).ctx@ == old(self).ctx@,
            final(self).ghost_mq@.input == old(self).ghost_mq@.input,
            final(self).ghost_mq@.maximum_work_units == old(self).ghost_mq@.maximum_work_units,
            final(self).ghost_plane@ == old(self).ghost_plane@,
            final(self).ghost_bp@ == old(self).ghost_bp@,
            final(self).ghost_stats@ == old(self).ghost_stats@,
            old(self).ov_mask != 0u32 ==> final(self).ov_mask != 0u32,
            final(self).ov_mask == 0u32 ==> (
                crate::specs::part1_mq_decode(old(self).ghost_mq@, 18)
                    == (Ok::<bool, crate::DecodeError>(result), final(self).ghost_mq@)
                && final(self).ghost_mq@.work_units <= old(self).ghost_mq@.work_units + 3u64
            ),
    ))]
    #[inline(always)]
    fn decode_uniform(&mut self) -> bool {
        let a_new = self.a_hi.wrapping_sub(UNIFORM_QE_HI);
        let c_lt_qe = self.c < UNIFORM_QE_HI;
        let a_lt_qe = a_new < UNIFORM_QE_HI;
        let c_lt_u32: u32 = if c_lt_qe { 1 } else { 0 };
        let a_lt_u32: u32 = if a_lt_qe { 1 } else { 0 };
        let is_lps = (c_lt_u32 ^ a_lt_u32) != 0;
        let c_mask = 0_u32.wrapping_sub(c_lt_u32);
        let c_next = self.c.wrapping_sub(UNIFORM_QE_HI & !c_mask);
        let a_ren = (UNIFORM_QE_HI & c_mask) | (a_new & !c_mask);
        let shift = a_ren.leading_zeros();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost pre_ov = self.ov_mask;
            let ghost pre_mq = self.ghost_mq@;
            let ghost mut after_pre = self.ghost_mq@;
            let ghost pre_a_hi = self.a_hi;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let cur_c = self.c;
            assert(
                is_lps == (c_lt_qe != a_lt_qe)
                && c_next == (if c_lt_qe { cur_c } else { cur_c.wrapping_sub(UNIFORM_QE_HI) })
                && a_ren == (if c_lt_qe { UNIFORM_QE_HI } else { a_new })
            ) by (bit_vector)
                requires
                    c_lt_u32 == (if c_lt_qe { 1u32 } else { 0u32 }),
                    a_lt_u32 == (if a_lt_qe { 1u32 } else { 0u32 }),
                    is_lps == ((c_lt_u32 ^ a_lt_u32) != 0u32),
                    c_mask == 0u32.wrapping_sub(c_lt_u32),
                    c_next == cur_c.wrapping_sub(0x5601_0000u32 & !c_mask),
                    a_ren == ((0x5601_0000u32 & c_mask) | (a_new & !c_mask));
            let a_u16 = a_ren >> 16u32;
            assert(0x29ffu32 <= a_u16 && a_u16 <= 0xffffu32 && (a_u16 << 16u32) == a_ren) by (bit_vector)
                requires
                    pre_a_hi >= 0x8000_0000u32, (pre_a_hi & 0xffffu32) == 0u32,
                    a_new == pre_a_hi.wrapping_sub(0x5601_0000u32),
                    a_ren == (if c_lt_qe { 0x5601_0000u32 } else { a_new }),
                    a_u16 == (a_ren >> 16u32);
            crate::specs::fast_mq_leading_zeros_shift(a_u16);
            crate::specs::fast_mq_uniform_shift_bound(a_u16);
            if pre_ov == 0u32 {
                fast_mq_lut(92u8);
                let entry = crate::specs::fast_mq_table_entry(92u8);
                assert(((entry >> 32u64) as u32) == 0x5601_0000u32) by (bit_vector)
                    requires entry == 0x5601_0000_0000_5c5cu64;
                crate::specs::fast_mq_decode_pre_renorm(pre_mq, 18, 92u8, entry);
                let c18 = pre_mq.contexts[18];
                let c18_0 = c18.0;
                let c18_1 = c18.1;
                assert(c18_0 == 46u8 && !c18_1) by (bit_vector)
                    requires c18_0 < 47u8, ((c18_0 << 1u8) | if c18_1 { 1u8 } else { 0u8 }) == 92u8;
                assert(((92u8 >> 1u8) as u8) == 46u8 && (92u8 & 1u8) == 0u8) by (bit_vector);
                assert(pre_mq.contexts.update(18int, (46u8, false)) =~= pre_mq.contexts);
                assert((((92u8 & 1u8) ^ if is_lps { 1u8 } else { 0u8 }) != 0u8) == is_lps) by (bit_vector);
                after_pre = crate::specs::Part1MqState {
                    a: a_u16,
                    c: c_next,
                    work_units: (pre_mq.work_units + 1u64) as u64,
                    ..pre_mq
                };
            }
        }
        self.a_hi = a_ren << shift;
        if shift <= self.ct {
            let shifted_out = (u64::from(c_next) >> (32 - shift)) as u32;
            self.ov_mask |= shifted_out;
            self.c = c_next << shift;
            self.ct -= shift;
            #[cfg(verus_keep_ghost)]
            proof! {
                let cur_ov = self.ov_mask;
                assert(pre_ov != 0u32 ==> cur_ov != 0u32) by (bit_vector)
                    requires cur_ov == (pre_ov | shifted_out);
                if self.ov_mask == 0u32 {
                    assert(pre_ov == 0u32 && shifted_out == 0u32) by (bit_vector)
                        requires (pre_ov | shifted_out) == 0u32;
                    if shift == 0u32 {
                        let a_u16 = a_ren >> 16u32;
                        assert((c_next << 0u32) == c_next && (a_u16 << 0u32) == a_u16 && (a_ren << 0u32) == a_ren) by (bit_vector);
                        assert(!c_lt_qe && (a_new as i32) < 0i32) by (bit_vector)
                            requires
                                pre_a_hi >= 0x8000_0000u32,
                                a_new == pre_a_hi.wrapping_sub(0x5601_0000u32),
                                a_ren == (if c_lt_qe { 0x5601_0000u32 } else { a_new }),
                                (a_ren >> 16u32) >= 0x8000u32;
                        self.ghost_mq@ = after_pre;
                    } else {
                        assert(1u32 <= shift && shift <= 2u32);
                        assert(!(!c_lt_qe && (a_new as i32) < 0i32)) by (bit_vector)
                            requires
                                a_ren == (if c_lt_qe { 0x5601_0000u32 } else { a_new }),
                                (a_ren >> 16u32) < 0x8000u32;
                        assert(((c_next as u64) >> ((32u32 - shift) as u64)) == 0u64) by (bit_vector)
                            requires 1u32 <= shift, shift <= 2u32,
                                shifted_out == ((c_next as u64) >> ((32u32 - shift) as u64)) as u32,
                                shifted_out == 0u32;
                        crate::specs::fast_mq_renorm_chunk(after_pre, shift, shift, 16);
                        let done_s = crate::specs::Part1MqState {
                            a: after_pre.a << shift,
                            c: after_pre.c << shift,
                            ct: (after_pre.ct as u32 - shift) as u8,
                            work_units: (after_pre.work_units + shift as u64) as u64,
                            ..after_pre
                        };
                        crate::specs::fast_mq_renorm_done(done_s, (16 - shift) as nat);
                        self.ghost_mq@ = done_s;
                    }
                }
            }
        } else {
            let (new_pos, new_c, new_ct, new_ov) = renorm_slow(
                self.padded,
                self.pos,
                c_next,
                self.ct,
                shift,
                self.ov_mask,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(after_pre)),
            );
            self.pos = new_pos;
            self.c = new_c;
            self.ct = new_ct;
            self.ov_mask = new_ov;
            #[cfg(verus_keep_ghost)]
            proof! {
                if self.ov_mask == 0u32 {
                    assert(1u32 <= shift && shift <= 2u32);
                    assert(!(!c_lt_qe && (a_new as i32) < 0i32)) by (bit_vector)
                        requires
                            a_ren == (if c_lt_qe { 0x5601_0000u32 } else { a_new }),
                            (a_ren >> 16u32) < 0x8000u32;
                    self.ghost_mq@ = crate::specs::part1_mq_renormalize(after_pre, 16).1;
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if self.ov_mask == 0u32 {
                assert(pre_ov == 0u32);
                assert(crate::specs::part1_mq_decode(pre_mq, 18usize)
                    == (Ok::<bool, crate::DecodeError>(is_lps), self.ghost_mq@));
                assert(self.ghost_mq@.work_units <= pre_mq.work_units + 3u64);
            }
        }
        is_lps
    }
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn fast_zero_lut_matches(
    orientation: SubbandOrientation,
    zc_bits: u8,
)
    ensures
        ({
            let lut = match orientation {
                SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                SubbandOrientation::Hl => ZERO_HL@,
                SubbandOrientation::Hh => ZERO_HH@,
            };
            lut[zc_bits as int] == crate::specs::part1_legacy_zero_context(
                crate::specs::compact_flag_summary(zc_bits, 0u8),
                orientation,
            ) && lut[zc_bits as int] < 9u8
        }),
{
    match orientation {
        SubbandOrientation::Ll | SubbandOrientation::Lh => {
            zero_lut_normal(zc_bits);
            assert(ZERO_NORMAL@[zc_bits as int] == crate::specs::part1_legacy_zero_context(
                crate::specs::compact_flag_summary(zc_bits, 0u8),
                orientation,
            ));
        }
        SubbandOrientation::Hl => {
            zero_lut_hl(zc_bits);
            assert(ZERO_HL@[zc_bits as int] == crate::specs::part1_legacy_zero_context(
                crate::specs::compact_flag_summary(zc_bits, 0u8),
                orientation,
            ));
        }
        SubbandOrientation::Hh => {
            zero_lut_hh(zc_bits);
            assert(ZERO_HH@[zc_bits as int] == crate::specs::part1_legacy_zero_context(
                crate::specs::compact_flag_summary(zc_bits, 0u8),
                orientation,
            ));
        }
    }
}

#[verifier::spinoff_prover]
proof fn fast_sign_idx_combine(
    s_n: u64,
    n_n: u64,
    s_w: u64,
    n_w: u64,
    s_e: u64,
    n_e: u64,
    s_s: u64,
    n_s: u64,
)
    requires
        s_n <= 1u64, n_n <= 1u64,
        s_w <= 1u64, n_w <= 1u64,
        s_e <= 1u64, n_e <= 1u64,
        s_s <= 1u64, n_s <= 1u64,
    ensures
        ({
            let raw = n_n
                | (n_w << 1u64)
                | (n_e << 2u64)
                | (n_s << 3u64)
                | (s_n << 4u64)
                | (s_w << 5u64)
                | (s_e << 6u64)
                | (s_s << 7u64);
            let sn8 = s_n as u8;
            let sw8 = s_w as u8;
            let se8 = s_e as u8;
            let ss8 = s_s as u8;
            let nn8 = n_n as u8;
            let nw8 = n_w as u8;
            let ne8 = n_e as u8;
            let ns8 = n_s as u8;
            let idx8: u8 = ((sn8 << 4u8) | (sw8 << 5u8) | (se8 << 6u8) | (ss8 << 7u8)
                | nn8 | (nw8 << 1u8) | (ne8 << 2u8) | (ns8 << 3u8)) as u8;
            raw < 256u64 && (raw as u8) == idx8
        }),
{
    let raw: u64 = n_n
        | (n_w << 1u64)
        | (n_e << 2u64)
        | (n_s << 3u64)
        | (s_n << 4u64)
        | (s_w << 5u64)
        | (s_e << 6u64)
        | (s_s << 7u64);
    let sn8 = s_n as u8;
    let sw8 = s_w as u8;
    let se8 = s_e as u8;
    let ss8 = s_s as u8;
    let nn8 = n_n as u8;
    let nw8 = n_w as u8;
    let ne8 = n_e as u8;
    let ns8 = n_s as u8;
    let idx8: u8 = (sn8 << 4u8) | (sw8 << 5u8) | (se8 << 6u8) | (ss8 << 7u8)
        | nn8 | (nw8 << 1u8) | (ne8 << 2u8) | (ns8 << 3u8);
    assert(raw < 256u64 && (raw as u8) == idx8) by (bit_vector)
        requires s_n <= 1u64, n_n <= 1u64, s_w <= 1u64, n_w <= 1u64,
            s_e <= 1u64, n_e <= 1u64, s_s <= 1u64, n_s <= 1u64,
            raw == (n_n | (n_w << 1u64) | (n_e << 2u64) | (n_s << 3u64)
                | (s_n << 4u64) | (s_w << 5u64) | (s_e << 6u64) | (s_s << 7u64)),
            sn8 == (s_n as u8), sw8 == (s_w as u8), se8 == (s_e as u8), ss8 == (s_s as u8),
            nn8 == (n_n as u8), nw8 == (n_w as u8), ne8 == (n_e as u8), ns8 == (n_s as u8),
            idx8 == ((sn8 << 4u8) | (sw8 << 5u8) | (se8 << 6u8) | (ss8 << 7u8)
                | nn8 | (nw8 << 1u8) | (ne8 << 2u8) | (ns8 << 3u8));
}

#[verifier::spinoff_prover]
proof fn fast_sign_table_lookup(
    idx8: u8,
    summary: super::NeighborSummary,
    s_n: u8,
    n_n: u8,
    s_w: u8,
    n_w: u8,
    s_e: u8,
    n_e: u8,
    s_s: u8,
    n_s: u8,
)
    requires
        s_n <= 1u8 && s_w <= 1u8 && s_e <= 1u8 && s_s <= 1u8,
        n_n <= s_n && n_w <= s_w && n_e <= s_e && n_s <= s_s,
        (((idx8 / 16u8) % 2u8) == s_n),
        (((idx8 / 32u8) % 2u8) == s_w),
        (((idx8 / 64u8) % 2u8) == s_e),
        (((idx8 / 128u8) % 2u8) == s_s),
        ((idx8 % 2u8) == n_n),
        (((idx8 / 2u8) % 2u8) == n_w),
        (((idx8 / 4u8) % 2u8) == n_e),
        (((idx8 / 8u8) % 2u8) == n_s),
        crate::specs::part1_legacy_sign_context(summary)
            == crate::specs::part1_legacy_sign_context(super::NeighborSummary {
                horizontal_significant: (s_w + s_e) as u8,
                vertical_significant: (s_n + s_s) as u8,
                diagonal_significant: 0u8,
                horizontal_sign_balance: ((s_w as int + s_e as int) - 2 * (n_w as int + n_e as int)) as i8,
                vertical_sign_balance: ((s_n as int + s_s as int) - 2 * (n_n as int + n_s as int)) as i8,
            }),
    ensures
        ({
            let entry = SIGN_TABLE@[idx8 as int];
            let sc = crate::specs::part1_legacy_sign_context(summary);
            9u8 <= sc.context && sc.context <= 13u8
                && (entry >> 1u8) == sc.context
                && ((entry & 1u8) != 0u8) == sc.predicted_negative
        }),
{
    sign_lut(idx8);
    let entry = SIGN_TABLE@[idx8 as int];
    let sc = crate::specs::part1_legacy_sign_context(summary);
    let sc_cx = sc.context;
    let sc_pn = sc.predicted_negative;
    assert(9u8 <= sc_cx && sc_cx <= 13u8);
    assert(((entry >> 1u8) == sc_cx) && (((entry & 1u8) != 0u8) == sc_pn)) by (bit_vector)
        requires 9u8 <= sc_cx, sc_cx <= 13u8,
            entry == (((sc_cx * 2u8) + if sc_pn { 1u8 } else { 0u8 }) as u8);
}

#[verifier::spinoff_prover]
proof fn fast_sign_mark_stat_step(
    pre_frame: crate::specs::Part1LegacyFrame,
    post_mq: crate::specs::Part1MqState,
    post_plane: crate::specs::Tier1RawPlane,
    x: u16,
    y: u16,
    summary: super::NeighborSummary,
    bit: bool,
)
    requires
        pre_frame.symbols is Mq,
        crate::specs::part1_mq_decode(
            pre_frame.symbols->Mq_0,
            crate::specs::part1_legacy_sign_context(summary).context as usize,
        ) == (Ok::<bool, crate::DecodeError>(bit), post_mq),
        crate::specs::part1_legacy_mark(
            pre_frame.plane,
            x,
            y,
            pre_frame.state.bitplane,
            bit != crate::specs::part1_legacy_sign_context(summary).predicted_negative,
        ) == (Ok::<(), crate::DecodeError>(()), post_plane),
        (pre_frame.statistics.coding_symbols as nat + 1nat) <= u32::MAX,
        (pre_frame.statistics.newly_significant as nat + 1nat) <= u32::MAX,
    ensures
        crate::specs::part1_legacy_sign_mark_stat(pre_frame, x, y, summary)
            == (Ok::<(), crate::DecodeError>(()), crate::specs::Part1LegacyFrame {
                plane: post_plane,
                state: pre_frame.state,
                symbols: crate::specs::Part1LegacySymbols::Mq(post_mq),
                statistics: Tier1PassStatistics {
                    coding_symbols: (pre_frame.statistics.coding_symbols + 1u32) as u32,
                    newly_significant: (pre_frame.statistics.newly_significant + 1u32) as u32,
                    ..pre_frame.statistics
                },
            }),
{
    reveal(crate::specs::part1_legacy_symbol);
    reveal(crate::specs::part1_legacy_sign_mark);
    reveal(crate::specs::part1_legacy_sign_mark_stat);
}

#[verifier::spinoff_prover]
proof fn fast_pass0_es_zero(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: crate::specs::Tier1RawPlane,
    x: usize,
    y: usize,
)
    requires
        crate::specs::fast_flags_match_plane(w, h, flags, mag, plane),
        fast_pass0_future_insig(w, h, plane, (y / 4) as int, x as int, (y % 4) as int),
        x < w,
        y < h,
    ensures
        ({
            let fw = w + 2;
            let s = y / 4;
            let r = y % 4;
            let idx = (s + 1) * fw + (x + 1);
            let f = flags[idx as int];
            let fr = flags[(idx + 1) as int];
            let fs_w = flags[(idx + fw) as int];
            let s_e = ((fr >> (r as u64)) & 1u64) as u8;
            let n_e = ((fr >> ((12 + r) as u64)) & 1u64) as u8;
            let s_s = if r == 3 { (fs_w & 1u64) as u8 } else { ((f >> ((r + 1) as u64)) & 1u64) as u8 };
            let n_s = if r == 3 { ((fs_w >> 12u64) & 1u64) as u8 } else { ((f >> ((13 + r) as u64)) & 1u64) as u8 };
            s_e == 0u8 && n_e == 0u8 && s_s == 0u8 && n_s == 0u8
        }),
{
    let fw = w + 2;
    let s = y / 4;
    let r = y % 4;
    let idx = (s + 1) * fw + (x + 1);
    crate::specs::fast_idx_bounds(w, h, x, s);
    let ru: u64 = r as u64;
    let f = flags[idx as int];
    let fr = flags[(idx + 1) as int];
    if x + 1 < w {
        assert(y * w + (x + 1) < w * h) by (nonlinear_arith) requires x + 1 < w, y < h;
        let _ec = plane.coefficients[(y * w + (x + 1)) as int];
        assert(!_ec.significant);
        assert(!crate::specs::fast_sig_bit(fr, r as int) && !crate::specs::fast_sign_bit(fr, r as int));
        assert(((fr >> ru) & 1u64) == 0u64 && ((fr >> (12u64 + ru)) & 1u64) == 0u64) by (bit_vector)
            requires ru < 4u64, (fr & (1u64 << ru)) == 0u64, (fr & (1u64 << (12u64 + ru))) == 0u64;
    } else {
        assert((fr & 0xffffu64) == 0u64);
        assert(((fr >> ru) & 1u64) == 0u64 && ((fr >> (12u64 + ru)) & 1u64) == 0u64) by (bit_vector)
            requires ru < 4u64, (fr & 0xffffu64) == 0u64;
    }
    if r < 3 {
        let rp1: u64 = (r + 1) as u64;
        if y + 1 < h {
            assert((y + 1) * w + x < w * h) by (nonlinear_arith) requires x < w, y + 1 < h;
            let _sc = plane.coefficients[((y + 1) * w + x) as int];
            assert(!_sc.significant);
            assert(!crate::specs::fast_sig_bit(f, (r + 1) as int) && !crate::specs::fast_sign_bit(f, (r + 1) as int));
        } else {
            let _f_trig = flags[crate::specs::fast_flag_idx(fw as int, x as int, s as int)];
            assert(!crate::specs::fast_sig_bit(f, (r + 1) as int) && !crate::specs::fast_sign_bit(f, (r + 1) as int));
        }
        assert(((f >> rp1) & 1u64) == 0u64 && ((f >> (13u64 + ru)) & 1u64) == 0u64) by (bit_vector)
            requires ru < 3u64, rp1 == (ru + 1u64),
                (f & (1u64 << rp1)) == 0u64, (f & (1u64 << (12u64 + rp1))) == 0u64;
    } else {
        let dn_f = flags[(idx + fw) as int];
        assert((s + 2) * fw + (x + 1) == idx + fw) by (nonlinear_arith)
            requires idx == (s + 1) * fw + (x + 1);
        if y + 1 < h {
            assert((y + 1) / 4 == s + 1 && (y + 1) % 4 == 0);
            assert(crate::specs::fast_flag_idx(fw as int, x as int, (s + 1) as int) == (idx + fw) as int);
            assert((y + 1) * w + x < w * h) by (nonlinear_arith) requires x < w, y + 1 < h;
            let _sc = plane.coefficients[((y + 1) * w + x) as int];
            assert(!_sc.significant);
            assert(!crate::specs::fast_sig_bit(dn_f, 0) && !crate::specs::fast_sign_bit(dn_f, 0));
            assert((dn_f & 1u64) == 0u64 && ((dn_f >> 12u64) & 1u64) == 0u64) by (bit_vector)
                requires (dn_f & (1u64 << 0u64)) == 0u64, (dn_f & (1u64 << 12u64)) == 0u64;
        } else {
            #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
            assert(s + 1 == sh && ((sh + 1) * fw + (x + 1)) == idx + fw);
            let _b = flags[(sh + 1) * fw + (x + 1)];
            assert((dn_f & 0xffffu64) == 0u64);
            assert((dn_f & 1u64) == 0u64 && ((dn_f >> 12u64) & 1u64) == 0u64) by (bit_vector)
                requires (dn_f & 0xffffu64) == 0u64;
        }
    }
}

#[verifier::spinoff_prover]
proof fn fast_pass0_mark_preserves_future(
    w: usize,
    h: usize,
    pre_plane: crate::specs::Tier1RawPlane,
    x: usize,
    y: usize,
    bp: u16,
    neg: bool,
)
    requires
        fast_pass0_future_insig(w, h, pre_plane, (y / 4) as int, x as int, (y % 4) as int),
        x < w,
        y < h,
        w <= 4096 && h <= 4096 && w * h <= 4096,
        bp < 31u16,
        crate::specs::part1_legacy_mark(pre_plane, x as u16, y as u16, bp, neg).0.is_ok(),
    ensures
        fast_pass0_future_insig(
            w,
            h,
            crate::specs::part1_legacy_mark(pre_plane, x as u16, y as u16, bp, neg).1,
            (y / 4) as int,
            x as int,
            (y % 4 + 1) as int,
        ),
{
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let _c = pre_plane.coefficients[(y * w + x) as int];
    reveal(crate::specs::part1_legacy_mark);
    let marked = crate::specs::part1_legacy_mark(pre_plane, x as u16, y as u16, bp, neg);
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let after = ts > (y / 4) as int || (ts == (y / 4) as int && (tx > x as int || (tx == x as int && tr >= (y % 4 + 1) as int)));
        after ==> !(#[trigger] marked.1.coefficients[ty * (w as int) + tx]).significant
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        let after = ts > (y / 4) as int || (ts == (y / 4) as int && (tx > x as int || (tx == x as int && tr >= (y % 4 + 1) as int)));
        if after {
            if ty * (w as int) + tx == (y * w + x) as int {
                crate::specs::compact_coordinate_injective(w, tx, ty, x as int, y as int);
                assert(false);
            }
            let _old_c = pre_plane.coefficients[ty * (w as int) + tx];
        }
    }
}

pub(crate) open spec fn fast_pass0_future_insig(
    w: usize,
    h: usize,
    plane: crate::specs::Tier1RawPlane,
    cur_s: int,
    cur_x: int,
    cur_r: int,
) -> bool {
    plane.width == w as u16
        && plane.height == h as u16
        && plane.coefficients.len() == w * h
        && (forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h ==> {
            let ts = ty / 4;
            let tr = ty % 4;
            let after = ts > cur_s || (ts == cur_s && (tx > cur_x || (tx == cur_x && tr >= cur_r)));
            after ==> !(#[trigger] plane.coefficients[ty * (w as int) + tx]).significant
        })
}

} // verus!

#[inline(always)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result@ == match orientation {
            SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
            SubbandOrientation::Hl => ZERO_HL@,
            SubbandOrientation::Hh => ZERO_HH@,
        },
))]
fn zero_lut_for_orientation(orientation: SubbandOrientation) -> &'static [u8; 256] {
    match orientation {
        SubbandOrientation::Ll | SubbandOrientation::Lh => &ZERO_NORMAL,
        SubbandOrientation::Hl => &ZERO_HL,
        SubbandOrientation::Hh => &ZERO_HH,
    }
}

/// Mark sample `(x, y)` significant with sign `neg` and shifted magnitude `oneplushalf`,
/// propagating its significance bit into all 8 neighbors' precomputed ZC masks.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        crate::specs::fast_flags_match_plane(w, h@, old(flags)@, old(mag)@, ghost_plane@),
        x < w,
        y < h@,
        fw == w + 2,
        r == y % 4,
        idx == (y / 4 + 1) * fw + (x + 1),
        bp@ < 31u16,
        oneplushalf == (((1u32 << (bp@ as u32)) << 1u32) | (1u32 << (bp@ as u32))),
        !ghost_plane@.coefficients[(y * w + x) as int].significant,
    ensures
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        ({
            let marked = crate::specs::part1_legacy_mark(ghost_plane@, x as u16, y as u16, bp@, neg);
            marked.0.is_ok()
                && crate::specs::fast_flags_match_plane(w, h@, final(flags)@, final(mag)@, marked.1)
        }),
        forall|i: int| 0 <= i < old(flags)@.len() ==>
            (#[trigger] final(flags)@[i] & 0xf0u64) == (old(flags)@[i] & 0xf0u64),
        forall|i: int| 0 <= i < old(flags)@.len() && i != idx as int ==>
            (#[trigger] final(flags)@[i] & 0xffffu64) == (old(flags)@[i] & 0xffffu64),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn mark_sig_packed(
    flags: &mut [u64],
    mag: &mut [u32],
    fw: usize,
    idx: usize,
    r: usize,
    x: usize,
    y: usize,
    w: usize,
    neg: bool,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: Ghost<usize>,
    #[cfg(verus_keep_ghost)] bp: Ghost<u16>,
    #[cfg(verus_keep_ghost)] ghost_plane: Ghost<crate::specs::Tier1RawPlane>,
) {
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = y / 4;
        crate::specs::fast_idx_bounds(w, h@, x, s);
        assert(y * w + x < w * h@) by (nonlinear_arith) requires x < w, y < h@;
        assert(idx >= fw + 1);
        assert(idx + fw + 1 < flags@.len());
    }
    let bit = (1_u64 << r) | if neg { 1_u64 << (12 + r) } else { 0 };
    flags[idx] |= bit | SELF_ZC[r];
    flags[idx - 1] |= LEFT_ZC[r];
    flags[idx + 1] |= RIGHT_ZC[r];
    if r == 0 {
        let up = idx - fw;
        flags[up - 1] |= ABOVE_SE;
        flags[up] |= ABOVE_S;
        flags[up + 1] |= ABOVE_SW;
    } else if r == 3 {
        let dn = idx + fw;
        flags[dn - 1] |= BELOW_NE;
        flags[dn] |= BELOW_N;
        flags[dn + 1] |= BELOW_NW;
    }
    mag[y * w + x] = oneplushalf;
    #[cfg(verus_keep_ghost)]
    proof! {
        let ru: u64 = r as u64;
        let szc = SELF_ZC@[r as int];
        let lzc = LEFT_ZC@[r as int];
        let rzc = RIGHT_ZC@[r as int];
        assert(
            (bit & 0xf0u64) == 0u64
            && (szc & 0xffffu64) == 0u64
            && (lzc & 0xffffu64) == 0u64
            && (rzc & 0xffffu64) == 0u64
            && (ABOVE_SE & 0xffffu64) == 0u64
            && (ABOVE_S & 0xffffu64) == 0u64
            && (ABOVE_SW & 0xffffu64) == 0u64
            && (BELOW_NE & 0xffffu64) == 0u64
            && (BELOW_N & 0xffffu64) == 0u64
            && (BELOW_NW & 0xffffu64) == 0u64
        ) by (bit_vector)
            requires ru < 4u64,
                bit == ((1u64 << ru) | if neg { 1u64 << (12u64 + ru) } else { 0u64 }),
                szc == (if ru == 0u64 { 0x0000_0000_0200_0000u64 } else if ru == 1u64 { 0x0000_0002_0040_0000u64 } else if ru == 2u64 { 0x0000_0200_4000_0000u64 } else { 0x0000_0040_0000_0000u64 }),
                lzc == (if ru == 0u64 { 0x0000_0000_0410_0000u64 } else if ru == 1u64 { 0x0000_0004_1080_0000u64 } else if ru == 2u64 { 0x0000_0410_8000_0000u64 } else { 0x0000_1080_0000_0000u64 }),
                rzc == (if ru == 0u64 { 0x0000_0000_0108_0000u64 } else if ru == 1u64 { 0x0000_0001_0820_0000u64 } else if ru == 2u64 { 0x0000_0108_2000_0000u64 } else { 0x0000_0820_0000_0000u64 });
        assert(szc == crate::specs::fast_self_zc(r as int)
            && lzc == crate::specs::fast_left_zc(r as int)
            && rzc == crate::specs::fast_right_zc(r as int));
        crate::specs::fast_mark_sig_preserves_plane(
            w, h@, old(flags)@, flags@, old(mag)@, mag@, ghost_plane@, x, y / 4, r, bp@, neg,
        );
        assert forall|i: int| 0 <= i < old(flags)@.len() implies
            (#[trigger] flags@[i] & 0xf0u64) == (old(flags)@[i] & 0xf0u64) by {
            let ob = old(flags)@[i];
            let nw = flags@[i];
            if i == idx as int {
                assert((nw & 0xf0u64) == (ob & 0xf0u64)) by (bit_vector)
                    requires nw == (ob | (bit | szc)), (bit & 0xf0u64) == 0u64, (szc & 0xffffu64) == 0u64;
            } else if i == (idx - 1) as int {
                assert((nw & 0xf0u64) == (ob & 0xf0u64)) by (bit_vector)
                    requires nw == (ob | lzc), (lzc & 0xffffu64) == 0u64;
            } else if i == (idx + 1) as int {
                assert((nw & 0xf0u64) == (ob & 0xf0u64)) by (bit_vector)
                    requires nw == (ob | rzc), (rzc & 0xffffu64) == 0u64;
            } else if r == 0 && i == (idx - fw - 1) as int {
                assert((nw & 0xf0u64) == (ob & 0xf0u64)) by (bit_vector)
                    requires nw == (ob | ABOVE_SE), (ABOVE_SE & 0xffffu64) == 0u64;
            } else if r == 0 && i == (idx - fw) as int {
                assert((nw & 0xf0u64) == (ob & 0xf0u64)) by (bit_vector)
                    requires nw == (ob | ABOVE_S), (ABOVE_S & 0xffffu64) == 0u64;
            } else if r == 0 && i == (idx - fw + 1) as int {
                assert((nw & 0xf0u64) == (ob & 0xf0u64)) by (bit_vector)
                    requires nw == (ob | ABOVE_SW), (ABOVE_SW & 0xffffu64) == 0u64;
            } else if r == 3 && i == (idx + fw - 1) as int {
                assert((nw & 0xf0u64) == (ob & 0xf0u64)) by (bit_vector)
                    requires nw == (ob | BELOW_NE), (BELOW_NE & 0xffffu64) == 0u64;
            } else if r == 3 && i == (idx + fw) as int {
                assert((nw & 0xf0u64) == (ob & 0xf0u64)) by (bit_vector)
                    requires nw == (ob | BELOW_N), (BELOW_N & 0xffffu64) == 0u64;
            } else if r == 3 && i == (idx + fw + 1) as int {
                assert((nw & 0xf0u64) == (ob & 0xf0u64)) by (bit_vector)
                    requires nw == (ob | BELOW_NW), (BELOW_NW & 0xffffu64) == 0u64;
            }
        }
        assert forall|i: int| 0 <= i < old(flags)@.len() && i != idx as int implies
            (#[trigger] flags@[i] & 0xffffu64) == (old(flags)@[i] & 0xffffu64) by {
            let ob = old(flags)@[i];
            let nw = flags@[i];
            if i == (idx - 1) as int {
                assert((nw & 0xffffu64) == (ob & 0xffffu64)) by (bit_vector)
                    requires nw == (ob | lzc), (lzc & 0xffffu64) == 0u64;
            } else if i == (idx + 1) as int {
                assert((nw & 0xffffu64) == (ob & 0xffffu64)) by (bit_vector)
                    requires nw == (ob | rzc), (rzc & 0xffffu64) == 0u64;
            } else if r == 0 && i == (idx - fw - 1) as int {
                assert((nw & 0xffffu64) == (ob & 0xffffu64)) by (bit_vector)
                    requires nw == (ob | ABOVE_SE), (ABOVE_SE & 0xffffu64) == 0u64;
            } else if r == 0 && i == (idx - fw) as int {
                assert((nw & 0xffffu64) == (ob & 0xffffu64)) by (bit_vector)
                    requires nw == (ob | ABOVE_S), (ABOVE_S & 0xffffu64) == 0u64;
            } else if r == 0 && i == (idx - fw + 1) as int {
                assert((nw & 0xffffu64) == (ob & 0xffffu64)) by (bit_vector)
                    requires nw == (ob | ABOVE_SW), (ABOVE_SW & 0xffffu64) == 0u64;
            } else if r == 3 && i == (idx + fw - 1) as int {
                assert((nw & 0xffffu64) == (ob & 0xffffu64)) by (bit_vector)
                    requires nw == (ob | BELOW_NE), (BELOW_NE & 0xffffu64) == 0u64;
            } else if r == 3 && i == (idx + fw) as int {
                assert((nw & 0xffffu64) == (ob & 0xffffu64)) by (bit_vector)
                    requires nw == (ob | BELOW_N), (BELOW_N & 0xffffu64) == 0u64;
            } else if r == 3 && i == (idx + fw + 1) as int {
                assert((nw & 0xffffu64) == (ob & 0xffffu64)) by (bit_vector)
                    requires nw == (ob | BELOW_NW), (BELOW_NW & 0xffffu64) == 0u64;
            }
        }
    }
}

/// Decode sign bit for `(x, y)` using all 4 cardinal neighbors and mark the sample significant.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(mq).mq_ok(),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        x < w,
        y < h,
        fw == w + 2,
        r == y % 4,
        idx == (y / 4 + 1) * fw + (x + 1),
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        !old(mq).ghost_plane@.coefficients[(y * w + x) as int].significant,
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 16nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 16nat) < u64::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 1nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 1nat) <= u32::MAX
        ),
    ensures
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::part1_legacy_mark(
            old(mq).ghost_plane@,
            x as u16,
            y as u16,
            old(mq).ghost_bp@.bitplane,
            final(mq).ghost_plane@.coefficients[(y * w + x) as int].negative,
        ) == (Ok::<(), crate::DecodeError>(()), final(mq).ghost_plane@),
        forall|i: int| 0 <= i < old(flags)@.len() ==>
            (#[trigger] final(flags)@[i] & 0xf0u64) == (old(flags)@[i] & 0xf0u64),
        forall|i: int| 0 <= i < old(flags)@.len() && i != idx as int ==>
            (#[trigger] final(flags)@[i] & 0xffffu64) == (old(flags)@[i] & 0xffffu64),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            let nb = crate::specs::ht_neighbors(old(mq).ghost_plane@, x as u16, y as u16, causal);
            nb.is_ok()
                && crate::specs::part1_legacy_sign_mark_stat(pre_frame, x as u16, y as u16, nb.get_Ok_0())
                    == (Ok::<(), crate::DecodeError>(()), post_frame)
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 16u64
                && final(mq).ghost_stats@ == (Tier1PassStatistics {
                    coding_symbols: (old(mq).ghost_stats@.coding_symbols + 1u32) as u32,
                    newly_significant: (old(mq).ghost_stats@.newly_significant + 1u32) as u32,
                    ..old(mq).ghost_stats@
                })
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn decode_sign_and_mark(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    fw: usize,
    idx: usize,
    r: usize,
    x: usize,
    y: usize,
    w: usize,
    oneplushalf: u32,
    causal: bool,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, y / 4);
        assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    }
    if idx < fw + 1 || idx + fw + 1 >= flags.len() || y * w + x >= mag.len() {
        return;
    }
    let f = flags[idx];
    let w_f = flags[idx - 1];
    let e_f = flags[idx + 1];
    let s_w = (w_f >> r) & 1;
    let n_w = (w_f >> (12 + r)) & 1;
    let s_e = (e_f >> r) & 1;
    let n_e = (e_f >> (12 + r)) & 1;
    let (s_n, n_n) = if r > 0 {
        ((f >> (r - 1)) & 1, (f >> (11 + r)) & 1)
    } else {
        let up_f = flags[idx - fw];
        ((up_f >> 3) & 1, (up_f >> 15) & 1)
    };
    let (s_s, n_s) = if r < 3 {
        ((f >> (r + 1)) & 1, (f >> (13 + r)) & 1)
    } else if causal {
        (0_u64, 0_u64)
    } else {
        let dn_f = flags[idx + fw];
        (dn_f & 1, (dn_f >> 12) & 1)
    };
    let sbits = (n_n
        | (n_w << 1)
        | (n_e << 2)
        | (n_s << 3)
        | (s_n << 4)
        | (s_w << 5)
        | (s_e << 6)
        | (s_s << 7)) as usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        let ru: u64 = r as u64;
        let fn_w = flags@[(idx - fw) as int];
        let fs_w = flags@[(idx + fw) as int];
        assert(s_w <= 1u64 && n_w <= 1u64 && s_e <= 1u64 && n_e <= 1u64) by (bit_vector)
            requires s_w == ((w_f >> ru) & 1u64), n_w == ((w_f >> (12u64 + ru)) & 1u64),
                s_e == ((e_f >> ru) & 1u64), n_e == ((e_f >> (12u64 + ru)) & 1u64);
        if r > 0 {
            let rm1: u64 = (r - 1) as u64;
            let rp11: u64 = (11 + r) as u64;
            assert(s_n <= 1u64 && n_n <= 1u64) by (bit_vector)
                requires s_n == ((f >> rm1) & 1u64), n_n == ((f >> rp11) & 1u64);
        } else {
            assert(s_n <= 1u64 && n_n <= 1u64) by (bit_vector)
                requires s_n == ((fn_w >> 3u64) & 1u64), n_n == ((fn_w >> 15u64) & 1u64);
        }
        if r < 3 {
            let rp1: u64 = (r + 1) as u64;
            let rp13: u64 = (13 + r) as u64;
            assert(s_s <= 1u64 && n_s <= 1u64) by (bit_vector)
                requires s_s == ((f >> rp1) & 1u64), n_s == ((f >> rp13) & 1u64);
        } else if !causal {
            assert(s_s <= 1u64 && n_s <= 1u64) by (bit_vector)
                requires s_s == (fs_w & 1u64), n_s == ((fs_w >> 12u64) & 1u64);
        }
        fast_sign_idx_combine(s_n, n_n, s_w, n_w, s_e, n_e, s_s, n_s);
        assert(sbits < 256);
    }
    let entry = SIGN_TABLE[sbits];
    let cx = usize::from(entry >> 1);
    let pred_neg = (entry & 1) != 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost pre_plane = mq.ghost_plane@;
        let ghost pre_mq = mq.ghost_mq@;
        let ghost pre_stats = mq.ghost_stats@;
        let ghost pre_ov = mq.ov_mask;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_sign_bits_match_ht_neighbors(w, h, flags@, mag@, pre_plane, x, y / 4, r, causal);
        let summary = crate::specs::ht_neighbors(pre_plane, x as u16, y as u16, causal).get_Ok_0();
        fast_sign_table_lookup(
            sbits as u8,
            summary,
            s_n as u8, n_n as u8, s_w as u8, n_w as u8, s_e as u8, n_e as u8, s_s as u8, n_s as u8,
        );
        assert(cx < 18usize);
    }
    let bit = mq.decode_branchless(cx);
    let neg = bit != pred_neg;
    mark_sig_packed(
        flags,
        mag,
        fw,
        idx,
        r,
        x,
        y,
        w,
        neg,
        oneplushalf,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(h)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(mq.ghost_bp@.bitplane)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(pre_plane)),
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part1_legacy_mark);
        let marked = crate::specs::part1_legacy_mark(pre_plane, x as u16, y as u16, mq.ghost_bp@.bitplane, neg);
        mq.ghost_plane@ = marked.1;
        assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
        assert(mq.ghost_plane@.coefficients[(y * w + x) as int].negative == neg);
        if mq.ov_mask == 0u32 {
            assert(pre_ov == 0u32);
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: pre_plane,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(pre_mq),
                statistics: pre_stats,
            };
            let summary = crate::specs::ht_neighbors(pre_plane, x as u16, y as u16, causal).get_Ok_0();
            fast_sign_mark_stat_step(pre_frame, mq.ghost_mq@, marked.1, x as u16, y as u16, summary, bit);
            mq.ghost_stats@ = Tier1PassStatistics {
                coding_symbols: (pre_stats.coding_symbols + 1u32) as u32,
                newly_significant: (pre_stats.newly_significant + 1u32) as u32,
                ..pre_stats
            };
        }
    }
}

/// Pass-0 non-causal sign decode and mark: exploits guaranteed-zero East and South neighbors.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(mq).mq_ok(),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        fast_pass0_future_insig(w, h, old(mq).ghost_plane@, (y / 4) as int, x as int, (y % 4) as int),
        x < w,
        y < h,
        fw == w + 2,
        r == y % 4,
        idx == (y / 4 + 1) * fw + (x + 1),
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 16nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 16nat) < u64::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 1nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 1nat) <= u32::MAX
        ),
    ensures
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        fast_pass0_future_insig(w, h, final(mq).ghost_plane@, (y / 4) as int, x as int, (y % 4 + 1) as int),
        forall|i: int| 0 <= i < old(flags)@.len() ==>
            (#[trigger] final(flags)@[i] & 0xf0u64) == (old(flags)@[i] & 0xf0u64),
        forall|i: int| 0 <= i < old(flags)@.len() && i != idx as int ==>
            (#[trigger] final(flags)@[i] & 0xffffu64) == (old(flags)@[i] & 0xffffu64),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            let nb = crate::specs::ht_neighbors(old(mq).ghost_plane@, x as u16, y as u16, false);
            nb.is_ok()
                && crate::specs::part1_legacy_sign_mark_stat(pre_frame, x as u16, y as u16, nb.get_Ok_0())
                    == (Ok::<(), crate::DecodeError>(()), post_frame)
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 16u64
                && final(mq).ghost_stats@ == (Tier1PassStatistics {
                    coding_symbols: (old(mq).ghost_stats@.coding_symbols + 1u32) as u32,
                    newly_significant: (old(mq).ghost_stats@.newly_significant + 1u32) as u32,
                    ..old(mq).ghost_stats@
                })
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn decode_sign_and_mark_first_noncausal(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    fw: usize,
    idx: usize,
    r: usize,
    x: usize,
    y: usize,
    w: usize,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, y / 4);
        assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
        let _cur = mq.ghost_plane@.coefficients[(y * w + x) as int];
        assert(!_cur.significant);
    }
    if idx < fw + 1 || idx + fw + 1 >= flags.len() || y * w + x >= mag.len() {
        return;
    }
    let f = flags[idx];
    let w_f = flags[idx - 1];
    let s_w = (w_f >> r) & 1;
    let n_w = (w_f >> (12 + r)) & 1;
    let (s_n, n_n) = if r > 0 {
        ((f >> (r - 1)) & 1, (f >> (11 + r)) & 1)
    } else {
        let up_f = flags[idx - fw];
        ((up_f >> 3) & 1, (up_f >> 15) & 1)
    };
    let sbits = (n_n | (n_w << 1) | (s_n << 4) | (s_w << 5)) as usize;
    #[cfg(verus_keep_ghost)]
    proof! {
        let ru: u64 = r as u64;
        let fn_w = flags@[(idx - fw) as int];
        assert(s_w <= 1u64 && n_w <= 1u64) by (bit_vector)
            requires s_w == ((w_f >> ru) & 1u64), n_w == ((w_f >> (12u64 + ru)) & 1u64);
        if r > 0 {
            let rm1: u64 = (r - 1) as u64;
            let rp11: u64 = (11 + r) as u64;
            assert(s_n <= 1u64 && n_n <= 1u64) by (bit_vector)
                requires s_n == ((f >> rm1) & 1u64), n_n == ((f >> rp11) & 1u64);
        } else {
            assert(s_n <= 1u64 && n_n <= 1u64) by (bit_vector)
                requires s_n == ((fn_w >> 3u64) & 1u64), n_n == ((fn_w >> 15u64) & 1u64);
        }
        fast_sign_idx_combine(s_n, n_n, s_w, n_w, 0u64, 0u64, 0u64, 0u64);
        assert((n_n | (n_w << 1u64) | (s_n << 4u64) | (s_w << 5u64))
            == (n_n | (n_w << 1u64) | (0u64 << 2u64) | (0u64 << 3u64)
                | (s_n << 4u64) | (s_w << 5u64) | (0u64 << 6u64) | (0u64 << 7u64))) by (bit_vector);
        assert(sbits < 256);
    }
    let entry = SIGN_TABLE[sbits];
    let cx = usize::from(entry >> 1);
    let pred_neg = (entry & 1) != 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost pre_plane = mq.ghost_plane@;
        let ghost pre_mq = mq.ghost_mq@;
        let ghost pre_stats = mq.ghost_stats@;
        let ghost pre_ov = mq.ov_mask;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        fast_pass0_es_zero(w, h, flags@, mag@, pre_plane, x, y);
        crate::specs::fast_sign_bits_match_ht_neighbors(w, h, flags@, mag@, pre_plane, x, y / 4, r, false);
        let summary = crate::specs::ht_neighbors(pre_plane, x as u16, y as u16, false).get_Ok_0();
        fast_sign_table_lookup(
            sbits as u8,
            summary,
            s_n as u8, n_n as u8, s_w as u8, n_w as u8, 0u8, 0u8, 0u8, 0u8,
        );
        assert(cx < 18usize);
    }
    let bit = mq.decode_branchless(cx);
    let neg = bit != pred_neg;
    mark_sig_packed(
        flags,
        mag,
        fw,
        idx,
        r,
        x,
        y,
        w,
        neg,
        oneplushalf,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(h)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(mq.ghost_bp@.bitplane)),
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(pre_plane)),
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        let marked = crate::specs::part1_legacy_mark(pre_plane, x as u16, y as u16, mq.ghost_bp@.bitplane, neg);
        mq.ghost_plane@ = marked.1;
        fast_pass0_mark_preserves_future(w, h, pre_plane, x, y, mq.ghost_bp@.bitplane, neg);
        if mq.ov_mask == 0u32 {
            assert(pre_ov == 0u32);
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: pre_plane,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(pre_mq),
                statistics: pre_stats,
            };
            let summary = crate::specs::ht_neighbors(pre_plane, x as u16, y as u16, false).get_Ok_0();
            fast_sign_mark_stat_step(pre_frame, mq.ghost_mq@, marked.1, x as u16, y as u16, summary, bit);
            mq.ghost_stats@ = Tier1PassStatistics {
                coding_symbols: (pre_stats.coding_symbols + 1u32) as u32,
                newly_significant: (pre_stats.newly_significant + 1u32) as u32,
                ..pre_stats
            };
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub(crate) open spec fn fast_stats_bounded(stats: Tier1PassStatistics, scanned: nat) -> bool {
    stats.coefficients_scanned as nat == scanned
        && stats.coding_symbols as nat <= 4 * scanned
        && stats.newly_significant as nat <= scanned
        && stats.refined_coefficients as nat <= scanned
        && stats.run_mode_columns as nat <= scanned
}

#[verifier::spinoff_prover]
proof fn fast_sig_cell_step(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    flags_after: Seq<u64>,
    mag_before: Seq<u32>,
    mag_after: Seq<u32>,
    frame_before: crate::specs::Part1LegacyFrame,
    frame_after: crate::specs::Part1LegacyFrame,
    x: usize,
    y: usize,
    orientation: SubbandOrientation,
    causal: bool,
    active: bool,
    decoded_bit: bool,
    mid_mq: crate::specs::Part1MqState,
)
    requires
        frame_before.symbols is Mq,
        frame_after.symbols is Mq,
        crate::specs::fast_flags_match_plane(w, h, flags_before, mag_before, frame_before.plane),
        crate::specs::fast_vis_match_state(w, h, flags_before, frame_before.plane, frame_before.state),
        x < w,
        y < h,
        (frame_before.statistics.coefficients_scanned as nat + 1nat) <= u32::MAX,
        (frame_before.statistics.coding_symbols as nat + 2nat) <= u32::MAX,
        (frame_before.statistics.newly_significant as nat + 1nat) <= u32::MAX,
        !active ==> (
            flags_after == flags_before
            && mag_after == mag_before
            && frame_after == crate::specs::Part1LegacyFrame {
                statistics: Tier1PassStatistics {
                    coefficients_scanned: (frame_before.statistics.coefficients_scanned + 1u32) as u32,
                    ..frame_before.statistics
                },
                ..frame_before
            }
            && ({
                let f = flags_before[crate::specs::fast_flag_idx((w + 2) as int, x as int, (y / 4) as int)];
                let r = y % 4;
                let cm: u8 = if causal && r == 3 { 0x1fu8 } else { 0xffu8 };
                crate::specs::fast_sig_bit(f, r as int) || (crate::specs::fast_zc_mask(f, r as int) & cm) == 0u8
            })
        ),
        active ==> ({
            let f = flags_before[crate::specs::fast_flag_idx((w + 2) as int, x as int, (y / 4) as int)];
            let r = y % 4;
            let cm: u8 = if causal && r == 3 { 0x1fu8 } else { 0xffu8 };
            let zc = crate::specs::fast_zc_mask(f, r as int) & cm;
            let lut = match orientation {
                SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                SubbandOrientation::Hl => ZERO_HL@,
                SubbandOrientation::Hh => ZERO_HH@,
            };
            let cx = lut[zc as int] as usize;
            let vis_state = crate::specs::Part1LegacyBitplane {
                significance_visited: frame_before.state.significance_visited.update((y * w + x) as int, true),
                ..frame_before.state
            };
            let counted_stats = Tier1PassStatistics {
                coefficients_scanned: (frame_before.statistics.coefficients_scanned + 1u32) as u32,
                coding_symbols: (frame_before.statistics.coding_symbols + 1u32) as u32,
                ..frame_before.statistics
            };
            let mid_frame = crate::specs::Part1LegacyFrame {
                plane: frame_before.plane,
                state: vis_state,
                symbols: crate::specs::Part1LegacySymbols::Mq(mid_mq),
                statistics: counted_stats,
            };
            let nb = crate::specs::ht_neighbors(frame_before.plane, x as u16, y as u16, causal);
            !crate::specs::fast_sig_bit(f, r as int)
                && zc != 0u8
                && crate::specs::part1_mq_decode(frame_before.symbols->Mq_0, cx)
                    == (Ok::<bool, crate::DecodeError>(decoded_bit), mid_mq)
                && if !decoded_bit {
                    frame_after == mid_frame
                } else {
                    nb.is_ok()
                        && crate::specs::part1_legacy_sign_mark_stat(mid_frame, x as u16, y as u16, nb.get_Ok_0())
                            == (Ok::<(), crate::DecodeError>(()), frame_after)
                }
        }),
    ensures
        crate::specs::part1_legacy_cell(frame_before, x as u16, y as u16, orientation, causal, 0u8)
            == (Ok::<(), crate::DecodeError>(()), frame_after),
{
    assert(y < 4096 && x < 4096);
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let _c = frame_before.plane.coefficients[(y * w + x) as int];
    assert(crate::specs::tier1_raw_plane_index(frame_before.plane, x as u16, y as u16) == Ok((y * w + x) as usize));
    crate::specs::fast_zc_matches_ht_neighbors(w, h, flags_before, mag_before, frame_before.plane, x, y, causal);
    let f = flags_before[crate::specs::fast_flag_idx((w + 2) as int, x as int, (y / 4) as int)];
    let r = y % 4;
    let cm: u8 = if causal && r == 3 { 0x1fu8 } else { 0xffu8 };
    let zc = crate::specs::fast_zc_mask(f, r as int) & cm;
    if active {
        fast_zero_lut_matches(orientation, zc);
    }
    reveal(crate::specs::part1_legacy_symbol);
    reveal(crate::specs::part1_legacy_sig_cell);
}

#[verifier::spinoff_prover]
proof fn fast_mag_cell_step(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    mag_before: Seq<u32>,
    frame_before: crate::specs::Part1LegacyFrame,
    post_mq: crate::specs::Part1MqState,
    x: usize,
    y: usize,
    causal: bool,
    active: bool,
    cx: usize,
    bit: bool,
)
    requires
        frame_before.symbols is Mq,
        crate::specs::fast_flags_match_plane(w, h, flags_before, mag_before, frame_before.plane),
        crate::specs::fast_vis_match_state(w, h, flags_before, frame_before.plane, frame_before.state),
        x < w,
        y < h,
        frame_before.state.bitplane < 31u16,
        (frame_before.statistics.coefficients_scanned as nat + 1nat) <= u32::MAX,
        (frame_before.statistics.coding_symbols as nat + 1nat) <= u32::MAX,
        (frame_before.statistics.refined_coefficients as nat + 1nat) <= u32::MAX,
        ({
            let f = flags_before[crate::specs::fast_flag_idx((w + 2) as int, x as int, (y / 4) as int)];
            let r = y % 4;
            let todo_bit = crate::specs::fast_sig_bit(f, r as int) && !crate::specs::fast_vis_bit(f, r as int);
            active == todo_bit
        }),
        active ==> ({
            let f = flags_before[crate::specs::fast_flag_idx((w + 2) as int, x as int, (y / 4) as int)];
            let r = y % 4;
            let cm: u8 = if causal && r == 3 { 0x1fu8 } else { 0xffu8 };
            let zc = crate::specs::fast_zc_mask(f, r as int) & cm;
            cx == (if crate::specs::fast_ref_bit(f, r as int) { 16usize } else if zc != 0u8 { 15usize } else { 14usize })
                && crate::specs::part1_legacy_refine(frame_before.plane, x as u16, y as u16, frame_before.state.bitplane, bit).0.is_ok()
                && crate::specs::part1_mq_decode(frame_before.symbols->Mq_0, cx)
                    == (Ok::<bool, crate::DecodeError>(bit), post_mq)
        }),
    ensures
        !active ==> crate::specs::part1_legacy_cell(
            frame_before, x as u16, y as u16, SubbandOrientation::Ll, causal, 1u8,
        ) == (Ok::<(), crate::DecodeError>(()), crate::specs::Part1LegacyFrame {
            statistics: Tier1PassStatistics {
                coefficients_scanned: (frame_before.statistics.coefficients_scanned + 1u32) as u32,
                ..frame_before.statistics
            },
            ..frame_before
        }),
        active ==> ({
            let refined = crate::specs::part1_legacy_refine(frame_before.plane, x as u16, y as u16, frame_before.state.bitplane, bit);
            refined.0.is_ok()
                && crate::specs::part1_legacy_cell(
                    frame_before, x as u16, y as u16, SubbandOrientation::Ll, causal, 1u8,
                ) == (Ok::<(), crate::DecodeError>(()), crate::specs::Part1LegacyFrame {
                    plane: refined.1,
                    state: frame_before.state,
                    symbols: crate::specs::Part1LegacySymbols::Mq(post_mq),
                    statistics: Tier1PassStatistics {
                        coefficients_scanned: (frame_before.statistics.coefficients_scanned + 1u32) as u32,
                        coding_symbols: (frame_before.statistics.coding_symbols + 1u32) as u32,
                        refined_coefficients: (frame_before.statistics.refined_coefficients + 1u32) as u32,
                        ..frame_before.statistics
                    },
                })
        }),
{
    assert(y < 4096 && x < 4096);
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let _c = frame_before.plane.coefficients[(y * w + x) as int];
    let _v = frame_before.state.significance_visited[(y * w + x) as int];
    assert(crate::specs::tier1_raw_plane_index(frame_before.plane, x as u16, y as u16) == Ok((y * w + x) as usize));
    if active {
        crate::specs::fast_zc_matches_ht_neighbors(w, h, flags_before, mag_before, frame_before.plane, x, y, causal);
        reveal(crate::specs::part1_legacy_refine);
    }
    reveal(crate::specs::part1_legacy_symbol);
    reveal(crate::specs::part1_legacy_mag_cell);
}

#[verifier::spinoff_prover]
proof fn fast_cleanup_cell_step(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    mag_before: Seq<u32>,
    frame_before: crate::specs::Part1LegacyFrame,
    frame_after: crate::specs::Part1LegacyFrame,
    x: usize,
    y: usize,
    orientation: SubbandOrientation,
    causal: bool,
    active: bool,
    decoded_bit: bool,
    mid_mq: crate::specs::Part1MqState,
    with_scan_stat: bool,
)
    requires
        frame_before.symbols is Mq,
        frame_after.symbols is Mq,
        crate::specs::fast_flags_match_plane(w, h, flags_before, mag_before, frame_before.plane),
        crate::specs::fast_vis_match_cleanup(w, h, flags_before, frame_before.state, (y / 4) as int, x as int),
        x < w,
        y < h,
        with_scan_stat ==> (frame_before.statistics.coefficients_scanned as nat + 1nat) <= u32::MAX,
        (frame_before.statistics.coding_symbols as nat + 2nat) <= u32::MAX,
        (frame_before.statistics.newly_significant as nat + 1nat) <= u32::MAX,
        ({
            let f = flags_before[crate::specs::fast_flag_idx((w + 2) as int, x as int, (y / 4) as int)];
            let r = y % 4;
            active == (!crate::specs::fast_sig_bit(f, r as int) && !crate::specs::fast_vis_bit(f, r as int))
        }),
        !active ==> (
            frame_after == crate::specs::Part1LegacyFrame {
                statistics: Tier1PassStatistics {
                    coefficients_scanned: (frame_before.statistics.coefficients_scanned + if with_scan_stat { 1u32 } else { 0u32 }) as u32,
                    ..frame_before.statistics
                },
                ..frame_before
            }
        ),
        active ==> ({
            let f = flags_before[crate::specs::fast_flag_idx((w + 2) as int, x as int, (y / 4) as int)];
            let r = y % 4;
            let cm: u8 = if causal && r == 3 { 0x1fu8 } else { 0xffu8 };
            let zc = crate::specs::fast_zc_mask(f, r as int) & cm;
            let lut = match orientation {
                SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                SubbandOrientation::Hl => ZERO_HL@,
                SubbandOrientation::Hh => ZERO_HH@,
            };
            let cx = lut[zc as int] as usize;
            let counted_stats = Tier1PassStatistics {
                coefficients_scanned: (frame_before.statistics.coefficients_scanned + if with_scan_stat { 1u32 } else { 0u32 }) as u32,
                coding_symbols: (frame_before.statistics.coding_symbols + 1u32) as u32,
                ..frame_before.statistics
            };
            let mid_frame = crate::specs::Part1LegacyFrame {
                plane: frame_before.plane,
                state: frame_before.state,
                symbols: crate::specs::Part1LegacySymbols::Mq(mid_mq),
                statistics: counted_stats,
            };
            let nb = crate::specs::ht_neighbors(frame_before.plane, x as u16, y as u16, causal);
            crate::specs::part1_mq_decode(frame_before.symbols->Mq_0, cx)
                == (Ok::<bool, crate::DecodeError>(decoded_bit), mid_mq)
                && if !decoded_bit {
                    frame_after == mid_frame
                } else {
                    nb.is_ok()
                        && crate::specs::part1_legacy_sign_mark_stat(mid_frame, x as u16, y as u16, nb.get_Ok_0())
                            == (Ok::<(), crate::DecodeError>(()), frame_after)
                }
        }),
    ensures
        with_scan_stat ==> crate::specs::part1_legacy_cell(
            frame_before, x as u16, y as u16, orientation, causal, 2u8,
        ) == (Ok::<(), crate::DecodeError>(()), frame_after),
        !with_scan_stat ==> crate::specs::part1_legacy_cleanup_cell(
            frame_before, x as u16, y as u16, orientation, causal,
        ) == (Ok::<(), crate::DecodeError>(()), frame_after),
{
    assert(y < 4096 && x < 4096);
    assert(y * w + x < w * h) by (nonlinear_arith) requires x < w, y < h;
    let _c = frame_before.plane.coefficients[(y * w + x) as int];
    let _v = frame_before.state.significance_visited[(y * w + x) as int];
    assert(crate::specs::tier1_raw_plane_index(frame_before.plane, x as u16, y as u16) == Ok((y * w + x) as usize));
    if active {
        crate::specs::fast_zc_matches_ht_neighbors(w, h, flags_before, mag_before, frame_before.plane, x, y, causal);
        let f = flags_before[crate::specs::fast_flag_idx((w + 2) as int, x as int, (y / 4) as int)];
        let r = y % 4;
        let cm: u8 = if causal && r == 3 { 0x1fu8 } else { 0xffu8 };
        let zc = crate::specs::fast_zc_mask(f, r as int) & cm;
        fast_zero_lut_matches(orientation, zc);
    }
    reveal(crate::specs::part1_legacy_symbol);
    reveal(crate::specs::part1_legacy_cleanup_cell);
}

#[verifier::spinoff_prover]
proof fn fast_cleanup_run_col_step(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    mag_before: Seq<u32>,
    frame_before: crate::specs::Part1LegacyFrame,
    mq_after_run: crate::specs::Part1MqState,
    x: usize,
    s: usize,
    orientation: SubbandOrientation,
    causal: bool,
    interrupted: bool,
)
    requires
        frame_before.symbols is Mq,
        crate::specs::fast_flags_match_plane(w, h, flags_before, mag_before, frame_before.plane),
        crate::specs::fast_vis_match_cleanup(w, h, flags_before, frame_before.state, s as int, x as int),
        x < w,
        4 * s + 4 <= h,
        (frame_before.statistics.coefficients_scanned as nat + 4nat) <= u32::MAX,
        (frame_before.statistics.run_mode_columns as nat + 1nat) <= u32::MAX,
        (frame_before.statistics.coding_symbols as nat + 1nat) <= u32::MAX,
        ({
            let f = flags_before[crate::specs::fast_flag_idx((w + 2) as int, x as int, s as int)];
            if causal { (f & 0x0000_1fff_ffff_ffffu64) == 0u64 } else { f == 0u64 }
        }),
        crate::specs::part1_mq_decode(frame_before.symbols->Mq_0, 17usize)
            == (Ok::<bool, crate::DecodeError>(interrupted), mq_after_run),
    ensures
        ({
            let after_run = crate::specs::Part1LegacyFrame {
                plane: frame_before.plane,
                state: frame_before.state,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq_after_run),
                statistics: Tier1PassStatistics {
                    coefficients_scanned: (frame_before.statistics.coefficients_scanned + 4u32) as u32,
                    coding_symbols: (frame_before.statistics.coding_symbols + 1u32) as u32,
                    run_mode_columns: (frame_before.statistics.run_mode_columns + 1u32) as u32,
                    ..frame_before.statistics
                },
            };
            crate::specs::part1_legacy_cleanup_column(frame_before, x as u16, (4 * s) as u16, 4u16, orientation, causal)
                == if interrupted {
                    crate::specs::part1_legacy_cleanup_interrupt(after_run, x as u16, (4 * s) as u16, orientation, causal)
                } else {
                    (Ok::<(), crate::DecodeError>(()), after_run)
                }
        }),
{
    crate::specs::fast_cleanup_run_check_equiv(w, h, flags_before, mag_before, frame_before.plane, frame_before.state, x, s, causal);
    reveal(crate::specs::part1_legacy_symbol);
    reveal(crate::specs::part1_legacy_cleanup_column);
}

#[verifier::spinoff_prover]
proof fn fast_cleanup_interrupt_prefix(
    frame_after_run: crate::specs::Part1LegacyFrame,
    mq_after_hi: crate::specs::Part1MqState,
    mq_after_lo: crate::specs::Part1MqState,
    frame_after_sign: crate::specs::Part1LegacyFrame,
    x: usize,
    s: usize,
    orientation: SubbandOrientation,
    causal: bool,
    hi: bool,
    lo: bool,
)
    requires
        frame_after_run.symbols is Mq,
        x < 4096 && 4 * s + 4 <= 4096,
        (frame_after_run.statistics.coding_symbols as nat + 3nat) <= u32::MAX,
        crate::specs::part1_mq_decode(frame_after_run.symbols->Mq_0, 18usize)
            == (Ok::<bool, crate::DecodeError>(hi), mq_after_hi),
        crate::specs::part1_mq_decode(mq_after_hi, 18usize)
            == (Ok::<bool, crate::DecodeError>(lo), mq_after_lo),
        ({
            let r0: nat = (if hi { 2nat } else { 0nat }) + (if lo { 1nat } else { 0nat });
            let pre_sign = crate::specs::Part1LegacyFrame {
                plane: frame_after_run.plane,
                state: frame_after_run.state,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq_after_lo),
                statistics: Tier1PassStatistics {
                    coding_symbols: (frame_after_run.statistics.coding_symbols + 2u32) as u32,
                    ..frame_after_run.statistics
                },
            };
            let nb = crate::specs::ht_neighbors(frame_after_run.plane, x as u16, (4 * s + r0) as u16, causal);
            nb.is_ok()
                && crate::specs::part1_legacy_sign_mark_stat(pre_sign, x as u16, (4 * s + r0) as u16, nb.get_Ok_0())
                    == (Ok::<(), crate::DecodeError>(()), frame_after_sign)
        }),
    ensures
        ({
            let r0: nat = (if hi { 2nat } else { 0nat }) + (if lo { 1nat } else { 0nat });
            crate::specs::part1_legacy_cleanup_interrupt(frame_after_run, x as u16, (4 * s) as u16, orientation, causal)
                == crate::specs::part1_legacy_cleanup_rows(frame_after_sign, x as u16, (4 * s) as u16, r0 + 1, 4, orientation, causal)
        }),
{
    reveal(crate::specs::part1_legacy_symbol);
    reveal(crate::specs::part1_legacy_cleanup_interrupt);
}

#[verifier::spinoff_prover]
proof fn fast_vis_all_zero_to_cleanup(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    state: crate::specs::Part1LegacyBitplane,
    cur_s: int,
    cur_x: int,
)
    requires
        crate::specs::fast_vis_all_zero(w, h, flags),
        state.width == w as u16,
        state.height == h as u16,
        state.significant_before.len() == w * h,
        state.significance_visited.len() == w * h,
        forall|i: int| 0 <= i < (w * h) as int ==> !state.significance_visited[i],
    ensures
        crate::specs::fast_vis_match_cleanup(w, h, flags, state, cur_s, cur_x),
{
    let fw = w + 2;
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        !crate::specs::fast_vis_bit(f, tr)
            && crate::specs::fast_vis_bit(f, tr) == #[trigger] state.significance_visited[ty * (w as int) + tx]
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        assert(ty * (w as int) + tx < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h;
        let _f = flags[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        assert((_f & 0xf0u64) == 0u64);
        let tru: u64 = tr as u64;
        assert((_f & (1u64 << (4u64 + tru))) == 0u64) by (bit_vector)
            requires tru < 4u64, (_f & 0xf0u64) == 0u64;
    }
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies
        !#[trigger] crate::specs::fast_vis_bit(flags[crate::specs::fast_flag_idx(fw as int, tx, ty / 4)], ty % 4) by {
        let _v = state.significance_visited[ty * (w as int) + tx];
    }
}

#[verifier::spinoff_prover]
proof fn fast_vis_state_to_cleanup(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    plane: crate::specs::Tier1RawPlane,
    state: crate::specs::Part1LegacyBitplane,
)
    requires
        crate::specs::fast_vis_match_state(w, h, flags, plane, state),
    ensures
        crate::specs::fast_vis_match_cleanup(w, h, flags, state, 0, 0),
{
    let fw = w + 2;
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        crate::specs::fast_vis_bit(f, tr) == #[trigger] state.significance_visited[ty * (w as int) + tx]
    } by {
        let _v = state.significance_visited[ty * (w as int) + tx];
    }
}

#[verifier::spinoff_prover]
proof fn fast_cleanup_vis_done_to_zero(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: crate::specs::Tier1RawPlane,
    state: crate::specs::Part1LegacyBitplane,
)
    requires
        crate::specs::fast_flags_match_plane(w, h, flags, mag, plane),
        crate::specs::fast_vis_match_cleanup(w, h, flags, state, ((h + 3) / 4) as int, 0),
    ensures
        crate::specs::fast_vis_all_zero(w, h, flags),
{
    #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
    let fw = w + 2;
    assert forall|tx: int, ts: int| 0 <= tx < w && 0 <= ts < sh implies
        (#[trigger] flags[crate::specs::fast_flag_idx(fw as int, tx, ts)] & 0xf0u64) == 0u64 by {
        let f = flags[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        assert forall|r: int| 0 <= r < 4 implies !crate::specs::fast_vis_bit(f, r) by {
            let ty = 4 * ts + r;
            if ty < h {
                assert(ty / 4 == ts && ty % 4 == r);
                let _v = state.significance_visited[ty * (w as int) + tx];
            } else {
                assert(!crate::specs::fast_vis_bit(f, r));
            }
        }
        assert(!crate::specs::fast_vis_bit(f, 0) && !crate::specs::fast_vis_bit(f, 1)
            && !crate::specs::fast_vis_bit(f, 2) && !crate::specs::fast_vis_bit(f, 3));
        assert((f & 0xf0u64) == 0u64) by (bit_vector)
            requires
                (f & (1u64 << 4u64)) == 0u64,
                (f & (1u64 << 5u64)) == 0u64,
                (f & (1u64 << 6u64)) == 0u64,
                (f & (1u64 << 7u64)) == 0u64;
    }
}

#[verifier::spinoff_prover]
proof fn fast_vis_all_zero_to_sigprop_state(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: crate::specs::Tier1RawPlane,
    bp: u16,
)
    requires
        crate::specs::fast_flags_match_plane(w, h, flags, mag, plane),
        crate::specs::fast_vis_all_zero(w, h, flags),
        bp < 31u16,
    ensures
        ({
            let init = crate::specs::part1_legacy_bitplane_initial(plane, bp);
            init.is_ok() && crate::specs::fast_vis_match_state(w, h, flags, plane, init.get_Ok_0())
        }),
{
    let fw = w + 2;
    let init = crate::specs::part1_legacy_bitplane_initial(plane, bp);
    assert(init.is_ok());
    let st = init.get_Ok_0();
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        crate::specs::fast_vis_bit(f, tr) == #[trigger] st.significance_visited[ty * (w as int) + tx]
            && st.significant_before[ty * (w as int) + tx] == (crate::specs::fast_sig_bit(f, tr) && !crate::specs::fast_vis_bit(f, tr))
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        assert(ty * (w as int) + tx < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h;
        let _c = plane.coefficients[ty * (w as int) + tx];
        let _f = flags[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        let tru: u64 = tr as u64;
        assert((_f & (1u64 << (4u64 + tru))) == 0u64) by (bit_vector)
            requires tru < 4u64, (_f & 0xf0u64) == 0u64;
    }
}

#[verifier::spinoff_prover]
proof fn fast_mark_preserves_vis_state(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    flags_after: Seq<u64>,
    mag_before: Seq<u32>,
    mag_after: Seq<u32>,
    plane_before: crate::specs::Tier1RawPlane,
    plane_after: crate::specs::Tier1RawPlane,
    state: crate::specs::Part1LegacyBitplane,
    x: usize,
    y: usize,
    bp: u16,
    neg: bool,
)
    requires
        crate::specs::fast_flags_match_plane(w, h, flags_before, mag_before, plane_before),
        crate::specs::fast_flags_match_plane(w, h, flags_after, mag_after, plane_after),
        crate::specs::fast_vis_match_state(w, h, flags_before, plane_before, state),
        x < w && y < h,
        flags_after.len() == flags_before.len(),
        crate::specs::part1_legacy_mark(plane_before, x as u16, y as u16, bp, neg) == (Ok::<(), crate::DecodeError>(()), plane_after),
        state.significance_visited[(y * w + x) as int],
        forall|i: int| 0 <= i < flags_before.len() ==>
            (#[trigger] flags_after[i] & 0xf0u64) == (flags_before[i] & 0xf0u64),
    ensures
        crate::specs::fast_vis_match_state(w, h, flags_after, plane_after, state),
{
    let fw = w + 2;
    reveal(crate::specs::part1_legacy_mark);
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags_after[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        crate::specs::fast_vis_bit(f, tr) == #[trigger] state.significance_visited[ty * (w as int) + tx]
            && state.significant_before[ty * (w as int) + tx] == (crate::specs::fast_sig_bit(f, tr) && !crate::specs::fast_vis_bit(f, tr))
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        crate::specs::fast_idx_bounds(w, h, tx as usize, ts as usize);
        let tidx = crate::specs::fast_flag_idx(fw as int, tx, ts);
        let ci = ty * (w as int) + tx;
        assert(ci < w * h) by (nonlinear_arith) requires ci == ty * (w as int) + tx, 0 <= tx < w, 0 <= ty < h;
        let _v = state.significance_visited[ci];
        let _cb = plane_before.coefficients[ci];
        let _ca = plane_after.coefficients[ci];
        let fb = flags_before[tidx];
        let fa = flags_after[tidx];
        let tru: u64 = tr as u64;
        assert(((fa & (1u64 << (4u64 + tru))) != 0u64) == ((fb & (1u64 << (4u64 + tru))) != 0u64)) by (bit_vector)
            requires tru < 4u64, (fa & 0xf0u64) == (fb & 0xf0u64);
        if ci == (y * w + x) as int {
            assert(crate::specs::fast_vis_bit(fa, tr));
        } else {
            assert(_ca == _cb);
            assert(crate::specs::fast_sig_bit(fa, tr) == crate::specs::fast_sig_bit(fb, tr));
        }
    }
}

#[verifier::spinoff_prover]
proof fn fast_mark_preserves_vis_cleanup(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    flags_after: Seq<u64>,
    state: crate::specs::Part1LegacyBitplane,
    cur_s: int,
    cur_x: int,
)
    requires
        crate::specs::fast_vis_match_cleanup(w, h, flags_before, state, cur_s, cur_x),
        w > 0 && w <= 4096 && h > 0 && h <= 4096 && w * h <= 4096,
        flags_after.len() == flags_before.len(),
        flags_before.len() >= (w + 2) * ((h + 3) / 4 + 2),
        forall|i: int| 0 <= i < flags_before.len() ==>
            (#[trigger] flags_after[i] & 0xf0u64) == (flags_before[i] & 0xf0u64),
    ensures
        crate::specs::fast_vis_match_cleanup(w, h, flags_after, state, cur_s, cur_x),
{
    let fw = w + 2;
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags_after[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        let _v = #[trigger] state.significance_visited[ty * (w as int) + tx];
        if ts < cur_s || (ts == cur_s && tx < cur_x) {
            !crate::specs::fast_vis_bit(f, tr)
        } else {
            crate::specs::fast_vis_bit(f, tr) == state.significance_visited[ty * (w as int) + tx]
        }
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        crate::specs::fast_idx_bounds(w, h, tx as usize, ts as usize);
        let tidx = crate::specs::fast_flag_idx(fw as int, tx, ts);
        let _v = state.significance_visited[ty * (w as int) + tx];
        let fb = flags_before[tidx];
        let fa = flags_after[tidx];
        let tru: u64 = tr as u64;
        assert(((fa & (1u64 << (4u64 + tru))) != 0u64) == ((fb & (1u64 << (4u64 + tru))) != 0u64)) by (bit_vector)
            requires tru < 4u64, (fa & 0xf0u64) == (fb & 0xf0u64);
    }
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies
        (ty / 4 < cur_s || (ty / 4 == cur_s && tx < cur_x)) ==>
            !#[trigger] crate::specs::fast_vis_bit(flags_after[crate::specs::fast_flag_idx(fw as int, tx, ty / 4)], ty % 4) by {
        let _v = state.significance_visited[ty * (w as int) + tx];
    }
}

#[verifier::spinoff_prover]
proof fn fast_mark_preserves_vis_all_zero(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    flags_after: Seq<u64>,
)
    requires
        crate::specs::fast_vis_all_zero(w, h, flags_before),
        w > 0 && w <= 4096 && h > 0 && h <= 4096 && w * h <= 4096,
        flags_after.len() == flags_before.len(),
        flags_before.len() >= (w + 2) * ((h + 3) / 4 + 2),
        forall|i: int| 0 <= i < flags_before.len() ==>
            (#[trigger] flags_after[i] & 0xf0u64) == (flags_before[i] & 0xf0u64),
    ensures
        crate::specs::fast_vis_all_zero(w, h, flags_after),
{
    let fw = w + 2;
    #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
    assert forall|tx: int, ts: int| 0 <= tx < w && 0 <= ts < sh implies
        (#[trigger] flags_after[crate::specs::fast_flag_idx(fw as int, tx, ts)] & 0xf0u64) == 0u64 by {
        crate::specs::fast_idx_bounds(w, h, tx as usize, ts as usize);
        let tidx = crate::specs::fast_flag_idx(fw as int, tx, ts);
        let _fb = flags_before[tidx];
    }
}

#[verifier::spinoff_prover]
proof fn fast_cleanup_vis_next_stripe(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    state: crate::specs::Part1LegacyBitplane,
    s: usize,
)
    requires
        crate::specs::fast_vis_match_cleanup(w, h, flags, state, s as int, w as int),
    ensures
        crate::specs::fast_vis_match_cleanup(w, h, flags, state, (s + 1) as int, 0),
{
    let fw = w + 2;
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        let _v = #[trigger] state.significance_visited[ty * (w as int) + tx];
        if ts < (s + 1) as int || (ts == (s + 1) as int && tx < 0) {
            !crate::specs::fast_vis_bit(f, tr)
        } else {
            crate::specs::fast_vis_bit(f, tr) == state.significance_visited[ty * (w as int) + tx]
        }
    } by {
        let _v = state.significance_visited[ty * (w as int) + tx];
    }
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies
        (ty / 4 < (s + 1) as int || (ty / 4 == (s + 1) as int && tx < 0)) ==>
            !#[trigger] crate::specs::fast_vis_bit(flags[crate::specs::fast_flag_idx(fw as int, tx, ty / 4)], ty % 4) by {
        let _v = state.significance_visited[ty * (w as int) + tx];
    }
}

#[verifier::spinoff_prover]
proof fn fast_cleanup_run_rem_insig(
    w: usize,
    h: usize,
    flags_after: Seq<u64>,
    mag_after: Seq<u32>,
    plane_before: crate::specs::Tier1RawPlane,
    plane_after: crate::specs::Tier1RawPlane,
    x: usize,
    s: usize,
    r: usize,
    bp: u16,
    neg: bool,
)
    requires
        crate::specs::fast_flags_match_plane(w, h, flags_after, mag_after, plane_after),
        x < w && 4 * s + 4 <= h && r < 4,
        plane_before.width == w as u16 && plane_before.height == h as u16 && plane_before.coefficients.len() == w * h,
        crate::specs::part1_legacy_mark(plane_before, x as u16, (4 * s + r) as u16, bp, neg)
            == (Ok::<(), crate::DecodeError>(()), plane_after),
        r < 1 ==> !plane_before.coefficients[(4 * s + 1) * w + x].significant,
        r < 2 ==> !plane_before.coefficients[(4 * s + 2) * w + x].significant,
        r < 3 ==> !plane_before.coefficients[(4 * s + 3) * w + x].significant,
    ensures
        ({
            let f = flags_after[((s + 1) * (w + 2) + (x + 1)) as int];
            (r < 1 ==> (!crate::specs::fast_sig_bit(f, 1) && !plane_after.coefficients[(4 * s + 1) * w + x].significant))
                && (r < 2 ==> (!crate::specs::fast_sig_bit(f, 2) && !plane_after.coefficients[(4 * s + 2) * w + x].significant))
                && (r < 3 ==> (!crate::specs::fast_sig_bit(f, 3) && !plane_after.coefficients[(4 * s + 3) * w + x].significant))
        }),
{
    reveal(crate::specs::part1_legacy_mark);
    if r < 1 {
        assert((4 * s + 1) * w + x < w * h) by (nonlinear_arith) requires x < w, 4 * s + 4 <= h;
        if (4 * s + 1) * w + x == (4 * s + r) * w + x {
            crate::specs::compact_coordinate_injective(w, x as int, (4 * s + 1) as int, x as int, (4 * s + r) as int);
        }
        let _c = plane_after.coefficients[(4 * s + 1) * w + x];
    }
    if r < 2 {
        assert((4 * s + 2) * w + x < w * h) by (nonlinear_arith) requires x < w, 4 * s + 4 <= h;
        if (4 * s + 2) * w + x == (4 * s + r) * w + x {
            crate::specs::compact_coordinate_injective(w, x as int, (4 * s + 2) as int, x as int, (4 * s + r) as int);
        }
        let _c = plane_after.coefficients[(4 * s + 2) * w + x];
    }
    if r < 3 {
        assert((4 * s + 3) * w + x < w * h) by (nonlinear_arith) requires x < w, 4 * s + 4 <= h;
        if (4 * s + 3) * w + x == (4 * s + r) * w + x {
            crate::specs::compact_coordinate_injective(w, x as int, (4 * s + 3) as int, x as int, (4 * s + r) as int);
        }
        let _c = plane_after.coefficients[(4 * s + 3) * w + x];
    }
}

#[verifier::spinoff_prover]
proof fn fast_cleanup_run_f0_insig(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    mag: Seq<u32>,
    plane: crate::specs::Tier1RawPlane,
    x: usize,
    s: usize,
    causal: bool,
)
    requires
        crate::specs::fast_flags_match_plane(w, h, flags, mag, plane),
        x < w && 4 * s + 4 <= h,
        ({
            let f0 = flags[((s + 1) * (w + 2) + (x + 1)) as int];
            if causal { (f0 & 0x0000_1fff_ffff_ffffu64) == 0u64 } else { f0 == 0u64 }
        }),
    ensures
        (flags[((s + 1) * (w + 2) + (x + 1)) as int] & 0xf0u64) == 0u64,
        !plane.coefficients[(4 * s + 0) * w + x].significant,
        !plane.coefficients[(4 * s + 1) * w + x].significant,
        !plane.coefficients[(4 * s + 2) * w + x].significant,
        !plane.coefficients[(4 * s + 3) * w + x].significant,
{
    let fw = w + 2;
    let idx = (s + 1) * fw + (x + 1);
    crate::specs::fast_idx_bounds(w, h, x, s);
    let f0 = flags[idx as int];
    assert(
        (f0 & 0xf0u64) == 0u64
        && (f0 & (1u64 << 0u64)) == 0u64
        && (f0 & (1u64 << 1u64)) == 0u64
        && (f0 & (1u64 << 2u64)) == 0u64
        && (f0 & (1u64 << 3u64)) == 0u64
    ) by (bit_vector)
        requires if causal { (f0 & 0x0000_1fff_ffff_ffffu64) == 0u64 } else { f0 == 0u64 };
    assert((4 * s + 0) * w + x < w * h && (4 * s + 1) * w + x < w * h
        && (4 * s + 2) * w + x < w * h && (4 * s + 3) * w + x < w * h) by (nonlinear_arith)
        requires x < w, 4 * s + 4 <= h;
    let _c0 = plane.coefficients[(4 * s + 0) * w + x];
    let _c1 = plane.coefficients[(4 * s + 1) * w + x];
    let _c2 = plane.coefficients[(4 * s + 2) * w + x];
    let _c3 = plane.coefficients[(4 * s + 3) * w + x];
}

#[verifier::spinoff_prover]
proof fn fast_magref_preserves_vis_state(
    w: usize,
    h: usize,
    flags_before: Seq<u64>,
    flags_after: Seq<u64>,
    plane_before: crate::specs::Tier1RawPlane,
    plane_after: crate::specs::Tier1RawPlane,
    state: crate::specs::Part1LegacyBitplane,
    x: usize,
    s: usize,
    r: usize,
)
    requires
        crate::specs::fast_vis_match_state(w, h, flags_before, plane_before, state),
        w > 0 && w <= 4096 && h > 0 && h <= 4096 && w * h <= 4096,
        x < w && r < 4 && 4 * s + r < h,
        flags_before.len() >= (w + 2) * ((h + 3) / 4 + 2),
        flags_after == flags_before.update(((s + 1) * (w + 2) + (x + 1)) as int, flags_before[((s + 1) * (w + 2) + (x + 1)) as int] | (1u64 << ((8 + r) as u64))),
        plane_before.coefficients.len() == w * h,
        plane_after.width == plane_before.width,
        plane_after.height == plane_before.height,
        plane_after.coefficients.len() == plane_before.coefficients.len(),
        forall|i: int| 0 <= i < plane_before.coefficients.len() ==>
            (#[trigger] plane_after.coefficients[i]).significant == plane_before.coefficients[i].significant,
    ensures
        crate::specs::fast_vis_match_state(w, h, flags_after, plane_after, state),
{
    let fw = w + 2;
    let idx = (s + 1) * fw + (x + 1);
    crate::specs::fast_idx_bounds(w, h, x, s);
    let fb = flags_before[idx as int];
    let fa = flags_after[idx as int];
    let ru: u64 = r as u64;
    assert((fa & 0xffu64) == (fb & 0xffu64)) by (bit_vector)
        requires ru < 4u64, fa == (fb | (1u64 << (8u64 + ru)));
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let ts = ty / 4;
        let tr = ty % 4;
        let f = flags_after[crate::specs::fast_flag_idx(fw as int, tx, ts)];
        crate::specs::fast_vis_bit(f, tr) == #[trigger] state.significance_visited[ty * (w as int) + tx]
            && state.significant_before[ty * (w as int) + tx] == (plane_after.coefficients[ty * (w as int) + tx].significant && !state.significance_visited[ty * (w as int) + tx])
    } by {
        let ts = ty / 4;
        let tr = ty % 4;
        let tidx = crate::specs::fast_flag_idx(fw as int, tx, ts);
        assert(ty * (w as int) + tx < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h;
        let _v = state.significance_visited[ty * (w as int) + tx];
        let _ca = plane_after.coefficients[ty * (w as int) + tx];
        if tidx == idx as int {
            let tru: u64 = tr as u64;
            assert(((4 + tr) as u64) == 4u64 + tru);
            assert(((fa & (1u64 << (4u64 + tru))) != 0u64) == ((fb & (1u64 << (4u64 + tru))) != 0u64)) by (bit_vector)
                requires tru < 4u64, (fa & 0xffu64) == (fb & 0xffu64);
        } else {
            assert(flags_after[tidx] == flags_before[tidx]);
        }
    }
}

} // verus!

/// Interrupted run-mode prefix for Pass-0 non-causal Cleanup: decodes `r0` and sign+mark.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(20))]
#[cfg_attr(verus_keep_ghost, verus_spec(r0 =>
    requires
        old(mq).mq_ok(),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, old(flags)@),
        fast_pass0_future_insig(w, h, old(mq).ghost_plane@, s as int, x as int, 0),
        x < w && 4 * s + 4 <= h && fw == w + 2 && idx == (s + 1) * fw + (x + 1),
        old(flags)@[idx as int] == 0u64,
        old(mq).ghost_bp@.width == w as u16 && old(mq).ghost_bp@.height == h as u16,
        old(mq).ghost_bp@.significant_before.len() == w * h
            && old(mq).ghost_bp@.significance_visited.len() == w * h,
        forall|i: int| 0 <= i < (w * h) as int ==> !old(mq).ghost_bp@.significance_visited[i],
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 22nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 22nat) < u64::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 3nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 1nat) <= u32::MAX
        ),
    ensures
        r0 < 4,
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, final(flags)@),
        fast_pass0_future_insig(w, h, final(mq).ghost_plane@, s as int, x as int, (r0 + 1) as int),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_cleanup_interrupt(pre_frame, x as u16, (4 * s) as u16, orientation, false)
                == crate::specs::part1_legacy_cleanup_rows(post_frame, x as u16, (4 * s) as u16, (r0 + 1) as nat, 4, orientation, false)
                && final(mq).ghost_stats@.coefficients_scanned == old(mq).ghost_stats@.coefficients_scanned
                && final(mq).ghost_stats@.coding_symbols == (old(mq).ghost_stats@.coding_symbols + 3u32) as u32
                && final(mq).ghost_stats@.newly_significant == (old(mq).ghost_stats@.newly_significant + 1u32) as u32
                && final(mq).ghost_stats@.refined_coefficients == old(mq).ghost_stats@.refined_coefficients
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 22u64
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn cleanup_first_run_prefix(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    fw: usize,
    idx: usize,
    x: usize,
    s: usize,
    w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] orientation: SubbandOrientation,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) -> usize {
    let y0 = 4 * s;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost frame_after_run = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
    }
    let hi = mq.decode_uniform();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mq_after_hi = mq.ghost_mq@;
        let ghost ov_after_hi = mq.ov_mask;
    }
    let lo = mq.decode_uniform();
    let r0 = (if hi { 2_usize } else { 0_usize }) + (if lo { 1_usize } else { 0_usize });
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid_ov = mq.ov_mask;
        let ghost pre_sign_flags = flags@;
        let ghost mq_after_lo = mq.ghost_mq@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            mq.ghost_stats@ = Tier1PassStatistics {
                coding_symbols: (mq.ghost_stats@.coding_symbols + 2u32) as u32,
                ..mq.ghost_stats@
            };
        }
        assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, x as int, r0 as int));
    }
    decode_sign_and_mark_first_noncausal(
        mq,
        flags,
        mag,
        fw,
        idx,
        r0,
        x,
        y0 + r0,
        w,
        oneplushalf,
        #[cfg(verus_keep_ghost)]
        h,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        fast_mark_preserves_vis_all_zero(w, h, pre_sign_flags, flags@);
        if mq.ov_mask == 0u32 {
            assert(mid_ov == 0u32 && ov_after_hi == 0u32);
            let frame_after_sign = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
            fast_cleanup_interrupt_prefix(
                frame_after_run, mq_after_hi, mq_after_lo, frame_after_sign,
                x, s, orientation, false, hi, lo,
            );
        }
    }
    r0
}

/// Single-row helper for the interrupted run-mode tail in Pass-0 non-causal Cleanup.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        r < 4,
        x < w && 4 * s + 4 <= h && fw == w + 2 && idx == (s + 1) * fw + (x + 1),
        zero_lut@ == match orientation {
            SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
            SubbandOrientation::Hl => ZERO_HL@,
            SubbandOrientation::Hh => ZERO_HH@,
        },
        old(mq).mq_ok(),
        old(mq).ghost_bp@.width == w as u16 && old(mq).ghost_bp@.height == h as u16,
        old(mq).ghost_bp@.significant_before.len() == w * h
            && old(mq).ghost_bp@.significance_visited.len() == w * h,
        forall|i: int| 0 <= i < (w * h) as int ==> !old(mq).ghost_bp@.significance_visited[i],
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, old(flags)@),
        fast_pass0_future_insig(w, h, old(mq).ghost_plane@, s as int, x as int, r as int),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 32nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 32nat) < u64::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 2nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 1nat) <= u32::MAX
        ),
    ensures
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, final(flags)@),
        fast_pass0_future_insig(w, h, final(mq).ghost_plane@, s as int, x as int, (r + 1) as int),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_cleanup_rows(pre_frame, x as u16, (4 * s) as u16, r as nat, 4, orientation, false)
                == crate::specs::part1_legacy_cleanup_rows(post_frame, x as u16, (4 * s) as u16, (r + 1) as nat, 4, orientation, false)
                && final(mq).ghost_stats@.coefficients_scanned == old(mq).ghost_stats@.coefficients_scanned
                && final(mq).ghost_stats@.coding_symbols as nat <= old(mq).ghost_stats@.coding_symbols as nat + 2nat
                && final(mq).ghost_stats@.newly_significant as nat <= old(mq).ghost_stats@.newly_significant as nat + 1nat
                && final(mq).ghost_stats@.refined_coefficients == old(mq).ghost_stats@.refined_coefficients
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 32u64
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn cleanup_first_tail_row(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    zero_lut: &[u8; 256],
    fw: usize,
    idx: usize,
    x: usize,
    s: usize,
    r: usize,
    w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] orientation: SubbandOrientation,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    let y0 = 4 * s;
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
    }
    let zc_bits = ((flags[idx] >> (16 + 8 * r)) & 0xff) as u8;
    let cx = usize::from(zero_lut[usize::from(zc_bits)]);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost cell_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
        let ghost pre_cell_flags = flags@;
        let ghost pre_cell_mag = mag@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        fast_zero_lut_matches(orientation, zc_bits);
        assert(cx < 18usize);
    }
    let sig = mq.decode_fast_mps(cx);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mid_mq = mq.ghost_mq@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            mq.ghost_stats@ = Tier1PassStatistics {
                coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                ..cell_frame.statistics
            };
        }
    }
    if sig {
        decode_sign_and_mark_first_noncausal(
            mq,
            flags,
            mag,
            fw,
            idx,
            r,
            x,
            y0 + r,
            w,
            oneplushalf,
            #[cfg(verus_keep_ghost)]
            h,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            fast_mark_preserves_vis_all_zero(w, h, pre_cell_flags, flags@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, x as int, (r + 1) as int));
        if mq.ov_mask == 0u32 {
            fast_vis_all_zero_to_cleanup(w, h, pre_cell_flags, cell_frame.state, s as int, x as int);
            let f_cell = pre_cell_flags[crate::specs::fast_flag_idx(fw as int, x as int, s as int)];
            assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
            assert((y0 + r) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r < h;
            let _c = cell_frame.plane.coefficients[((y0 + r) * w + x) as int];
            assert(!crate::specs::fast_sig_bit(f_cell, r as int));
            assert(!crate::specs::fast_vis_bit(f_cell, r as int)) by (bit_vector)
                requires (r as u64) < 4u64, (f_cell & 0xf0u64) == 0u64;
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
            fast_cleanup_cell_step(
                w, h, pre_cell_flags, pre_cell_mag, cell_frame, post_frame,
                x, (y0 + r) as usize, orientation, false, true, sig, mid_mq, false,
            );
            reveal_with_fuel(crate::specs::part1_legacy_cleanup_rows, 2);
        }
    }
}

/// Single-row helper for non-run-mode columns in Pass-0 non-causal Cleanup (full 4-row stripe).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        r < 4,
        x < w && 4 * s + 4 <= h && fw == w + 2 && idx == (s + 1) * fw + (x + 1),
        zero_lut@ == match orientation {
            SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
            SubbandOrientation::Hl => ZERO_HL@,
            SubbandOrientation::Hh => ZERO_HH@,
        },
        old(mq).mq_ok(),
        old(mq).ghost_bp@.width == w as u16 && old(mq).ghost_bp@.height == h as u16,
        old(mq).ghost_bp@.significant_before.len() == w * h
            && old(mq).ghost_bp@.significance_visited.len() == w * h,
        forall|i: int| 0 <= i < (w * h) as int ==> !old(mq).ghost_bp@.significance_visited[i],
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, old(flags)@),
        fast_pass0_future_insig(w, h, old(mq).ghost_plane@, s as int, x as int, r as int),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 34nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 34nat) < u64::MAX
            && (old(mq).ghost_stats@.coefficients_scanned as nat + 1nat) <= u32::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 2nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 1nat) <= u32::MAX
        ),
    ensures
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, final(flags)@),
        fast_pass0_future_insig(w, h, final(mq).ghost_plane@, s as int, x as int, (r + 1) as int),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_rows(pre_frame, x as u16, (4 * s) as u16, r as nat, 4, orientation, false, 2u8)
                == crate::specs::part1_legacy_rows(post_frame, x as u16, (4 * s) as u16, (r + 1) as nat, 4, orientation, false, 2u8)
                && final(mq).ghost_stats@.coefficients_scanned == (old(mq).ghost_stats@.coefficients_scanned + 1u32) as u32
                && final(mq).ghost_stats@.coding_symbols as nat <= old(mq).ghost_stats@.coding_symbols as nat + 2nat
                && final(mq).ghost_stats@.newly_significant as nat <= old(mq).ghost_stats@.newly_significant as nat + 1nat
                && final(mq).ghost_stats@.refined_coefficients == old(mq).ghost_stats@.refined_coefficients
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 34u64
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn cleanup_first_plain_row(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    zero_lut: &[u8; 256],
    fw: usize,
    idx: usize,
    x: usize,
    s: usize,
    r: usize,
    w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] orientation: SubbandOrientation,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    let y0 = 4 * s;
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
    }
    let zc_bits = ((flags[idx] >> (16 + 8 * r)) & 0xff) as u8;
    let cx = usize::from(zero_lut[usize::from(zc_bits)]);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost cell_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
        let ghost pre_cell_flags = flags@;
        let ghost pre_cell_mag = mag@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        fast_zero_lut_matches(orientation, zc_bits);
        assert(cx < 18usize);
    }
    let sig = mq.decode_fast_mps(cx);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mid_mq = mq.ghost_mq@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            mq.ghost_stats@ = Tier1PassStatistics {
                coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                ..cell_frame.statistics
            };
        }
    }
    if sig {
        decode_sign_and_mark_first_noncausal(
            mq,
            flags,
            mag,
            fw,
            idx,
            r,
            x,
            y0 + r,
            w,
            oneplushalf,
            #[cfg(verus_keep_ghost)]
            h,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            fast_mark_preserves_vis_all_zero(w, h, pre_cell_flags, flags@);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, x as int, (r + 1) as int));
        if mq.ov_mask == 0u32 {
            fast_vis_all_zero_to_cleanup(w, h, pre_cell_flags, cell_frame.state, s as int, x as int);
            let f_cell = pre_cell_flags[crate::specs::fast_flag_idx(fw as int, x as int, s as int)];
            assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
            assert((y0 + r) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r < h;
            let _c = cell_frame.plane.coefficients[((y0 + r) * w + x) as int];
            assert(!crate::specs::fast_sig_bit(f_cell, r as int));
            assert(!crate::specs::fast_vis_bit(f_cell, r as int)) by (bit_vector)
                requires (r as u64) < 4u64, (f_cell & 0xf0u64) == 0u64;
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
            fast_cleanup_cell_step(
                w, h, pre_cell_flags, pre_cell_mag, cell_frame, post_frame,
                x, (y0 + r) as usize, orientation, false, true, sig, mid_mq, true,
            );
            reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
        }
    }
}

/// Dedicated Pass-0 non-causal Cleanup pass exploiting zero VIS/East/South invariants.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(mq_out).mq_ok(),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq_out).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, old(flags)@),
        fast_pass0_future_insig(w, h, old(mq_out).ghost_plane@, 0, 0, 0),
        old(mq_out).ghost_bp@.width == w as u16,
        old(mq_out).ghost_bp@.height == h as u16,
        old(mq_out).ghost_bp@.significant_before.len() == w * h,
        old(mq_out).ghost_bp@.significance_visited.len() == w * h,
        forall|i: int| 0 <= i < (w * h) as int ==> !old(mq_out).ghost_bp@.significance_visited[i],
        old(mq_out).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq_out).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq_out).ghost_bp@.bitplane as u32))),
        old(mq_out).ghost_stats@ == crate::specs::tier1_statistics_zero(),
        old(mq_out).ov_mask == 0u32 ==> (
            (old(mq_out).ghost_mq@.work_units as nat + (w * h) as nat * 34nat) <= old(mq_out).ghost_mq@.maximum_work_units as nat
            && (old(mq_out).ghost_mq@.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
        ),
    ensures
        final(mq_out).mq_ok(),
        final(mq_out).padded@ == old(mq_out).padded@,
        final(mq_out).ghost_mq@.input == old(mq_out).ghost_mq@.input,
        final(mq_out).ghost_mq@.maximum_work_units == old(mq_out).ghost_mq@.maximum_work_units,
        final(mq_out).ghost_bp@ == old(mq_out).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq_out).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, final(flags)@),
        old(mq_out).ov_mask != 0u32 ==> final(mq_out).ov_mask != 0u32,
        final(mq_out).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq_out).ghost_plane@,
                state: old(mq_out).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq_out).ghost_mq@),
                statistics: old(mq_out).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq_out).ghost_plane@,
                state: final(mq_out).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq_out).ghost_mq@),
                statistics: final(mq_out).ghost_stats@,
            };
            crate::specs::part1_legacy_stripes(pre_frame, 0, w as u16, h as u16, orientation, false, 2u8)
                == (Ok::<(), crate::DecodeError>(()), post_frame)
                && fast_stats_bounded(final(mq_out).ghost_stats@, (w * h) as nat)
                && final(mq_out).ghost_mq@.work_units <= old(mq_out).ghost_mq@.work_units + ((w * h) * 34) as u64
        }),
))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn pass_cleanup_first_noncausal(
    mq_out: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    w: usize,
    h: usize,
    orientation: SubbandOrientation,
    oneplushalf: u32,
) {
    let mut mq = *mq_out;
    let zero_lut = zero_lut_for_orientation(orientation);
    let fw = w + 2;
    let full_stripes = h / 4;
    #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_mq = mq.ghost_mq@;
        let ghost init_ov = mq.ov_mask;
        let ghost init_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(0nat * (w as nat) == 0nat) by (nonlinear_arith);
    }
    let mut s = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= full_stripes,
            full_stripes == h / 4,
            sh == (h + 3) / 4,
            fw == w + 2,
            zero_lut@ == match orientation {
                SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                SubbandOrientation::Hl => ZERO_HL@,
                SubbandOrientation::Hh => ZERO_HH@,
            },
            mq.mq_ok(),
            mq.padded@ == old(mq_out).padded@,
            mq.ghost_mq@.input == init_mq.input,
            mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
            mq.ghost_bp@ == old(mq_out).ghost_bp@,
            mq.ghost_bp@.width == w as u16 && mq.ghost_bp@.height == h as u16,
            mq.ghost_bp@.significant_before.len() == w * h && mq.ghost_bp@.significance_visited.len() == w * h,
            forall|i: int| 0 <= i < (w * h) as int ==> !mq.ghost_bp@.significance_visited[i],
            mq.ghost_bp@.bitplane < 31u16,
            oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
            flags@.len() == old(flags)@.len(),
            mag@.len() == old(mag)@.len(),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
            crate::specs::fast_vis_all_zero(w, h, flags@),
            fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, 0, 0),
            init_ov != 0u32 ==> mq.ov_mask != 0u32,
            init_ov == 0u32 ==> (
                (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
            ),
            mq.ov_mask == 0u32 ==> ({
                let done_rows: nat = (4 * s) as nat;
                let cur_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                crate::specs::part1_legacy_stripes(init_frame, 0, w as u16, h as u16, orientation, false, 2u8)
                    == crate::specs::part1_legacy_stripes(cur_frame, done_rows, w as u16, h as u16, orientation, false, 2u8)
                    && fast_stats_bounded(mq.ghost_stats@, done_rows * (w as nat))
                    && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + done_rows * (w as nat) * 34nat
            }),
        decreases full_stripes - s,
    ))]
    while s < full_stripes {
        #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
        let y0 = 4 * s;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < full_stripes, full_stripes == h / 4, h <= 4096, fw == w + 2, w <= 4096;
        }
        let row_base = (s + 1) * fw + 1;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost stripe_ov = mq.ov_mask;
            let ghost stripe_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(y0 + 4 <= h);
            assert((y0 * w) as nat + (w * 4) as nat == ((y0 + 4) * w) as nat) by (nonlinear_arith);
            assert(((y0 + 4) * w) as nat <= (w * h) as nat) by (nonlinear_arith) requires y0 + 4 <= h;
            crate::specs::fast_idx_bounds(w, h, 0, s);
            crate::specs::fast_idx_bounds(w, h, (w - 1) as usize, s);
            assert(row_base >= fw + 1 && row_base + fw + w < flags@.len() && (y0 + 4) * w <= mag@.len());
        }
        if row_base < fw + 1 || row_base + fw + w >= flags.len() || (y0 + 4) * w > mag.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            return;
        }
        let mut x = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < full_stripes,
                full_stripes == h / 4,
                x <= w,
                y0 == 4 * s,
                y0 + 4 <= h,
                row_base == (s + 1) * fw + 1,
                fw == w + 2,
                zero_lut@ == match orientation {
                    SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                    SubbandOrientation::Hl => ZERO_HL@,
                    SubbandOrientation::Hh => ZERO_HH@,
                },
                mq.mq_ok(),
                mq.padded@ == old(mq_out).padded@,
                mq.ghost_mq@.input == init_mq.input,
                mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                mq.ghost_bp@ == old(mq_out).ghost_bp@,
                mq.ghost_bp@.width == w as u16 && mq.ghost_bp@.height == h as u16,
                mq.ghost_bp@.significant_before.len() == w * h && mq.ghost_bp@.significance_visited.len() == w * h,
                forall|i: int| 0 <= i < (w * h) as int ==> !mq.ghost_bp@.significance_visited[i],
                mq.ghost_bp@.bitplane < 31u16,
                oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                flags@.len() == old(flags)@.len(),
                mag@.len() == old(mag)@.len(),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                crate::specs::fast_vis_all_zero(w, h, flags@),
                fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, x as int, 0),
                init_ov != 0u32 ==> mq.ov_mask != 0u32,
                stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                init_ov == 0u32 ==> (
                    (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                    && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                ),
                mq.ov_mask == 0u32 ==> ({
                    let scanned: nat = (y0 * w) as nat + (x * 4) as nat;
                    let cur_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    crate::specs::part1_legacy_columns(stripe_frame, 0, y0 as u16, 4, w as u16, orientation, false, 2u8)
                        == crate::specs::part1_legacy_columns(cur_frame, x as nat, y0 as u16, 4, w as u16, orientation, false, 2u8)
                        && fast_stats_bounded(mq.ghost_stats@, scanned)
                        && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + scanned * 34nat
                }),
            decreases w - x,
        ))]
        while x < w {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(row_base + x == (s + 1) * fw + (x + 1));
            }
            let idx = row_base + x;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost col_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                let ghost col_scanned: nat = (y0 * w) as nat + (x * 4) as nat;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(col_scanned + 4nat == (y0 * w) as nat + ((x + 1) * 4) as nat) by (nonlinear_arith)
                    requires col_scanned == (y0 * w) as nat + (x * 4) as nat;
                assert(col_scanned + 4nat <= (w * h) as nat) by (nonlinear_arith)
                    requires x < w, y0 + 4 <= h, col_scanned == (y0 * w) as nat + (x * 4) as nat;
            }
            if flags[idx] == 0 {
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost pre_run_ov = mq.ov_mask;
                }
                let interrupted = mq.decode_fast_mps(17);
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        assert(pre_run_ov == 0u32);
                        fast_vis_all_zero_to_cleanup(w, h, flags@, mq.ghost_bp@, s as int, x as int);
                        let _f = flags@[crate::specs::fast_flag_idx(fw as int, x as int, s as int)];
                        fast_cleanup_run_col_step(w, h, flags@, mag@, col_frame, mq.ghost_mq@, x, s, orientation, false, interrupted);
                        mq.ghost_stats@ = Tier1PassStatistics {
                            coefficients_scanned: (col_frame.statistics.coefficients_scanned + 4u32) as u32,
                            coding_symbols: (col_frame.statistics.coding_symbols + 1u32) as u32,
                            run_mode_columns: (col_frame.statistics.run_mode_columns + 1u32) as u32,
                            ..col_frame.statistics
                        };
                    }
                }
                if interrupted {
                    let r0 = cleanup_first_run_prefix(
                        &mut mq,
                        flags,
                        mag,
                        fw,
                        idx,
                        x,
                        s,
                        w,
                        orientation,
                        oneplushalf,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    if r0 < 1 {
                        cleanup_first_tail_row(
                            &mut mq,
                            flags,
                            mag,
                            zero_lut,
                            fw,
                            idx,
                            x,
                            s,
                            1,
                            w,
                            orientation,
                            oneplushalf,
                            #[cfg(verus_keep_ghost)]
                            h,
                        );
                    }
                    if r0 < 2 {
                        cleanup_first_tail_row(
                            &mut mq,
                            flags,
                            mag,
                            zero_lut,
                            fw,
                            idx,
                            x,
                            s,
                            2,
                            w,
                            orientation,
                            oneplushalf,
                            #[cfg(verus_keep_ghost)]
                            h,
                        );
                    }
                    if r0 < 3 {
                        cleanup_first_tail_row(
                            &mut mq,
                            flags,
                            mag,
                            zero_lut,
                            fw,
                            idx,
                            x,
                            s,
                            3,
                            w,
                            orientation,
                            oneplushalf,
                            #[cfg(verus_keep_ghost)]
                            h,
                        );
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, (x + 1) as int, 0));
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        fast_vis_all_zero_to_cleanup(w, h, flags@, mq.ghost_bp@, s as int, x as int);
                        crate::specs::fast_cleanup_run_check_equiv(w, h, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s, false);
                        reveal(crate::specs::part1_legacy_cleanup_column);
                    }
                }
                cleanup_first_plain_row(
                    &mut mq,
                    flags,
                    mag,
                    zero_lut,
                    fw,
                    idx,
                    x,
                    s,
                    0,
                    w,
                    orientation,
                    oneplushalf,
                    #[cfg(verus_keep_ghost)]
                    h,
                );
                cleanup_first_plain_row(
                    &mut mq,
                    flags,
                    mag,
                    zero_lut,
                    fw,
                    idx,
                    x,
                    s,
                    1,
                    w,
                    orientation,
                    oneplushalf,
                    #[cfg(verus_keep_ghost)]
                    h,
                );
                cleanup_first_plain_row(
                    &mut mq,
                    flags,
                    mag,
                    zero_lut,
                    fw,
                    idx,
                    x,
                    s,
                    2,
                    w,
                    orientation,
                    oneplushalf,
                    #[cfg(verus_keep_ghost)]
                    h,
                );
                cleanup_first_plain_row(
                    &mut mq,
                    flags,
                    mag,
                    zero_lut,
                    fw,
                    idx,
                    x,
                    s,
                    3,
                    w,
                    orientation,
                    oneplushalf,
                    #[cfg(verus_keep_ghost)]
                    h,
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, (x + 1) as int, 0));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
                reveal_with_fuel(crate::specs::part1_legacy_cleanup_rows, 2);
            }
            x += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, (s + 1) as int, 0, 0));
            if mq.ov_mask == 0u32 {
                assert((y0 * w) as nat + (w * 4) as nat == (4 * (s + 1)) as nat * (w as nat)) by (nonlinear_arith)
                    requires y0 == 4 * s;
            }
            reveal_with_fuel(crate::specs::part1_legacy_stripes, 2);
            reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
        }
        s += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            full_stripes <= s && s <= sh,
            full_stripes == h / 4,
            sh == (h + 3) / 4,
            fw == w + 2,
            zero_lut@ == match orientation {
                SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                SubbandOrientation::Hl => ZERO_HL@,
                SubbandOrientation::Hh => ZERO_HH@,
            },
            mq.mq_ok(),
            mq.padded@ == old(mq_out).padded@,
            mq.ghost_mq@.input == init_mq.input,
            mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
            mq.ghost_bp@ == old(mq_out).ghost_bp@,
            mq.ghost_bp@.width == w as u16 && mq.ghost_bp@.height == h as u16,
            mq.ghost_bp@.significant_before.len() == w * h && mq.ghost_bp@.significance_visited.len() == w * h,
            forall|i: int| 0 <= i < (w * h) as int ==> !mq.ghost_bp@.significance_visited[i],
            mq.ghost_bp@.bitplane < 31u16,
            oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
            flags@.len() == old(flags)@.len(),
            mag@.len() == old(mag)@.len(),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
            crate::specs::fast_vis_all_zero(w, h, flags@),
            fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, 0, 0),
            init_ov != 0u32 ==> mq.ov_mask != 0u32,
            init_ov == 0u32 ==> (
                (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
            ),
            mq.ov_mask == 0u32 ==> ({
                let done_rows: nat = if 4 * s <= h { (4 * s) as nat } else { h as nat };
                let cur_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                crate::specs::part1_legacy_stripes(init_frame, 0, w as u16, h as u16, orientation, false, 2u8)
                    == crate::specs::part1_legacy_stripes(cur_frame, done_rows, w as u16, h as u16, orientation, false, 2u8)
                    && fast_stats_bounded(mq.ghost_stats@, done_rows * (w as nat))
                    && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + done_rows * (w as nat) * 34nat
            }),
        decreases sh - s,
    ))]
    while s < sh {
        let y0 = 4 * s;
        let rows = h - y0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < sh, sh == (h + 3) / 4, h <= 4096, fw == w + 2, w <= 4096;
        }
        let row_base = (s + 1) * fw + 1;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost stripe_ov = mq.ov_mask;
            let ghost stripe_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(y0 < h && y0 + rows <= h && 0 < rows && rows <= 4);
            assert((y0 * w) as nat + (w * rows) as nat == ((y0 + rows) * w) as nat) by (nonlinear_arith);
            assert(((y0 + rows) * w) as nat <= (w * h) as nat) by (nonlinear_arith) requires y0 + rows <= h;
        }
        let mut x = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s == full_stripes && s < sh && full_stripes == h / 4,
                x <= w,
                y0 == 4 * s,
                rows == h - y0,
                0 < rows && rows < 4 && y0 + rows <= h,
                row_base == (s + 1) * fw + 1,
                fw == w + 2,
                zero_lut@ == match orientation {
                    SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                    SubbandOrientation::Hl => ZERO_HL@,
                    SubbandOrientation::Hh => ZERO_HH@,
                },
                mq.mq_ok(),
                mq.padded@ == old(mq_out).padded@,
                mq.ghost_mq@.input == init_mq.input,
                mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                mq.ghost_bp@ == old(mq_out).ghost_bp@,
                mq.ghost_bp@.width == w as u16 && mq.ghost_bp@.height == h as u16,
                mq.ghost_bp@.significant_before.len() == w * h && mq.ghost_bp@.significance_visited.len() == w * h,
                forall|i: int| 0 <= i < (w * h) as int ==> !mq.ghost_bp@.significance_visited[i],
                mq.ghost_bp@.bitplane < 31u16,
                oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                flags@.len() == old(flags)@.len(),
                mag@.len() == old(mag)@.len(),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                crate::specs::fast_vis_all_zero(w, h, flags@),
                fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, x as int, 0),
                init_ov != 0u32 ==> mq.ov_mask != 0u32,
                stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                init_ov == 0u32 ==> (
                    (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                    && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                ),
                mq.ov_mask == 0u32 ==> ({
                    let scanned: nat = (y0 * w) as nat + (x * rows) as nat;
                    let cur_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    crate::specs::part1_legacy_columns(stripe_frame, 0, y0 as u16, rows as nat, w as u16, orientation, false, 2u8)
                        == crate::specs::part1_legacy_columns(cur_frame, x as nat, y0 as u16, rows as nat, w as u16, orientation, false, 2u8)
                        && fast_stats_bounded(mq.ghost_stats@, scanned)
                        && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + scanned * 34nat
                }),
            decreases w - x,
        ))]
        while x < w {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(row_base + x == (s + 1) * fw + (x + 1));
            }
            let idx = row_base + x;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost col_ov = mq.ov_mask;
                let ghost col_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                let ghost col_scanned: nat = (y0 * w) as nat + (x * rows) as nat;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(col_scanned + rows as nat == (y0 * w) as nat + ((x + 1) * rows) as nat) by (nonlinear_arith) requires col_scanned == (y0 * w) as nat + (x * rows) as nat;
                assert(col_scanned + rows as nat <= (w * h) as nat) by (nonlinear_arith)
                    requires x < w, y0 + rows <= h, col_scanned == (y0 * w) as nat + (x * rows) as nat;
                if mq.ov_mask == 0u32 {
                    fast_vis_all_zero_to_cleanup(w, h, flags@, mq.ghost_bp@, s as int, x as int);
                    reveal(crate::specs::part1_legacy_cleanup_run);
                    reveal(crate::specs::part1_legacy_cleanup_column);
                }
            }
            let mut r = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    r <= rows,
                    s == full_stripes && s < sh && full_stripes == h / 4,
                    x < w && y0 == 4 * s && 0 < rows && rows < 4 && y0 + rows <= h,
                    idx == (s + 1) * fw + (x + 1),
                    idx < flags@.len(),
                    fw == w + 2,
                    col_scanned == (y0 * w) as nat + (x * rows) as nat,
                    col_scanned + rows as nat <= (w * h) as nat,
                    zero_lut@ == match orientation {
                        SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                        SubbandOrientation::Hl => ZERO_HL@,
                        SubbandOrientation::Hh => ZERO_HH@,
                    },
                    mq.mq_ok(),
                    mq.padded@ == old(mq_out).padded@,
                    mq.ghost_mq@.input == init_mq.input,
                    mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                    mq.ghost_bp@ == old(mq_out).ghost_bp@,
                    mq.ghost_bp@.width == w as u16 && mq.ghost_bp@.height == h as u16,
                    mq.ghost_bp@.significant_before.len() == w * h && mq.ghost_bp@.significance_visited.len() == w * h,
                    forall|i: int| 0 <= i < (w * h) as int ==> !mq.ghost_bp@.significance_visited[i],
                    mq.ghost_bp@.bitplane < 31u16,
                    oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                    flags@.len() == old(flags)@.len(),
                    mag@.len() == old(mag)@.len(),
                    crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                    crate::specs::fast_vis_all_zero(w, h, flags@),
                    fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, x as int, r as int),
                    init_ov != 0u32 ==> mq.ov_mask != 0u32,
                    stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                    col_ov != 0u32 ==> mq.ov_mask != 0u32,
                    init_ov == 0u32 ==> (
                        (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                        && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                    ),
                    mq.ov_mask == 0u32 ==> ({
                        let cur_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        crate::specs::part1_legacy_cleanup_column(col_frame, x as u16, y0 as u16, rows as u16, orientation, false)
                            == crate::specs::part1_legacy_rows(cur_frame, x as u16, y0 as u16, r as nat, rows as nat, orientation, false, 2u8)
                            && fast_stats_bounded(mq.ghost_stats@, col_scanned + r as nat)
                            && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + (col_scanned + r as nat) * 34nat
                    }),
                decreases rows - r,
            ))]
            while r < rows {
                let zc_bits = ((flags[idx] >> (16 + 8 * r)) & 0xff) as u8;
                let cx = usize::from(zero_lut[usize::from(zc_bits)]);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost cell_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    let ghost pre_cell_flags = flags@;
                    let ghost pre_cell_mag = mag@;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    fast_zero_lut_matches(orientation, zc_bits);
                    assert(cx < 18usize);
                }
                let sig = mq.decode_fast_mps(cx);
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost mid_mq = mq.ghost_mq@; }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        mq.ghost_stats@ = Tier1PassStatistics {
                            coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                            coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                            ..cell_frame.statistics
                        };
                    }
                }
                if sig {
                    decode_sign_and_mark_first_noncausal(
                        &mut mq,
                        flags,
                        mag,
                        fw,
                        idx,
                        r,
                        x,
                        y0 + r,
                        w,
                        oneplushalf,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        fast_mark_preserves_vis_all_zero(w, h, pre_cell_flags, flags@);
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, x as int, (r + 1) as int));
                    if mq.ov_mask == 0u32 {
                        fast_vis_all_zero_to_cleanup(w, h, pre_cell_flags, cell_frame.state, s as int, x as int);
                        let f_cell = pre_cell_flags[crate::specs::fast_flag_idx(fw as int, x as int, s as int)];
                        assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
                        assert((y0 + r) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r < h;
                        let _c = cell_frame.plane.coefficients[((y0 + r) * w + x) as int];
                        assert(!crate::specs::fast_sig_bit(f_cell, r as int));
                        assert(!crate::specs::fast_vis_bit(f_cell, r as int)) by (bit_vector)
                            requires (r as u64) < 4u64, (f_cell & 0xf0u64) == 0u64;
                        let post_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        fast_cleanup_cell_step(
                            w, h, pre_cell_flags, pre_cell_mag, cell_frame, post_frame,
                            x, (y0 + r) as usize, orientation, false, true, sig, mid_mq, true,
                        );
                    }
                }
                r += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, s as int, (x + 1) as int, 0));
                reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
            }
            x += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, (s + 1) as int, 0, 0));
            if mq.ov_mask == 0u32 {
                let done_next: nat = (y0 + rows) as nat;
                assert(done_next == if 4 * (s + 1) <= h { (4 * (s + 1)) as nat } else { h as nat });
                assert((y0 * w) as nat + (w * rows) as nat == done_next * (w as nat)) by (nonlinear_arith)
                    requires done_next == (y0 + rows) as nat;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::part1_legacy_stripes, 2);
            reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
        }
        s += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            assert((if 4 * sh <= h { (4 * sh) as nat } else { h as nat }) == h as nat);
            assert((h as nat) * (w as nat) == (w * h) as nat) by (nonlinear_arith);
        }
    }
    *mq_out = mq;
}

/// Single-row helper for non-causal full 4-row stripes in Significance Propagation.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        r < 4,
        x < w && 4 * s + 4 <= h && fw == w + 2 && idx == (s + 1) * fw + (x + 1),
        zero_lut@ == match orientation {
            SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
            SubbandOrientation::Hl => ZERO_HL@,
            SubbandOrientation::Hh => ZERO_HH@,
        },
        old(mq).mq_ok(),
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, old(flags)@, old(mq).ghost_plane@, old(mq).ghost_bp@),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 34nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 34nat) < u64::MAX
            && (old(mq).ghost_stats@.coefficients_scanned as nat + 1nat) <= u32::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 2nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 1nat) <= u32::MAX
        ),
    ensures
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@.bitplane == old(mq).ghost_bp@.bitplane,
        final(mq).ghost_bp@.significance_propagation_complete == old(mq).ghost_bp@.significance_propagation_complete,
        final(mq).ghost_bp@.magnitude_refinement_complete == old(mq).ghost_bp@.magnitude_refinement_complete,
        final(mq).ghost_bp@.cleanup_complete == old(mq).ghost_bp@.cleanup_complete,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, final(flags)@, final(mq).ghost_plane@, final(mq).ghost_bp@),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_rows(pre_frame, x as u16, (4 * s) as u16, r as nat, 4, orientation, false, 0u8)
                == crate::specs::part1_legacy_rows(post_frame, x as u16, (4 * s) as u16, (r + 1) as nat, 4, orientation, false, 0u8)
                && final(mq).ghost_stats@.coefficients_scanned == (old(mq).ghost_stats@.coefficients_scanned + 1u32) as u32
                && final(mq).ghost_stats@.coding_symbols as nat <= old(mq).ghost_stats@.coding_symbols as nat + 2nat
                && final(mq).ghost_stats@.newly_significant as nat <= old(mq).ghost_stats@.newly_significant as nat + 1nat
                && final(mq).ghost_stats@.refined_coefficients == old(mq).ghost_stats@.refined_coefficients
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 34u64
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn sigprop_row_noncausal(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    zero_lut: &[u8; 256],
    fw: usize,
    idx: usize,
    x: usize,
    s: usize,
    r: usize,
    w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] orientation: SubbandOrientation,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    let y0 = 4 * s;
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
    }
    let f = flags[idx];
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost cell_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
        let ghost pre_cell_flags = flags@;
        let ghost pre_cell_mag = mag@;
    }
    if (f & (1_u64 << r)) != 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            if mq.ov_mask == 0u32 {
                let post_frame = crate::specs::Part1LegacyFrame {
                    statistics: Tier1PassStatistics {
                        coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                        ..cell_frame.statistics
                    },
                    ..cell_frame
                };
                fast_sig_cell_step(
                    w, h, pre_cell_flags, flags@, pre_cell_mag, mag@,
                    cell_frame, post_frame, x, (y0 + r) as usize, orientation, false, false, false, mq.ghost_mq@,
                );
                mq.ghost_stats@ = post_frame.statistics;
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
            }
        }
        return;
    }
    let zc_bits = ((f >> (16 + 8 * r)) & 0xff) as u8;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
    }
    if zc_bits == 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            if mq.ov_mask == 0u32 {
                let post_frame = crate::specs::Part1LegacyFrame {
                    statistics: Tier1PassStatistics {
                        coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                        ..cell_frame.statistics
                    },
                    ..cell_frame
                };
                fast_sig_cell_step(
                    w, h, pre_cell_flags, flags@, pre_cell_mag, mag@,
                    cell_frame, post_frame, x, (y0 + r) as usize, orientation, false, false, false, mq.ghost_mq@,
                );
                mq.ghost_stats@ = post_frame.statistics;
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
            }
        }
        return;
    }
    flags[idx] = f | (1_u64 << (4 + r));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((y0 + r) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r < h;
        crate::specs::fast_set_vis_preserves_plane(
            w, h, pre_cell_flags, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s, r,
        );
        mq.ghost_bp@ = crate::specs::Part1LegacyBitplane {
            significance_visited: mq.ghost_bp@.significance_visited.update(((y0 + r) * w + x) as int, true),
            ..mq.ghost_bp@
        };
        fast_zero_lut_matches(orientation, zc_bits);
    }
    let cx = usize::from(zero_lut[usize::from(zc_bits)]);
    let sig = mq.decode_fast_mps(cx);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid_mq = mq.ghost_mq@;
        let ghost mid_flags = flags@;
        let ghost mid_mag = mag@;
        let ghost mid_plane = mq.ghost_plane@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            mq.ghost_stats@ = Tier1PassStatistics {
                coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                ..cell_frame.statistics
            };
        }
    }
    if sig {
        #[cfg(verus_keep_ghost)]
        proof! {
            let _c = mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int];
            assert(!_c.significant);
        }
        decode_sign_and_mark(
            mq,
            flags,
            mag,
            fw,
            idx,
            r,
            x,
            y0 + r,
            w,
            oneplushalf,
            false,
            #[cfg(verus_keep_ghost)]
            h,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            fast_mark_preserves_vis_state(
                w, h, mid_flags, flags@, mid_mag, mag@, mid_plane, mq.ghost_plane@, mq.ghost_bp@,
                x, (y0 + r) as usize, mq.ghost_bp@.bitplane,
                mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int].negative,
            );
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
            fast_sig_cell_step(
                w, h, pre_cell_flags, flags@, pre_cell_mag, mag@,
                cell_frame, post_frame, x, (y0 + r) as usize, orientation, false, true, sig, mid_mq,
            );
            reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
        }
    }
}

/// Significance Propagation pass with single-load 4-row column fast-skip and fast-MPS ZC decode.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(mq_out).mq_ok(),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq_out).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, old(flags)@, old(mq_out).ghost_plane@, old(mq_out).ghost_bp@),
        old(mq_out).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq_out).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq_out).ghost_bp@.bitplane as u32))),
        old(mq_out).ghost_stats@ == crate::specs::tier1_statistics_zero(),
        old(mq_out).ov_mask == 0u32 ==> (
            (old(mq_out).ghost_mq@.work_units as nat + (w * h) as nat * 34nat) <= old(mq_out).ghost_mq@.maximum_work_units as nat
            && (old(mq_out).ghost_mq@.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
        ),
    ensures
        final(mq_out).mq_ok(),
        final(mq_out).padded@ == old(mq_out).padded@,
        final(mq_out).ghost_mq@.input == old(mq_out).ghost_mq@.input,
        final(mq_out).ghost_mq@.maximum_work_units == old(mq_out).ghost_mq@.maximum_work_units,
        final(mq_out).ghost_bp@.bitplane == old(mq_out).ghost_bp@.bitplane,
        final(mq_out).ghost_bp@.significance_propagation_complete == old(mq_out).ghost_bp@.significance_propagation_complete,
        final(mq_out).ghost_bp@.magnitude_refinement_complete == old(mq_out).ghost_bp@.magnitude_refinement_complete,
        final(mq_out).ghost_bp@.cleanup_complete == old(mq_out).ghost_bp@.cleanup_complete,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq_out).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, final(flags)@, final(mq_out).ghost_plane@, final(mq_out).ghost_bp@),
        old(mq_out).ov_mask != 0u32 ==> final(mq_out).ov_mask != 0u32,
        final(mq_out).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq_out).ghost_plane@,
                state: old(mq_out).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq_out).ghost_mq@),
                statistics: old(mq_out).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq_out).ghost_plane@,
                state: final(mq_out).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq_out).ghost_mq@),
                statistics: final(mq_out).ghost_stats@,
            };
            crate::specs::part1_legacy_stripes(pre_frame, 0, w as u16, h as u16, orientation, causal, 0u8)
                == (Ok::<(), crate::DecodeError>(()), post_frame)
                && fast_stats_bounded(final(mq_out).ghost_stats@, (w * h) as nat)
                && final(mq_out).ghost_mq@.work_units <= old(mq_out).ghost_mq@.work_units + ((w * h) * 34) as u64
        }),
))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn pass_sigprop(
    mq_out: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    w: usize,
    h: usize,
    orientation: SubbandOrientation,
    causal: bool,
    oneplushalf: u32,
) {
    let mut mq = *mq_out;
    let zero_lut = zero_lut_for_orientation(orientation);
    let fw = w + 2;
    let full_stripes = h / 4;
    #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_mq = mq.ghost_mq@;
        let ghost init_ov = mq.ov_mask;
        let ghost init_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
    }
    let mut s = 0_usize;
    if !causal {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                !causal,
                s <= full_stripes,
                full_stripes == h / 4,
                sh == (h + 3) / 4,
                fw == w + 2,
                zero_lut@ == match orientation {
                    SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                    SubbandOrientation::Hl => ZERO_HL@,
                    SubbandOrientation::Hh => ZERO_HH@,
                },
                mq.mq_ok(),
                mq.padded@ == old(mq_out).padded@,
                mq.ghost_mq@.input == init_mq.input,
                mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                mq.ghost_bp@.bitplane == old(mq_out).ghost_bp@.bitplane,
                mq.ghost_bp@.significance_propagation_complete == old(mq_out).ghost_bp@.significance_propagation_complete,
                mq.ghost_bp@.magnitude_refinement_complete == old(mq_out).ghost_bp@.magnitude_refinement_complete,
                mq.ghost_bp@.cleanup_complete == old(mq_out).ghost_bp@.cleanup_complete,
                mq.ghost_bp@.bitplane < 31u16,
                oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                flags@.len() == old(flags)@.len(),
                mag@.len() == old(mag)@.len(),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
                init_ov != 0u32 ==> mq.ov_mask != 0u32,
                init_ov == 0u32 ==> (
                    (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                    && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                ),
                mq.ov_mask == 0u32 ==> ({
                    let done_rows: nat = (4 * s) as nat;
                    let cur_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    crate::specs::part1_legacy_stripes(init_frame, 0, w as u16, h as u16, orientation, false, 0u8)
                        == crate::specs::part1_legacy_stripes(cur_frame, done_rows, w as u16, h as u16, orientation, false, 0u8)
                        && fast_stats_bounded(mq.ghost_stats@, done_rows * (w as nat))
                        && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + done_rows * (w as nat) * 34nat
                }),
            decreases full_stripes - s,
        ))]
        while s < full_stripes {
            #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
            let y0 = 4 * s;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                    requires s < full_stripes, full_stripes == h / 4, h <= 4096, fw == w + 2, w <= 4096;
            }
            let row_base = (s + 1) * fw + 1;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost stripe_ov = mq.ov_mask;
                let ghost stripe_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y0 + 4 <= h);
                assert((y0 * w) as nat + (w * 4) as nat == ((y0 + 4) * w) as nat) by (nonlinear_arith);
                assert(((y0 + 4) * w) as nat <= (w * h) as nat) by (nonlinear_arith) requires y0 + 4 <= h;
                crate::specs::fast_idx_bounds(w, h, 0, s);
                crate::specs::fast_idx_bounds(w, h, (w - 1) as usize, s);
            }
            if row_base < fw + 1 || row_base + fw + w >= flags.len() || (y0 + 4) * w > mag.len() {
                break;
            }
            let mut x = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    !causal,
                    s < full_stripes,
                    full_stripes == h / 4,
                    x <= w,
                    y0 == 4 * s,
                    y0 + 4 <= h,
                    row_base == (s + 1) * fw + 1,
                    fw == w + 2,
                    zero_lut@ == match orientation {
                        SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                        SubbandOrientation::Hl => ZERO_HL@,
                        SubbandOrientation::Hh => ZERO_HH@,
                    },
                    mq.mq_ok(),
                    mq.padded@ == old(mq_out).padded@,
                    mq.ghost_mq@.input == init_mq.input,
                    mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                    mq.ghost_bp@.bitplane == old(mq_out).ghost_bp@.bitplane,
                    mq.ghost_bp@.significance_propagation_complete == old(mq_out).ghost_bp@.significance_propagation_complete,
                    mq.ghost_bp@.magnitude_refinement_complete == old(mq_out).ghost_bp@.magnitude_refinement_complete,
                    mq.ghost_bp@.cleanup_complete == old(mq_out).ghost_bp@.cleanup_complete,
                    mq.ghost_bp@.bitplane < 31u16,
                    oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                    flags@.len() == old(flags)@.len(),
                    mag@.len() == old(mag)@.len(),
                    crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                    crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
                    init_ov != 0u32 ==> mq.ov_mask != 0u32,
                    stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                    init_ov == 0u32 ==> (
                        (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                        && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                    ),
                    mq.ov_mask == 0u32 ==> ({
                        let scanned: nat = (y0 * w) as nat + (x * 4) as nat;
                        let cur_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        crate::specs::part1_legacy_columns(stripe_frame, 0, y0 as u16, 4, w as u16, orientation, false, 0u8)
                            == crate::specs::part1_legacy_columns(cur_frame, x as nat, y0 as u16, 4, w as u16, orientation, false, 0u8)
                            && fast_stats_bounded(mq.ghost_stats@, scanned)
                            && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + scanned * 34nat
                    }),
                decreases w - x,
            ))]
            while x < w {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::specs::fast_idx_bounds(w, h, x, s);
                    assert(row_base + x == (s + 1) * fw + (x + 1));
                }
                let idx = row_base + x;
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost col_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    let ghost col_scanned: nat = (y0 * w) as nat + (x * 4) as nat;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(col_scanned + 4nat == (y0 * w) as nat + ((x + 1) * 4) as nat) by (nonlinear_arith)
                        requires col_scanned == (y0 * w) as nat + (x * 4) as nat;
                    assert(col_scanned + 4nat <= (w * h) as nat) by (nonlinear_arith)
                        requires x < w, y0 + 4 <= h, col_scanned == (y0 * w) as nat + (x * 4) as nat;
                }
                let f0 = flags[idx];
                if (f0 & 0x0000_ffff_ffff_0000) == 0 || (f0 & 0xf) == 0xf {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if mq.ov_mask == 0u32 {
                            crate::specs::fast_sigprop_skip_column(w, h, flags@, mag@, col_frame, x, s, 4, orientation, false);
                            mq.ghost_stats@ = Tier1PassStatistics {
                                coefficients_scanned: (col_frame.statistics.coefficients_scanned + 4u32) as u32,
                                ..col_frame.statistics
                            };
                        }
                        reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                    }
                    x += 1;
                    continue;
                }
                sigprop_row_noncausal(
                    &mut mq,
                    flags,
                    mag,
                    zero_lut,
                    fw,
                    idx,
                    x,
                    s,
                    0,
                    w,
                    orientation,
                    oneplushalf,
                    #[cfg(verus_keep_ghost)]
                    h,
                );
                sigprop_row_noncausal(
                    &mut mq,
                    flags,
                    mag,
                    zero_lut,
                    fw,
                    idx,
                    x,
                    s,
                    1,
                    w,
                    orientation,
                    oneplushalf,
                    #[cfg(verus_keep_ghost)]
                    h,
                );
                sigprop_row_noncausal(
                    &mut mq,
                    flags,
                    mag,
                    zero_lut,
                    fw,
                    idx,
                    x,
                    s,
                    2,
                    w,
                    orientation,
                    oneplushalf,
                    #[cfg(verus_keep_ghost)]
                    h,
                );
                sigprop_row_noncausal(
                    &mut mq,
                    flags,
                    mag,
                    zero_lut,
                    fw,
                    idx,
                    x,
                    s,
                    3,
                    w,
                    orientation,
                    oneplushalf,
                    #[cfg(verus_keep_ghost)]
                    h,
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                    reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
                }
                x += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if mq.ov_mask == 0u32 {
                    assert((y0 * w) as nat + (w * 4) as nat == (4 * (s + 1)) as nat * (w as nat)) by (nonlinear_arith)
                        requires y0 == 4 * s;
                }
                reveal_with_fuel(crate::specs::part1_legacy_stripes, 2);
                reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
            }
            s += 1;
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= sh,
            sh == (h + 3) / 4,
            fw == w + 2,
            zero_lut@ == match orientation {
                SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                SubbandOrientation::Hl => ZERO_HL@,
                SubbandOrientation::Hh => ZERO_HH@,
            },
            mq.mq_ok(),
            mq.padded@ == old(mq_out).padded@,
            mq.ghost_mq@.input == init_mq.input,
            mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
            mq.ghost_bp@.bitplane == old(mq_out).ghost_bp@.bitplane,
            mq.ghost_bp@.significance_propagation_complete == old(mq_out).ghost_bp@.significance_propagation_complete,
            mq.ghost_bp@.magnitude_refinement_complete == old(mq_out).ghost_bp@.magnitude_refinement_complete,
            mq.ghost_bp@.cleanup_complete == old(mq_out).ghost_bp@.cleanup_complete,
            mq.ghost_bp@.bitplane < 31u16,
            oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
            flags@.len() == old(flags)@.len(),
            mag@.len() == old(mag)@.len(),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
            crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
            init_ov != 0u32 ==> mq.ov_mask != 0u32,
            init_ov == 0u32 ==> (
                (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
            ),
            mq.ov_mask == 0u32 ==> ({
                let done_rows: nat = if 4 * s <= h { (4 * s) as nat } else { h as nat };
                let cur_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                crate::specs::part1_legacy_stripes(init_frame, 0, w as u16, h as u16, orientation, causal, 0u8)
                    == crate::specs::part1_legacy_stripes(cur_frame, done_rows, w as u16, h as u16, orientation, causal, 0u8)
                    && fast_stats_bounded(mq.ghost_stats@, done_rows * (w as nat))
                    && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + done_rows * (w as nat) * 34nat
            }),
        decreases sh - s,
    ))]
    while s < sh {
        let y0 = 4 * s;
        let rem = h - y0;
        let rows = if rem < 4 { rem } else { 4 };
        let row_mask: u64 = if rows == 4 {
            0xf
        } else if rows == 3 {
            0x7
        } else if rows == 2 {
            0x3
        } else {
            0x1
        };
        let zc_all: u64 = if rows == 4 {
            if causal {
                0x0000_1fff_ffff_0000
            } else {
                0x0000_ffff_ffff_0000
            }
        } else if rows == 3 {
            0x0000_00ff_ffff_0000
        } else if rows == 2 {
            0x0000_0000_ffff_0000
        } else {
            0x0000_0000_00ff_0000
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < sh, sh == (h + 3) / 4, h <= 4096, fw == w + 2, w <= 4096;
        }
        let row_base = (s + 1) * fw + 1;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost stripe_ov = mq.ov_mask;
            let ghost stripe_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y0 * w) as nat + (w * rows) as nat == ((y0 + rows) * w) as nat) by (nonlinear_arith);
            assert(((y0 + rows) * w) as nat <= (w * h) as nat) by (nonlinear_arith) requires y0 + rows <= h;
        }
        let mut x = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < sh,
                x <= w,
                y0 == 4 * s,
                rows == if h - y0 < 4 { h - y0 } else { 4 },
                0 < rows && rows <= 4 && y0 + rows <= h,
                row_mask == if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 },
                zc_all == if rows == 4 {
                    if causal { 0x0000_1fff_ffff_0000u64 } else { 0x0000_ffff_ffff_0000u64 }
                } else if rows == 3 {
                    0x0000_00ff_ffff_0000u64
                } else if rows == 2 {
                    0x0000_0000_ffff_0000u64
                } else {
                    0x0000_0000_00ff_0000u64
                },
                row_base == (s + 1) * fw + 1,
                fw == w + 2,
                zero_lut@ == match orientation {
                    SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                    SubbandOrientation::Hl => ZERO_HL@,
                    SubbandOrientation::Hh => ZERO_HH@,
                },
                mq.mq_ok(),
                mq.padded@ == old(mq_out).padded@,
                mq.ghost_mq@.input == init_mq.input,
                mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                mq.ghost_bp@.bitplane == old(mq_out).ghost_bp@.bitplane,
                mq.ghost_bp@.significance_propagation_complete == old(mq_out).ghost_bp@.significance_propagation_complete,
                mq.ghost_bp@.magnitude_refinement_complete == old(mq_out).ghost_bp@.magnitude_refinement_complete,
                mq.ghost_bp@.cleanup_complete == old(mq_out).ghost_bp@.cleanup_complete,
                mq.ghost_bp@.bitplane < 31u16,
                oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                flags@.len() == old(flags)@.len(),
                mag@.len() == old(mag)@.len(),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
                init_ov != 0u32 ==> mq.ov_mask != 0u32,
                stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                init_ov == 0u32 ==> (
                    (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                    && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                ),
                mq.ov_mask == 0u32 ==> ({
                    let scanned: nat = (y0 * w) as nat + (x * rows) as nat;
                    let cur_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    crate::specs::part1_legacy_columns(stripe_frame, 0, y0 as u16, rows as nat, w as u16, orientation, causal, 0u8)
                        == crate::specs::part1_legacy_columns(cur_frame, x as nat, y0 as u16, rows as nat, w as u16, orientation, causal, 0u8)
                        && fast_stats_bounded(mq.ghost_stats@, scanned)
                        && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + scanned * 34nat
                }),
            decreases w - x,
        ))]
        while x < w {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(row_base + x == (s + 1) * fw + (x + 1));
            }
            let idx = row_base + x;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost col_ov = mq.ov_mask;
                let ghost col_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                let ghost col_scanned: nat = (y0 * w) as nat + (x * rows) as nat;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(col_scanned + rows as nat == (y0 * w) as nat + ((x + 1) * rows) as nat) by (nonlinear_arith) requires col_scanned == (y0 * w) as nat + (x * rows) as nat;
                assert(col_scanned + rows as nat <= (w * h) as nat) by (nonlinear_arith)
                    requires x < w, y0 + rows <= h, col_scanned == (y0 * w) as nat + (x * rows) as nat;
            }
            let f0 = flags[idx];
            if (f0 & zc_all) == 0 || (f0 & row_mask) == row_mask {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        crate::specs::fast_sigprop_skip_column(w, h, flags@, mag@, col_frame, x, s, rows, orientation, causal);
                        mq.ghost_stats@ = Tier1PassStatistics {
                            coefficients_scanned: (col_frame.statistics.coefficients_scanned + rows as u32) as u32,
                            ..col_frame.statistics
                        };
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                }
                x += 1;
                continue;
            }
            let mut r = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    r <= rows,
                    s < sh && x < w && y0 == 4 * s && 0 < rows && rows <= 4 && y0 + rows <= h,
                    idx == (s + 1) * fw + (x + 1),
                        idx < flags@.len(),
                    fw == w + 2,
                    col_scanned == (y0 * w) as nat + (x * rows) as nat,
                    col_scanned + rows as nat <= (w * h) as nat,
                    zero_lut@ == match orientation {
                        SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                        SubbandOrientation::Hl => ZERO_HL@,
                        SubbandOrientation::Hh => ZERO_HH@,
                    },
                    mq.mq_ok(),
                    mq.padded@ == old(mq_out).padded@,
                    mq.ghost_mq@.input == init_mq.input,
                    mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                    mq.ghost_bp@.bitplane == old(mq_out).ghost_bp@.bitplane,
                    mq.ghost_bp@.significance_propagation_complete == old(mq_out).ghost_bp@.significance_propagation_complete,
                    mq.ghost_bp@.magnitude_refinement_complete == old(mq_out).ghost_bp@.magnitude_refinement_complete,
                    mq.ghost_bp@.cleanup_complete == old(mq_out).ghost_bp@.cleanup_complete,
                    mq.ghost_bp@.bitplane < 31u16,
                    oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                    flags@.len() == old(flags)@.len(),
                    mag@.len() == old(mag)@.len(),
                    crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                    crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
                    init_ov != 0u32 ==> mq.ov_mask != 0u32,
                    stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                    col_ov != 0u32 ==> mq.ov_mask != 0u32,
                    init_ov == 0u32 ==> (
                        (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                        && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                    ),
                    mq.ov_mask == 0u32 ==> ({
                        let cur_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        crate::specs::part1_legacy_rows(col_frame, x as u16, y0 as u16, 0, rows as nat, orientation, causal, 0u8)
                            == crate::specs::part1_legacy_rows(cur_frame, x as u16, y0 as u16, r as nat, rows as nat, orientation, causal, 0u8)
                            && fast_stats_bounded(mq.ghost_stats@, col_scanned + r as nat)
                            && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + (col_scanned + r as nat) * 34nat
                    }),
                decreases rows - r,
            ))]
            while r < rows {
                let f = flags[idx];
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost cell_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    let ghost pre_cell_flags = flags@;
                    let ghost pre_cell_mag = mag@;
                }
                if (f & (1_u64 << r)) != 0 {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if mq.ov_mask == 0u32 {
                            let post_frame = crate::specs::Part1LegacyFrame {
                                statistics: Tier1PassStatistics {
                                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                                    ..cell_frame.statistics
                                },
                                ..cell_frame
                            };
                            fast_sig_cell_step(
                                w, h, pre_cell_flags, flags@, pre_cell_mag, mag@,
                                cell_frame, post_frame, x, (y0 + r) as usize, orientation, causal, false, false, mq.ghost_mq@,
                            );
                            mq.ghost_stats@ = post_frame.statistics;
                        }
                    }
                    r += 1;
                    continue;
                }
                let mut zc_bits = ((f >> (16 + 8 * r)) & 0xff) as u8;
                if causal && r == 3 {
                    zc_bits &= 0x1f;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if !(causal && r == 3) {
                        assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
                    }
                }
                if zc_bits == 0 {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if mq.ov_mask == 0u32 {
                            let post_frame = crate::specs::Part1LegacyFrame {
                                statistics: Tier1PassStatistics {
                                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                                    ..cell_frame.statistics
                                },
                                ..cell_frame
                            };
                            fast_sig_cell_step(
                                w, h, pre_cell_flags, flags@, pre_cell_mag, mag@,
                                cell_frame, post_frame, x, (y0 + r) as usize, orientation, causal, false, false, mq.ghost_mq@,
                            );
                            mq.ghost_stats@ = post_frame.statistics;
                        }
                    }
                    r += 1;
                    continue;
                }
                flags[idx] = f | (1_u64 << (4 + r));
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((y0 + r) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r < h;
                    crate::specs::fast_set_vis_preserves_plane(
                        w, h, pre_cell_flags, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s, r,
                    );
                    mq.ghost_bp@ = crate::specs::Part1LegacyBitplane {
                        significance_visited: mq.ghost_bp@.significance_visited.update(((y0 + r) * w + x) as int, true),
                        ..mq.ghost_bp@
                    };
                    fast_zero_lut_matches(orientation, zc_bits);
                }
                let cx = usize::from(zero_lut[usize::from(zc_bits)]);
                let sig = mq.decode_fast_mps(cx);
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost mid_mq = mq.ghost_mq@;
                    let ghost mid_flags = flags@;
                    let ghost mid_mag = mag@;
                    let ghost mid_plane = mq.ghost_plane@;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        mq.ghost_stats@ = Tier1PassStatistics {
                            coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                            coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                            ..cell_frame.statistics
                        };
                    }
                }
                if sig {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let _c = mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int];
                        assert(!_c.significant);
                    }
                    decode_sign_and_mark(
                        &mut mq,
                        flags,
                        mag,
                        fw,
                        idx,
                        r,
                        x,
                        y0 + r,
                        w,
                        oneplushalf,
                        causal,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        fast_mark_preserves_vis_state(
                            w, h, mid_flags, flags@, mid_mag, mag@, mid_plane, mq.ghost_plane@, mq.ghost_bp@,
                            x, (y0 + r) as usize, mq.ghost_bp@.bitplane,
                            mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int].negative,
                        );
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        let post_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        fast_sig_cell_step(
                            w, h, pre_cell_flags, flags@, pre_cell_mag, mag@,
                            cell_frame, post_frame, x, (y0 + r) as usize, orientation, causal, true, sig, mid_mq,
                        );
                    }
                }
                r += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
                reveal_with_fuel(crate::specs::part1_legacy_cleanup_rows, 2);
            }
            x += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if mq.ov_mask == 0u32 {
                let done_next: nat = (y0 + rows) as nat;
                assert(done_next == if 4 * (s + 1) <= h { (4 * (s + 1)) as nat } else { h as nat });
                assert((y0 * w) as nat + (w * rows) as nat == done_next * (w as nat)) by (nonlinear_arith)
                    requires done_next == (y0 + rows) as nat;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::part1_legacy_stripes, 2);
            reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
        }
        s += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            assert((if 4 * sh <= h { (4 * sh) as nat } else { h as nat }) == h as nat);
            assert((h as nat) * (w as nat) == (w * h) as nat) by (nonlinear_arith);
        }
    }
    *mq_out = mq;
}

/// Single-row helper for the deep-pass fast path in non-causal Magnitude Refinement (full 4-row stripe).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        r < 4,
        x < w && 4 * s + 4 <= h && idx == (s + 1) * (w + 2) + (x + 1),
        p == (4 * s + r) * w + x,
        f == flags@[idx as int],
        todo == (f & !(f >> 4u64) & 0xfu64),
        (todo & !(f >> 8u64)) == 0u64,
        *old(st16) < 94u8,
        crate::specs::fast_mq_valid(
            old(mq).padded@, old(mq).pos, old(mq).a_hi, old(mq).c, old(mq).ct,
            old(mq).ctx@.update(16int, *old(st16)), old(mq).ov_mask, old(mq).ghost_mq@,
        ),
        old(mq).ghost_bp@.bitplane < 31u16,
        half == (1u32 << (old(mq).ghost_bp@.bitplane as u32)),
        crate::specs::fast_flags_match_plane(w, h, flags@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, flags@, old(mq).ghost_plane@, old(mq).ghost_bp@),
        old(mq).ghost_bp@.significant_before[p as int] ==> (
            old(mq).ghost_plane@.coefficients[p as int].significant
            && old(mq).ghost_plane@.coefficients[p as int].legacy_bitplane
                == Some((old(mq).ghost_bp@.bitplane + 1u16) as u16)
        ),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 34nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 34nat) < u64::MAX
            && (old(mq).ghost_stats@.coefficients_scanned as nat + 1nat) <= u32::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 1nat) <= u32::MAX
            && (old(mq).ghost_stats@.refined_coefficients as nat + 1nat) <= u32::MAX
        ),
    ensures
        *final(st16) < 94u8,
        crate::specs::fast_mq_valid(
            final(mq).padded@, final(mq).pos, final(mq).a_hi, final(mq).c, final(mq).ct,
            final(mq).ctx@.update(16int, *final(st16)), final(mq).ov_mask, final(mq).ghost_mq@,
        ),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, flags@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, flags@, final(mq).ghost_plane@, final(mq).ghost_bp@),
        forall|i: int| 0 <= i < (w * h) as int && i != p as int ==>
            final(mq).ghost_plane@.coefficients[i] == old(mq).ghost_plane@.coefficients[i],
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_rows(pre_frame, x as u16, (4 * s) as u16, r as nat, 4, SubbandOrientation::Ll, false, 1u8)
                == crate::specs::part1_legacy_rows(post_frame, x as u16, (4 * s) as u16, (r + 1) as nat, 4, SubbandOrientation::Ll, false, 1u8)
                && final(mq).ghost_stats@.coefficients_scanned == (old(mq).ghost_stats@.coefficients_scanned + 1u32) as u32
                && final(mq).ghost_stats@.coding_symbols as nat <= old(mq).ghost_stats@.coding_symbols as nat + 1nat
                && final(mq).ghost_stats@.newly_significant == old(mq).ghost_stats@.newly_significant
                && final(mq).ghost_stats@.refined_coefficients as nat <= old(mq).ghost_stats@.refined_coefficients as nat + 1nat
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 34u64
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn magref_deep_row(
    mq: &mut FastMq<'_>,
    st16: &mut u8,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] flags: &[u64],
    mag: &mut [u32],
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] idx: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] x: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] s: usize,
    r: usize,
    p: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] f: u64,
    todo: u64,
    half: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost y0 = 4 * s;
        let ghost cell_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
        let ghost pre_cell_mag = mag@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
        let ru: u64 = r as u64;
        assert(
            (((todo & (1u64 << ru)) != 0u64) == ((f & (1u64 << ru)) != 0u64 && (f & (1u64 << (4u64 + ru))) == 0u64))
            && (((todo & (1u64 << ru)) != 0u64) ==> (f & (1u64 << (8u64 + ru))) != 0u64)
        ) by (bit_vector)
            requires ru < 4u64,
                todo == (f & !(f >> 4u64) & 0xfu64),
                (todo & !(f >> 8u64)) == 0u64;
    }
    if (todo & (1_u64 << r)) != 0 {
        let bit = mq.decode_branchless_cx16(st16);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y0 + r) * w + x < w * h && w * h <= 4096) by (nonlinear_arith)
                requires x < w, y0 + r < h, w * h <= 4096;
        }
        let m = mag[p];
        mag[p] = if bit {
            m.wrapping_add(half)
        } else {
            m.wrapping_sub(half)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let _v = cell_frame.state.significance_visited[p as int];
            let _c = cell_frame.plane.coefficients[p as int];
            assert(cell_frame.state.significant_before[p as int]);
            assert((f | (1u64 << ((8 + r) as u64))) == f) by (bit_vector)
                requires (r as u64) < 4u64, (f & (1u64 << (8u64 + (r as u64)))) != 0u64;
            assert(flags@ == flags@.update(idx as int, f | (1u64 << ((8 + r) as u64)))) by {
                assert(flags@ =~= flags@.update(idx as int, f | (1u64 << ((8 + r) as u64))));
            }
            crate::specs::fast_magref_cell_preserves_plane(
                w, h, flags@, flags@, pre_cell_mag, mag@,
                cell_frame.plane, x, s, r, cell_frame.state.bitplane, bit,
            );
            let refined = crate::specs::part1_legacy_refine(
                cell_frame.plane, x as u16, (y0 + r) as u16, cell_frame.state.bitplane, bit,
            );
            mq.ghost_plane@ = refined.1;
            reveal(crate::specs::part1_legacy_refine);
            fast_magref_preserves_vis_state(
                w, h, flags@, flags@, cell_frame.plane, mq.ghost_plane@, cell_frame.state, x, s, r,
            );
            if mq.ov_mask == 0u32 {
                fast_mag_cell_step(
                    w, h, flags@, pre_cell_mag, cell_frame, mq.ghost_mq@,
                    x, (y0 + r) as usize, false, true, 16usize, bit,
                );
                mq.ghost_stats@ = Tier1PassStatistics {
                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                    coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                    refined_coefficients: (cell_frame.statistics.refined_coefficients + 1u32) as u32,
                    ..cell_frame.statistics
                };
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
            }
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            if mq.ov_mask == 0u32 {
                fast_mag_cell_step(
                    w, h, flags@, pre_cell_mag, cell_frame, mq.ghost_mq@,
                    x, (y0 + r) as usize, false, false, 16usize, false,
                );
                mq.ghost_stats@ = Tier1PassStatistics {
                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                    ..cell_frame.statistics
                };
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
            }
        }
    }
}

/// Single-row helper for the first-refinement path in non-causal Magnitude Refinement (full 4-row stripe).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        r < 4,
        x < w && 4 * s + 4 <= h && idx == (s + 1) * (w + 2) + (x + 1),
        p == (4 * s + r) * w + x,
        *old(f_cur) == old(flags)@[idx as int],
        todo == (*old(f_cur) & !(*old(f_cur) >> 4u64) & 0xfu64),
        old(mq).mq_ok(),
        old(mq).ghost_bp@.bitplane < 31u16,
        half == (1u32 << (old(mq).ghost_bp@.bitplane as u32)),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, old(flags)@, old(mq).ghost_plane@, old(mq).ghost_bp@),
        old(mq).ghost_bp@.significant_before[p as int] ==> (
            old(mq).ghost_plane@.coefficients[p as int].significant
            && old(mq).ghost_plane@.coefficients[p as int].legacy_bitplane
                == Some((old(mq).ghost_bp@.bitplane + 1u16) as u16)
        ),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 34nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 34nat) < u64::MAX
            && (old(mq).ghost_stats@.coefficients_scanned as nat + 1nat) <= u32::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 1nat) <= u32::MAX
            && (old(mq).ghost_stats@.refined_coefficients as nat + 1nat) <= u32::MAX
        ),
    ensures
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        *final(f_cur) == final(flags)@[idx as int],
        todo == (*final(f_cur) & !(*final(f_cur) >> 4u64) & 0xfu64),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, final(flags)@, final(mq).ghost_plane@, final(mq).ghost_bp@),
        forall|i: int| 0 <= i < (w * h) as int && i != p as int ==>
            final(mq).ghost_plane@.coefficients[i] == old(mq).ghost_plane@.coefficients[i],
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_rows(pre_frame, x as u16, (4 * s) as u16, r as nat, 4, SubbandOrientation::Ll, false, 1u8)
                == crate::specs::part1_legacy_rows(post_frame, x as u16, (4 * s) as u16, (r + 1) as nat, 4, SubbandOrientation::Ll, false, 1u8)
                && final(mq).ghost_stats@.coefficients_scanned == (old(mq).ghost_stats@.coefficients_scanned + 1u32) as u32
                && final(mq).ghost_stats@.coding_symbols as nat <= old(mq).ghost_stats@.coding_symbols as nat + 1nat
                && final(mq).ghost_stats@.newly_significant == old(mq).ghost_stats@.newly_significant
                && final(mq).ghost_stats@.refined_coefficients as nat <= old(mq).ghost_stats@.refined_coefficients as nat + 1nat
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 34u64
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn magref_general_row_noncausal(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    f_cur: &mut u64,
    idx: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] x: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] s: usize,
    r: usize,
    p: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] w: usize,
    todo: u64,
    half: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost y0 = 4 * s;
        let ghost cell_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
        let ghost pre_cell_flags = flags@;
        let ghost pre_cell_mag = mag@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
        let ru: u64 = r as u64;
        let fc = *f_cur;
        assert(((todo & (1u64 << ru)) != 0u64) == ((fc & (1u64 << ru)) != 0u64 && (fc & (1u64 << (4u64 + ru))) == 0u64)) by (bit_vector)
            requires ru < 4u64, todo == (fc & !(fc >> 4u64) & 0xfu64);
    }
    if (todo & (1_u64 << r)) != 0 {
        let f_val = *f_cur;
        let refined = (f_val & (1_u64 << (8 + r))) != 0;
        let cx: usize = if refined {
            16
        } else {
            let zc_bits = ((f_val >> (16 + 8 * r)) & 0xff) as u8;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
            }
            if zc_bits != 0 { 15 } else { 14 }
        };
        let bit = mq.decode_branchless(cx);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y0 + r) * w + x < w * h && w * h <= 4096) by (nonlinear_arith)
                requires x < w, y0 + r < h, w * h <= 4096;
        }
        let m = mag[p];
        mag[p] = if bit {
            m.wrapping_add(half)
        } else {
            m.wrapping_sub(half)
        };
        if !refined {
            *f_cur = f_val | (1_u64 << (8 + r));
            flags[idx] = *f_cur;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let _v = cell_frame.state.significance_visited[p as int];
            let _c = cell_frame.plane.coefficients[p as int];
            assert(cell_frame.state.significant_before[p as int]);
            let f_old = pre_cell_flags[idx as int];
            let f_new = *f_cur;
            let ru: u64 = r as u64;
            assert(f_new == (f_old | (1u64 << (8u64 + ru)))
                && (f_new & !(f_new >> 4u64) & 0xfu64) == todo) by (bit_vector)
                requires ru < 4u64,
                    refined == ((f_old & (1u64 << (8u64 + ru))) != 0u64),
                    f_new == (if refined { f_old } else { f_old | (1u64 << (8u64 + ru)) }),
                    todo == (f_old & !(f_old >> 4u64) & 0xfu64);
            assert(flags@ == pre_cell_flags.update(idx as int, f_old | (1u64 << ((8 + r) as u64)))) by {
                assert(flags@ =~= pre_cell_flags.update(idx as int, f_old | (1u64 << ((8 + r) as u64))));
            }
            crate::specs::fast_magref_cell_preserves_plane(
                w, h, pre_cell_flags, flags@, pre_cell_mag, mag@,
                cell_frame.plane, x, s, r, cell_frame.state.bitplane, bit,
            );
            let ref_res = crate::specs::part1_legacy_refine(
                cell_frame.plane, x as u16, (y0 + r) as u16, cell_frame.state.bitplane, bit,
            );
            mq.ghost_plane@ = ref_res.1;
            reveal(crate::specs::part1_legacy_refine);
            fast_magref_preserves_vis_state(
                w, h, pre_cell_flags, flags@, cell_frame.plane, mq.ghost_plane@, cell_frame.state, x, s, r,
            );
            if mq.ov_mask == 0u32 {
                fast_mag_cell_step(
                    w, h, pre_cell_flags, pre_cell_mag, cell_frame, mq.ghost_mq@,
                    x, (y0 + r) as usize, false, true, cx, bit,
                );
                mq.ghost_stats@ = Tier1PassStatistics {
                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                    coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                    refined_coefficients: (cell_frame.statistics.refined_coefficients + 1u32) as u32,
                    ..cell_frame.statistics
                };
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
            }
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            if mq.ov_mask == 0u32 {
                fast_mag_cell_step(
                    w, h, pre_cell_flags, pre_cell_mag, cell_frame, mq.ghost_mq@,
                    x, (y0 + r) as usize, false, false, 16usize, false,
                );
                mq.ghost_stats@ = Tier1PassStatistics {
                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                    ..cell_frame.statistics
                };
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
            }
        }
    }
}

/// Magnitude Refinement pass with single-load column skip, shifted `oneplushalf` `u32` update,
/// and deep-pass fast path with pass-hoisted context-16 state register (`st16`).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(mq_out).mq_ok(),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq_out).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, old(flags)@, old(mq_out).ghost_plane@, old(mq_out).ghost_bp@),
        old(mq_out).ghost_bp@.bitplane < 30u16,
        half == (1u32 << (old(mq_out).ghost_bp@.bitplane as u32)),
        old(mq_out).ghost_stats@ == crate::specs::tier1_statistics_zero(),
        forall|i: int| 0 <= i < (w * h) as int && old(mq_out).ghost_bp@.significant_before[i] ==> (
            old(mq_out).ghost_plane@.coefficients[i].significant
            && old(mq_out).ghost_plane@.coefficients[i].legacy_bitplane == Some((old(mq_out).ghost_bp@.bitplane + 1u16) as u16)
        ),
        old(mq_out).ov_mask == 0u32 ==> (
            (old(mq_out).ghost_mq@.work_units as nat + (w * h) as nat * 34nat) <= old(mq_out).ghost_mq@.maximum_work_units as nat
            && (old(mq_out).ghost_mq@.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
        ),
    ensures
        final(mq_out).mq_ok(),
        final(mq_out).padded@ == old(mq_out).padded@,
        final(mq_out).ghost_mq@.input == old(mq_out).ghost_mq@.input,
        final(mq_out).ghost_mq@.maximum_work_units == old(mq_out).ghost_mq@.maximum_work_units,
        final(mq_out).ghost_bp@ == old(mq_out).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq_out).ghost_plane@),
        crate::specs::fast_vis_match_state(w, h, final(flags)@, final(mq_out).ghost_plane@, final(mq_out).ghost_bp@),
        old(mq_out).ov_mask != 0u32 ==> final(mq_out).ov_mask != 0u32,
        final(mq_out).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq_out).ghost_plane@,
                state: old(mq_out).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq_out).ghost_mq@),
                statistics: old(mq_out).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq_out).ghost_plane@,
                state: final(mq_out).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq_out).ghost_mq@),
                statistics: final(mq_out).ghost_stats@,
            };
            crate::specs::part1_legacy_stripes(pre_frame, 0, w as u16, h as u16, SubbandOrientation::Ll, causal, 1u8)
                == (Ok::<(), crate::DecodeError>(()), post_frame)
                && fast_stats_bounded(final(mq_out).ghost_stats@, (w * h) as nat)
                && final(mq_out).ghost_mq@.work_units <= old(mq_out).ghost_mq@.work_units + ((w * h) * 34) as u64
        }),
))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn pass_magref(
    mq_out: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    w: usize,
    h: usize,
    causal: bool,
    half: u32,
) {
    let mut mq = *mq_out;
    let fw = w + 2;
    let full_stripes = h / 4;
    #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
    let mut st16 = mq.ctx[16];
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_mq = mq.ghost_mq@;
        let ghost init_ov = mq.ov_mask;
        let ghost init_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(mq.ctx@.update(16int, st16) =~= mq.ctx@);
        assert(0nat * (w as nat) == 0nat) by (nonlinear_arith);
        assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h && (ty / 4) >= 0int
            && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] implies (
                mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                    == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
            ) by {
            assert(ty * (w as int) + tx < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h;
        }
    }
    let mut s = 0_usize;
    if !causal {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                !causal,
                s <= full_stripes,
                full_stripes == h / 4,
                sh == (h + 3) / 4,
                fw == w + 2,
                st16 < 94u8,
                crate::specs::fast_mq_valid(
                    mq.padded@, mq.pos, mq.a_hi, mq.c, mq.ct,
                    mq.ctx@.update(16int, st16), mq.ov_mask, mq.ghost_mq@,
                ),
                mq.padded@ == old(mq_out).padded@,
                mq.ghost_mq@.input == init_mq.input,
                mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                mq.ghost_bp@ == old(mq_out).ghost_bp@,
                mq.ghost_bp@.bitplane < 31u16,
                half == (1u32 << (mq.ghost_bp@.bitplane as u32)),
                flags@.len() == old(flags)@.len(),
                mag@.len() == old(mag)@.len(),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
                forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h && (ty / 4) >= s as int
                    && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] ==> (
                        mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                        && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                            == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
                    ),
                init_ov != 0u32 ==> mq.ov_mask != 0u32,
                init_ov == 0u32 ==> (
                    (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                    && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                ),
                mq.ov_mask == 0u32 ==> ({
                    let done_rows: nat = (4 * s) as nat;
                    let cur_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    crate::specs::part1_legacy_stripes(init_frame, 0, w as u16, h as u16, SubbandOrientation::Ll, false, 1u8)
                        == crate::specs::part1_legacy_stripes(cur_frame, done_rows, w as u16, h as u16, SubbandOrientation::Ll, false, 1u8)
                        && fast_stats_bounded(mq.ghost_stats@, done_rows * (w as nat))
                        && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + done_rows * (w as nat) * 34nat
                }),
            decreases full_stripes - s,
        ))]
        while s < full_stripes {
            let y0 = 4 * s;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                    requires s < full_stripes, full_stripes == h / 4, h <= 4096, fw == w + 2, w <= 4096;
                assert(y0 + 4 <= h);
                assert(
                    y0 * w + w == (y0 + 1) * w
                    && y0 * w + 2 * w == (y0 + 2) * w
                    && y0 * w + 3 * w == (y0 + 3) * w
                    && y0 * w + 4 * w == (y0 + 4) * w
                    && (y0 + 4) * w <= w * h && w * h <= 4096
                ) by (nonlinear_arith)
                    requires y0 + 4 <= h, w * h <= 4096;
            }
            let row_base = (s + 1) * fw + 1;
            let m0 = y0 * w;
            let m1 = m0 + w;
            let m2 = m1 + w;
            let m3 = m2 + w;
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, (w - 1) as usize, s);
            }
            if row_base + w > flags.len() || m3 + w > mag.len() {
                break;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost stripe_ov = mq.ov_mask;
                let ghost stripe_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((y0 * w) as nat + (w * 4) as nat == ((y0 + 4) * w) as nat) by (nonlinear_arith);
                assert(((y0 + 4) * w) as nat <= (w * h) as nat) by (nonlinear_arith) requires y0 + 4 <= h;
            }
            let mut x = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    !causal,
                    s < full_stripes,
                    full_stripes == h / 4,
                    x <= w,
                    y0 == 4 * s,
                    y0 + 4 <= h,
                    row_base == (s + 1) * fw + 1,
                    m0 == y0 * w && m1 == m0 + w && m2 == m1 + w && m3 == m2 + w,
                    m1 == (y0 + 1) * w && m2 == (y0 + 2) * w && m3 == (y0 + 3) * w,
                    m3 + w <= w * h,
                    fw == w + 2,
                    st16 < 94u8,
                    crate::specs::fast_mq_valid(
                        mq.padded@, mq.pos, mq.a_hi, mq.c, mq.ct,
                        mq.ctx@.update(16int, st16), mq.ov_mask, mq.ghost_mq@,
                    ),
                    mq.padded@ == old(mq_out).padded@,
                    mq.ghost_mq@.input == init_mq.input,
                    mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                    mq.ghost_bp@ == old(mq_out).ghost_bp@,
                    mq.ghost_bp@.bitplane < 31u16,
                    half == (1u32 << (mq.ghost_bp@.bitplane as u32)),
                    flags@.len() == old(flags)@.len(),
                    mag@.len() == old(mag)@.len(),
                    crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                    crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
                    forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
                        && ((ty / 4) > s as int || ((ty / 4) == s as int && tx >= x as int))
                        && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] ==> (
                            mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                            && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                                == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
                        ),
                    init_ov != 0u32 ==> mq.ov_mask != 0u32,
                    stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                    init_ov == 0u32 ==> (
                        (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                        && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                    ),
                    mq.ov_mask == 0u32 ==> ({
                        let scanned: nat = (y0 * w) as nat + (x * 4) as nat;
                        let cur_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        crate::specs::part1_legacy_columns(stripe_frame, 0, y0 as u16, 4, w as u16, SubbandOrientation::Ll, false, 1u8)
                            == crate::specs::part1_legacy_columns(cur_frame, x as nat, y0 as u16, 4, w as u16, SubbandOrientation::Ll, false, 1u8)
                            && fast_stats_bounded(mq.ghost_stats@, scanned)
                            && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + scanned * 34nat
                    }),
                decreases w - x,
            ))]
            while x < w {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::specs::fast_idx_bounds(w, h, x, s);
                    assert(row_base + x == (s + 1) * fw + (x + 1));
                }
                let idx = row_base + x;
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost col_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    let ghost col_scanned: nat = (y0 * w) as nat + (x * 4) as nat;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(col_scanned + 4nat == (y0 * w) as nat + ((x + 1) * 4) as nat) by (nonlinear_arith)
                        requires col_scanned == (y0 * w) as nat + (x * 4) as nat;
                    assert(col_scanned + 4nat <= (w * h) as nat) by (nonlinear_arith)
                        requires x < w, y0 + 4 <= h, col_scanned == (y0 * w) as nat + (x * 4) as nat;
                }
                let f = flags[idx];
                let todo = f & !(f >> 4) & 0xf;
                if todo == 0 {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if mq.ov_mask == 0u32 {
                            crate::specs::fast_magref_skip_column(w, h, flags@, mag@, col_frame, x, s, 4, false);
                            mq.ghost_stats@ = Tier1PassStatistics {
                                coefficients_scanned: (col_frame.statistics.coefficients_scanned + 4u32) as u32,
                                ..col_frame.statistics
                            };
                        }
                        reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                    }
                    x += 1;
                    continue;
                }
                let p0 = m0 + x;
                let p1 = m1 + x;
                let p2 = m2 + x;
                let p3 = m3 + x;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(p0 < p1 && p1 < p2 && p2 < p3 && p3 < w * h);
                    let _sb0 = mq.ghost_bp@.significant_before[p0 as int];
                    let _sb1 = mq.ghost_bp@.significant_before[p1 as int];
                    let _sb2 = mq.ghost_bp@.significant_before[p2 as int];
                    let _sb3 = mq.ghost_bp@.significant_before[p3 as int];
                }
                if (todo & !(f >> 8)) == 0 {
                    magref_deep_row(
                        &mut mq,
                        &mut st16,
                        flags,
                        mag,
                        idx,
                        x,
                        s,
                        0,
                        p0,
                        w,
                        f,
                        todo,
                        half,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    magref_deep_row(
                        &mut mq,
                        &mut st16,
                        flags,
                        mag,
                        idx,
                        x,
                        s,
                        1,
                        p1,
                        w,
                        f,
                        todo,
                        half,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    magref_deep_row(
                        &mut mq,
                        &mut st16,
                        flags,
                        mag,
                        idx,
                        x,
                        s,
                        2,
                        p2,
                        w,
                        f,
                        todo,
                        half,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    magref_deep_row(
                        &mut mq,
                        &mut st16,
                        flags,
                        mag,
                        idx,
                        x,
                        s,
                        3,
                        p3,
                        w,
                        f,
                        todo,
                        half,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                } else {
                    mq.ctx[16] = st16;
                    let mut f_cur = f;
                    magref_general_row_noncausal(
                        &mut mq,
                        flags,
                        mag,
                        &mut f_cur,
                        idx,
                        x,
                        s,
                        0,
                        p0,
                        w,
                        todo,
                        half,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    magref_general_row_noncausal(
                        &mut mq,
                        flags,
                        mag,
                        &mut f_cur,
                        idx,
                        x,
                        s,
                        1,
                        p1,
                        w,
                        todo,
                        half,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    magref_general_row_noncausal(
                        &mut mq,
                        flags,
                        mag,
                        &mut f_cur,
                        idx,
                        x,
                        s,
                        2,
                        p2,
                        w,
                        todo,
                        half,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    magref_general_row_noncausal(
                        &mut mq,
                        flags,
                        mag,
                        &mut f_cur,
                        idx,
                        x,
                        s,
                        3,
                        p3,
                        w,
                        todo,
                        half,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    st16 = mq.ctx[16];
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(mq.ctx@.update(16int, st16) =~= mq.ctx@);
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
                        && ((ty / 4) > s as int || ((ty / 4) == s as int && tx >= (x + 1) as int))
                        && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] implies (
                            mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                            && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                                == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
                        ) by {
                        let ti = ty * (w as int) + tx;
                        assert(ti < w * h) by (nonlinear_arith)
                            requires 0 <= tx < w, 0 <= ty < h, ti == ty * (w as int) + tx;
                        if ti == p0 as int {
                            crate::specs::compact_coordinate_injective(w, tx, ty, x as int, y0 as int);
                            assert(false);
                        }
                        if ti == p1 as int {
                            crate::specs::compact_coordinate_injective(w, tx, ty, x as int, (y0 + 1) as int);
                            assert(false);
                        }
                        if ti == p2 as int {
                            crate::specs::compact_coordinate_injective(w, tx, ty, x as int, (y0 + 2) as int);
                            assert(false);
                        }
                        if ti == p3 as int {
                            crate::specs::compact_coordinate_injective(w, tx, ty, x as int, (y0 + 3) as int);
                            assert(false);
                        }
                    }
                    reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                    reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
                }
                x += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if mq.ov_mask == 0u32 {
                    assert((y0 * w) as nat + (w * 4) as nat == (4 * (s + 1)) as nat * (w as nat)) by (nonlinear_arith)
                        requires y0 == 4 * s;
                }
                reveal_with_fuel(crate::specs::part1_legacy_stripes, 2);
                reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
            }
            s += 1;
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= sh,
            sh == (h + 3) / 4,
            fw == w + 2,
            st16 < 94u8,
            crate::specs::fast_mq_valid(
                mq.padded@, mq.pos, mq.a_hi, mq.c, mq.ct,
                mq.ctx@.update(16int, st16), mq.ov_mask, mq.ghost_mq@,
            ),
            mq.padded@ == old(mq_out).padded@,
            mq.ghost_mq@.input == init_mq.input,
            mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
            mq.ghost_bp@ == old(mq_out).ghost_bp@,
            mq.ghost_bp@.bitplane < 31u16,
            half == (1u32 << (mq.ghost_bp@.bitplane as u32)),
            flags@.len() == old(flags)@.len(),
            mag@.len() == old(mag)@.len(),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
            crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
            forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h && (ty / 4) >= s as int
                && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] ==> (
                    mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                    && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                        == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
                ),
            init_ov != 0u32 ==> mq.ov_mask != 0u32,
            init_ov == 0u32 ==> (
                (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
            ),
            mq.ov_mask == 0u32 ==> ({
                let done_rows: nat = if 4 * s <= h { (4 * s) as nat } else { h as nat };
                let cur_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                crate::specs::part1_legacy_stripes(init_frame, 0, w as u16, h as u16, SubbandOrientation::Ll, causal, 1u8)
                    == crate::specs::part1_legacy_stripes(cur_frame, done_rows, w as u16, h as u16, SubbandOrientation::Ll, causal, 1u8)
                    && fast_stats_bounded(mq.ghost_stats@, done_rows * (w as nat))
                    && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + done_rows * (w as nat) * 34nat
            }),
        decreases sh - s,
    ))]
    while s < sh {
        let y0 = 4 * s;
        let rem = h - y0;
        let rows = if rem < 4 { rem } else { 4 };
        let row_mask: u64 = if rows == 4 {
            0xf
        } else if rows == 3 {
            0x7
        } else if rows == 2 {
            0x3
        } else {
            0x1
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < sh, sh == (h + 3) / 4, h <= 4096, fw == w + 2, w <= 4096;
        }
        let row_base = (s + 1) * fw + 1;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost stripe_ov = mq.ov_mask;
            let ghost stripe_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y0 * w) as nat + (w * rows) as nat == ((y0 + rows) * w) as nat) by (nonlinear_arith);
            assert(((y0 + rows) * w) as nat <= (w * h) as nat) by (nonlinear_arith) requires y0 + rows <= h;
        }
        let mut x = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < sh,
                x <= w,
                y0 == 4 * s,
                rows == if h - y0 < 4 { h - y0 } else { 4 },
                0 < rows && rows <= 4 && y0 + rows <= h,
                row_mask == if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 },
                row_base == (s + 1) * fw + 1,
                fw == w + 2,
                st16 < 94u8,
                crate::specs::fast_mq_valid(
                    mq.padded@, mq.pos, mq.a_hi, mq.c, mq.ct,
                    mq.ctx@.update(16int, st16), mq.ov_mask, mq.ghost_mq@,
                ),
                mq.padded@ == old(mq_out).padded@,
                mq.ghost_mq@.input == init_mq.input,
                mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                mq.ghost_bp@ == old(mq_out).ghost_bp@,
                mq.ghost_bp@.bitplane < 31u16,
                half == (1u32 << (mq.ghost_bp@.bitplane as u32)),
                flags@.len() == old(flags)@.len(),
                mag@.len() == old(mag)@.len(),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
                forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
                    && ((ty / 4) > s as int || ((ty / 4) == s as int && tx >= x as int))
                    && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] ==> (
                        mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                        && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                            == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
                    ),
                init_ov != 0u32 ==> mq.ov_mask != 0u32,
                stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                init_ov == 0u32 ==> (
                    (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                    && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                ),
                mq.ov_mask == 0u32 ==> ({
                    let scanned: nat = (y0 * w) as nat + (x * rows) as nat;
                    let cur_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    crate::specs::part1_legacy_columns(stripe_frame, 0, y0 as u16, rows as nat, w as u16, SubbandOrientation::Ll, causal, 1u8)
                        == crate::specs::part1_legacy_columns(cur_frame, x as nat, y0 as u16, rows as nat, w as u16, SubbandOrientation::Ll, causal, 1u8)
                        && fast_stats_bounded(mq.ghost_stats@, scanned)
                        && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + scanned * 34nat
                }),
            decreases w - x,
        ))]
        while x < w {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(row_base + x == (s + 1) * fw + (x + 1));
            }
            let idx = row_base + x;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost col_ov = mq.ov_mask;
                let ghost col_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                let ghost col_scanned: nat = (y0 * w) as nat + (x * rows) as nat;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(col_scanned + rows as nat == (y0 * w) as nat + ((x + 1) * rows) as nat) by (nonlinear_arith) requires col_scanned == (y0 * w) as nat + (x * rows) as nat;
                assert(col_scanned + rows as nat <= (w * h) as nat) by (nonlinear_arith)
                    requires x < w, y0 + rows <= h, col_scanned == (y0 * w) as nat + (x * rows) as nat;
            }
            let f = flags[idx];
            let todo = f & !(f >> 4) & row_mask;
            if todo == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        crate::specs::fast_magref_skip_column(w, h, flags@, mag@, col_frame, x, s, rows, causal);
                        mq.ghost_stats@ = Tier1PassStatistics {
                            coefficients_scanned: (col_frame.statistics.coefficients_scanned + rows as u32) as u32,
                            ..col_frame.statistics
                        };
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                }
                x += 1;
                continue;
            }
            if (todo & !(f >> 8)) == 0 {
                // Deep-pass fast path: every active row in this column is already refined (ctx 16, hoisted st16, no flags writes).
                let mut r = 0_usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        r <= rows,
                        s < sh && x < w && y0 == 4 * s && 0 < rows && rows <= 4 && y0 + rows <= h,
                        idx == (s + 1) * fw + (x + 1),
                        idx < flags@.len(),
                        fw == w + 2,
                        f == flags@[idx as int],
                        row_mask == if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 },
                        todo == (f & !(f >> 4u64) & row_mask),
                        (todo & !(f >> 8u64)) == 0u64,
                        col_scanned == (y0 * w) as nat + (x * rows) as nat,
                        col_scanned + rows as nat <= (w * h) as nat,
                        st16 < 94u8,
                        crate::specs::fast_mq_valid(
                            mq.padded@, mq.pos, mq.a_hi, mq.c, mq.ct,
                            mq.ctx@.update(16int, st16), mq.ov_mask, mq.ghost_mq@,
                        ),
                        mq.padded@ == old(mq_out).padded@,
                        mq.ghost_mq@.input == init_mq.input,
                        mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                        mq.ghost_bp@ == old(mq_out).ghost_bp@,
                        mq.ghost_bp@.bitplane < 31u16,
                        half == (1u32 << (mq.ghost_bp@.bitplane as u32)),
                        flags@.len() == old(flags)@.len(),
                        mag@.len() == old(mag)@.len(),
                        crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                        crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
                        forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
                            && ((ty / 4) > s as int || ((ty / 4) == s as int && (tx > x as int || (tx == x as int && (ty % 4) >= r as int))))
                            && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] ==> (
                                mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                                && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                                    == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
                            ),
                        init_ov != 0u32 ==> mq.ov_mask != 0u32,
                        stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                        col_ov != 0u32 ==> mq.ov_mask != 0u32,
                        init_ov == 0u32 ==> (
                            (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                            && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                        ),
                        mq.ov_mask == 0u32 ==> ({
                            let cur_frame = crate::specs::Part1LegacyFrame {
                                plane: mq.ghost_plane@,
                                state: mq.ghost_bp@,
                                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                                statistics: mq.ghost_stats@,
                            };
                            crate::specs::part1_legacy_rows(col_frame, x as u16, y0 as u16, 0, rows as nat, SubbandOrientation::Ll, causal, 1u8)
                                == crate::specs::part1_legacy_rows(cur_frame, x as u16, y0 as u16, r as nat, rows as nat, SubbandOrientation::Ll, causal, 1u8)
                                && fast_stats_bounded(mq.ghost_stats@, col_scanned + r as nat)
                                && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + (col_scanned + r as nat) * 34nat
                        }),
                    decreases rows - r,
                ))]
                while r < rows {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! {
                        let ghost cell_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        let ghost pre_cell_mag = mag@;
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let ru: u64 = r as u64;
                        let rowsu: u64 = rows as u64;
                        assert(
                            (((todo & (1u64 << ru)) != 0u64) == ((f & (1u64 << ru)) != 0u64 && (f & (1u64 << (4u64 + ru))) == 0u64))
                            && (((todo & (1u64 << ru)) != 0u64) ==> (f & (1u64 << (8u64 + ru))) != 0u64)
                        ) by (bit_vector)
                            requires ru < rowsu, rowsu <= 4u64,
                                row_mask == (if rowsu == 4u64 { 0xfu64 } else if rowsu == 3u64 { 0x7u64 } else if rowsu == 2u64 { 0x3u64 } else { 0x1u64 }),
                                todo == (f & !(f >> 4u64) & row_mask),
                                (todo & !(f >> 8u64)) == 0u64;
                    }
                    if (todo & (1_u64 << r)) != 0 {
                        let bit = mq.decode_branchless_cx16(&mut st16);
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert((y0 + r) * w + x < w * h && w * h <= 4096) by (nonlinear_arith)
                                requires x < w, y0 + r < h, w * h <= 4096;
                        }
                        let p = (y0 + r) * w + x;
                        let m = mag[p];
                        mag[p] = if bit {
                            m.wrapping_add(half)
                        } else {
                            m.wrapping_sub(half)
                        };
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            let _v = cell_frame.state.significance_visited[p as int];
                            let _c = cell_frame.plane.coefficients[p as int];
                            assert(cell_frame.state.significant_before[p as int]);
                            assert((f | (1u64 << ((8 + r) as u64))) == f) by (bit_vector)
                                requires (r as u64) < 4u64, (f & (1u64 << (8u64 + (r as u64)))) != 0u64;
                            assert(flags@ == flags@.update(idx as int, f | (1u64 << ((8 + r) as u64)))) by {
                                assert(flags@ =~= flags@.update(idx as int, f | (1u64 << ((8 + r) as u64))));
                            }
                            crate::specs::fast_magref_cell_preserves_plane(
                                w, h, flags@, flags@, pre_cell_mag, mag@,
                                cell_frame.plane, x, s, r, cell_frame.state.bitplane, bit,
                            );
                            let refined = crate::specs::part1_legacy_refine(
                                cell_frame.plane, x as u16, (y0 + r) as u16, cell_frame.state.bitplane, bit,
                            );
                            mq.ghost_plane@ = refined.1;
                            reveal(crate::specs::part1_legacy_refine);
                            fast_magref_preserves_vis_state(
                                w, h, flags@, flags@, cell_frame.plane, mq.ghost_plane@, cell_frame.state, x, s, r,
                            );
                            assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
                                && ((ty / 4) > s as int || ((ty / 4) == s as int && (tx > x as int || (tx == x as int && (ty % 4) >= (r + 1) as int))))
                                && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] implies (
                                    mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                                    && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                                        == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
                                ) by {
                                if ty * (w as int) + tx == p as int {
                                    crate::specs::compact_coordinate_injective(w, tx, ty, x as int, (y0 + r) as int);
                                    assert(false);
                                }
                            }
                            if mq.ov_mask == 0u32 {
                                fast_mag_cell_step(
                                    w, h, flags@, pre_cell_mag, cell_frame, mq.ghost_mq@,
                                    x, (y0 + r) as usize, causal, true, 16usize, bit,
                                );
                                mq.ghost_stats@ = Tier1PassStatistics {
                                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                                    coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                                    refined_coefficients: (cell_frame.statistics.refined_coefficients + 1u32) as u32,
                                    ..cell_frame.statistics
                                };
                            }
                        }
                    } else {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            if mq.ov_mask == 0u32 {
                                fast_mag_cell_step(
                                    w, h, flags@, pre_cell_mag, cell_frame, mq.ghost_mq@,
                                    x, (y0 + r) as usize, causal, false, 16usize, false,
                                );
                                mq.ghost_stats@ = Tier1PassStatistics {
                                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                                    ..cell_frame.statistics
                                };
                            }
                        }
                    }
                    r += 1;
                }
            } else {
                mq.ctx[16] = st16;
                let mut f_cur = f;
                let mut r = 0_usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        r <= rows,
                        s < sh && x < w && y0 == 4 * s && 0 < rows && rows <= 4 && y0 + rows <= h,
                        idx == (s + 1) * fw + (x + 1),
                        idx < flags@.len(),
                        fw == w + 2,
                        f_cur == flags@[idx as int],
                        row_mask == if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 },
                        todo == (f_cur & !(f_cur >> 4u64) & row_mask),
                        col_scanned == (y0 * w) as nat + (x * rows) as nat,
                        col_scanned + rows as nat <= (w * h) as nat,
                        mq.mq_ok(),
                        mq.padded@ == old(mq_out).padded@,
                        mq.ghost_mq@.input == init_mq.input,
                        mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                        mq.ghost_bp@ == old(mq_out).ghost_bp@,
                        mq.ghost_bp@.bitplane < 31u16,
                        half == (1u32 << (mq.ghost_bp@.bitplane as u32)),
                        flags@.len() == old(flags)@.len(),
                        mag@.len() == old(mag)@.len(),
                        crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                        crate::specs::fast_vis_match_state(w, h, flags@, mq.ghost_plane@, mq.ghost_bp@),
                        forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
                            && ((ty / 4) > s as int || ((ty / 4) == s as int && (tx > x as int || (tx == x as int && (ty % 4) >= r as int))))
                            && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] ==> (
                                mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                                && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                                    == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
                            ),
                        init_ov != 0u32 ==> mq.ov_mask != 0u32,
                        stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                        col_ov != 0u32 ==> mq.ov_mask != 0u32,
                        init_ov == 0u32 ==> (
                            (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                            && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                        ),
                        mq.ov_mask == 0u32 ==> ({
                            let cur_frame = crate::specs::Part1LegacyFrame {
                                plane: mq.ghost_plane@,
                                state: mq.ghost_bp@,
                                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                                statistics: mq.ghost_stats@,
                            };
                            crate::specs::part1_legacy_rows(col_frame, x as u16, y0 as u16, 0, rows as nat, SubbandOrientation::Ll, causal, 1u8)
                                == crate::specs::part1_legacy_rows(cur_frame, x as u16, y0 as u16, r as nat, rows as nat, SubbandOrientation::Ll, causal, 1u8)
                                && fast_stats_bounded(mq.ghost_stats@, col_scanned + r as nat)
                                && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + (col_scanned + r as nat) * 34nat
                        }),
                    decreases rows - r,
                ))]
                while r < rows {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! {
                        let ghost cell_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        let ghost pre_cell_flags = flags@;
                        let ghost pre_cell_mag = mag@;
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let ru: u64 = r as u64;
                        let rowsu: u64 = rows as u64;
                        assert(((todo & (1u64 << ru)) != 0u64) == ((f_cur & (1u64 << ru)) != 0u64 && (f_cur & (1u64 << (4u64 + ru))) == 0u64)) by (bit_vector)
                            requires ru < rowsu, rowsu <= 4u64,
                                row_mask == (if rowsu == 4u64 { 0xfu64 } else if rowsu == 3u64 { 0x7u64 } else if rowsu == 2u64 { 0x3u64 } else { 0x1u64 }),
                                todo == (f_cur & !(f_cur >> 4u64) & row_mask);
                    }
                    if (todo & (1_u64 << r)) != 0 {
                        let refined = (f_cur & (1_u64 << (8 + r))) != 0;
                        let cx: usize = if refined {
                            16
                        } else {
                            let mut zc_bits = ((f_cur >> (16 + 8 * r)) & 0xff) as u8;
                            if causal && r == 3 {
                                zc_bits &= 0x1f;
                            }
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                if !(causal && r == 3) {
                                    assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
                                }
                            }
                            if zc_bits != 0 { 15 } else { 14 }
                        };
                        let bit = mq.decode_branchless(cx);
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert((y0 + r) * w + x < w * h && w * h <= 4096) by (nonlinear_arith)
                                requires x < w, y0 + r < h, w * h <= 4096;
                        }
                        let p = (y0 + r) * w + x;
                        let m = mag[p];
                        mag[p] = if bit {
                            m.wrapping_add(half)
                        } else {
                            m.wrapping_sub(half)
                        };
                        if !refined {
                            f_cur |= 1_u64 << (8 + r);
                            flags[idx] = f_cur;
                        }
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            let _v = cell_frame.state.significance_visited[p as int];
                            let _c = cell_frame.plane.coefficients[p as int];
                            assert(cell_frame.state.significant_before[p as int]);
                            let f_old = pre_cell_flags[idx as int];
                            let ru: u64 = r as u64;
                            assert((row_mask & 0xffff_ffff_ffff_fff0u64) == 0u64) by (bit_vector)
                                requires row_mask == 0xfu64 || row_mask == 0x7u64 || row_mask == 0x3u64 || row_mask == 0x1u64;
                            assert(f_cur == (f_old | (1u64 << (8u64 + ru)))
                                && (f_cur & !(f_cur >> 4u64) & row_mask) == todo) by (bit_vector)
                                requires ru < 4u64,
                                    refined == ((f_old & (1u64 << (8u64 + ru))) != 0u64),
                                    f_cur == (if refined { f_old } else { f_old | (1u64 << (8u64 + ru)) }),
                                    todo == (f_old & !(f_old >> 4u64) & row_mask),
                                    (row_mask & 0xffff_ffff_ffff_fff0u64) == 0u64;
                            assert(flags@ == pre_cell_flags.update(idx as int, f_old | (1u64 << ((8 + r) as u64)))) by {
                                assert(flags@ =~= pre_cell_flags.update(idx as int, f_old | (1u64 << ((8 + r) as u64))));
                            }
                            crate::specs::fast_magref_cell_preserves_plane(
                                w, h, pre_cell_flags, flags@, pre_cell_mag, mag@,
                                cell_frame.plane, x, s, r, cell_frame.state.bitplane, bit,
                            );
                            let ref_res = crate::specs::part1_legacy_refine(
                                cell_frame.plane, x as u16, (y0 + r) as u16, cell_frame.state.bitplane, bit,
                            );
                            mq.ghost_plane@ = ref_res.1;
                            reveal(crate::specs::part1_legacy_refine);
                            fast_magref_preserves_vis_state(
                                w, h, pre_cell_flags, flags@, cell_frame.plane, mq.ghost_plane@, cell_frame.state, x, s, r,
                            );
                            assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
                                && ((ty / 4) > s as int || ((ty / 4) == s as int && (tx > x as int || (tx == x as int && (ty % 4) >= (r + 1) as int))))
                                && #[trigger] mq.ghost_bp@.significant_before[ty * (w as int) + tx] implies (
                                    mq.ghost_plane@.coefficients[ty * (w as int) + tx].significant
                                    && mq.ghost_plane@.coefficients[ty * (w as int) + tx].legacy_bitplane
                                        == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
                                ) by {
                                if ty * (w as int) + tx == p as int {
                                    crate::specs::compact_coordinate_injective(w, tx, ty, x as int, (y0 + r) as int);
                                    assert(false);
                                }
                            }
                            if mq.ov_mask == 0u32 {
                                fast_mag_cell_step(
                                    w, h, pre_cell_flags, pre_cell_mag, cell_frame, mq.ghost_mq@,
                                    x, (y0 + r) as usize, causal, true, cx, bit,
                                );
                                mq.ghost_stats@ = Tier1PassStatistics {
                                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                                    coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                                    refined_coefficients: (cell_frame.statistics.refined_coefficients + 1u32) as u32,
                                    ..cell_frame.statistics
                                };
                            }
                        }
                    } else {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            if mq.ov_mask == 0u32 {
                                fast_mag_cell_step(
                                    w, h, pre_cell_flags, pre_cell_mag, cell_frame, mq.ghost_mq@,
                                    x, (y0 + r) as usize, causal, false, 16usize, false,
                                );
                                mq.ghost_stats@ = Tier1PassStatistics {
                                    coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                                    ..cell_frame.statistics
                                };
                            }
                        }
                    }
                    r += 1;
                }
                st16 = mq.ctx[16];
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(mq.ctx@.update(16int, st16) =~= mq.ctx@);
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
                reveal_with_fuel(crate::specs::part1_legacy_cleanup_rows, 2);
            }
            x += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if mq.ov_mask == 0u32 {
                let done_next: nat = (y0 + rows) as nat;
                assert(done_next == if 4 * (s + 1) <= h { (4 * (s + 1)) as nat } else { h as nat });
                assert((y0 * w) as nat + (w * rows) as nat == done_next * (w as nat)) by (nonlinear_arith)
                    requires done_next == (y0 + rows) as nat;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::part1_legacy_stripes, 2);
            reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
        }
        s += 1;
    }
    mq.ctx[16] = st16;
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            assert((if 4 * sh <= h { (4 * sh) as nat } else { h as nat }) == h as nat);
            assert((h as nat) * (w as nat) == (w * h) as nat) by (nonlinear_arith);
        }
    }
    *mq_out = mq;
}

/// Remaining rows `r0 + 1 .. 4` after an interrupted 4-row Cleanup run-mode column.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        r0 < 4,
        x < w && 4 * s + 4 <= h && fw == w + 2 && idx == (s + 1) * fw + (x + 1),
        (old(flags)@[idx as int] & 0xf0u64) == 0u64,
        r0 < 1 ==> (!crate::specs::fast_sig_bit(old(flags)@[idx as int], 1) && !old(mq).ghost_plane@.coefficients[(4 * s + 1) * w + x].significant),
        r0 < 2 ==> (!crate::specs::fast_sig_bit(old(flags)@[idx as int], 2) && !old(mq).ghost_plane@.coefficients[(4 * s + 2) * w + x].significant),
        r0 < 3 ==> (!crate::specs::fast_sig_bit(old(flags)@[idx as int], 3) && !old(mq).ghost_plane@.coefficients[(4 * s + 3) * w + x].significant),
        zero_lut@ == match orientation {
            SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
            SubbandOrientation::Hl => ZERO_HL@,
            SubbandOrientation::Hh => ZERO_HH@,
        },
        old(mq).mq_ok(),
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_match_cleanup(w, h, old(flags)@, old(mq).ghost_bp@, s as int, x as int),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 96nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 96nat) < u64::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 6nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 3nat) <= u32::MAX
        ),
    ensures
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        (final(flags)@[idx as int] & 0xf0u64) == 0u64,
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_match_cleanup(w, h, final(flags)@, final(mq).ghost_bp@, s as int, x as int),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_cleanup_rows(pre_frame, x as u16, (4 * s) as u16, (r0 + 1) as nat, 4, orientation, causal)
                == (Ok::<(), crate::DecodeError>(()), post_frame)
                && final(mq).ghost_stats@.coefficients_scanned == old(mq).ghost_stats@.coefficients_scanned
                && final(mq).ghost_stats@.coding_symbols as nat <= old(mq).ghost_stats@.coding_symbols as nat + 6nat
                && final(mq).ghost_stats@.newly_significant as nat <= old(mq).ghost_stats@.newly_significant as nat + 3nat
                && final(mq).ghost_stats@.refined_coefficients == old(mq).ghost_stats@.refined_coefficients
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 96u64
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn cleanup_run_tail(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    zero_lut: &[u8; 256],
    fw: usize,
    idx: usize,
    x: usize,
    s: usize,
    r0: usize,
    w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] orientation: SubbandOrientation,
    causal: bool,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    let y0 = 4 * s;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_ov = mq.ov_mask;
        let ghost init_mq = mq.ghost_mq@;
        let ghost init_stats = mq.ghost_stats@;
        let ghost start_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
    }
    let mut r = r0 + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            r0 < 4,
            r0 + 1 <= r && r <= 4,
            x < w && y0 == 4 * s && y0 + 4 <= h,
            idx == (s + 1) * fw + (x + 1),
            idx < flags@.len(),
            fw == w + 2,
            (flags@[idx as int] & 0xf0u64) == 0u64,
            r <= 1 ==> (!crate::specs::fast_sig_bit(flags@[idx as int], 1) && !mq.ghost_plane@.coefficients[(y0 + 1) * w + x].significant),
            r <= 2 ==> (!crate::specs::fast_sig_bit(flags@[idx as int], 2) && !mq.ghost_plane@.coefficients[(y0 + 2) * w + x].significant),
            r <= 3 ==> (!crate::specs::fast_sig_bit(flags@[idx as int], 3) && !mq.ghost_plane@.coefficients[(y0 + 3) * w + x].significant),
            zero_lut@ == match orientation {
                SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                SubbandOrientation::Hl => ZERO_HL@,
                SubbandOrientation::Hh => ZERO_HH@,
            },
            mq.mq_ok(),
            mq.padded@ == old(mq).padded@,
            mq.ghost_mq@.input == init_mq.input,
            mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
            mq.ghost_bp@ == old(mq).ghost_bp@,
            mq.ghost_bp@.bitplane < 31u16,
            oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
            flags@.len() == old(flags)@.len(),
            mag@.len() == old(mag)@.len(),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
            crate::specs::fast_vis_match_cleanup(w, h, flags@, mq.ghost_bp@, s as int, x as int),
            init_ov != 0u32 ==> mq.ov_mask != 0u32,
            init_ov == 0u32 ==> (
                (init_mq.work_units as nat + 96nat) <= init_mq.maximum_work_units as nat
                && (init_mq.work_units as nat + 96nat) < u64::MAX
                && (init_stats.coding_symbols as nat + 6nat) <= u32::MAX
                && (init_stats.newly_significant as nat + 3nat) <= u32::MAX
            ),
            mq.ov_mask == 0u32 ==> ({
                let cur_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                crate::specs::part1_legacy_cleanup_rows(start_frame, x as u16, y0 as u16, (r0 + 1) as nat, 4, orientation, causal)
                    == crate::specs::part1_legacy_cleanup_rows(cur_frame, x as u16, y0 as u16, r as nat, 4, orientation, causal)
                    && mq.ghost_stats@.coefficients_scanned == init_stats.coefficients_scanned
                    && mq.ghost_stats@.coding_symbols as nat <= init_stats.coding_symbols as nat + 2 * ((r - (r0 + 1)) as nat)
                    && mq.ghost_stats@.newly_significant as nat <= init_stats.newly_significant as nat + ((r - (r0 + 1)) as nat)
                    && mq.ghost_stats@.refined_coefficients == init_stats.refined_coefficients
                    && mq.ghost_stats@.run_mode_columns == init_stats.run_mode_columns
                    && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + 32nat * ((r - (r0 + 1)) as nat)
            }),
        decreases 4 - r,
    ))]
    while r < 4 {
        let fc = flags[idx];
        let mut zc_bits = ((fc >> (16 + 8 * r)) & 0xff) as u8;
        if causal && r == 3 {
            zc_bits &= 0x1f;
        }
        let cx = usize::from(zero_lut[usize::from(zc_bits)]);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost cell_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
            let ghost pre_cell_flags = flags@;
            let ghost pre_cell_mag = mag@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            fast_zero_lut_matches(orientation, zc_bits);
            assert(cx < 18usize);
        }
        let sig = mq.decode_fast_mps(cx);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost mid_mq = mq.ghost_mq@; }
        #[cfg(verus_keep_ghost)]
        proof! {
            if mq.ov_mask == 0u32 {
                mq.ghost_stats@ = Tier1PassStatistics {
                    coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                    ..cell_frame.statistics
                };
            }
        }
        if sig {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((y0 + r) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r < h;
                let _c = mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int];
                assert(!_c.significant);
            }
            decode_sign_and_mark(
                mq,
                flags,
                mag,
                fw,
                idx,
                r,
                x,
                y0 + r,
                w,
                oneplushalf,
                causal,
                #[cfg(verus_keep_ghost)]
                h,
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                fast_mark_preserves_vis_cleanup(w, h, pre_cell_flags, flags@, mq.ghost_bp@, s as int, x as int);
                fast_cleanup_run_rem_insig(
                    w, h, flags@, mag@, cell_frame.plane, mq.ghost_plane@, x, s, r,
                    mq.ghost_bp@.bitplane,
                    mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int].negative,
                );
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if mq.ov_mask == 0u32 {
                if !(causal && r == 3) {
                    assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
                }
                assert(!crate::specs::fast_vis_bit(fc, r as int)) by (bit_vector)
                    requires (r as u64) < 4u64, (fc & 0xf0u64) == 0u64;
                let post_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                fast_cleanup_cell_step(
                    w, h, pre_cell_flags, pre_cell_mag, cell_frame, post_frame,
                    x, (y0 + r) as usize, orientation, causal, true, sig, mid_mq, false,
                );
                reveal_with_fuel(crate::specs::part1_legacy_cleanup_rows, 2);
            }
        }
        r += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(crate::specs::part1_legacy_cleanup_rows, 2);
    }
}

/// Interrupted Cleanup run-mode prefix: decodes `r0` (2 uniform bits) and sign+mark for `r0`.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(20))]
#[cfg_attr(verus_keep_ghost, verus_spec(r0 =>
    requires
        old(mq).mq_ok(),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_match_cleanup(w, h, old(flags)@, old(mq).ghost_bp@, s as int, x as int),
        x < w && 4 * s + 4 <= h && fw == w + 2 && idx == (s + 1) * fw + (x + 1),
        ({
            let f0 = old(flags)@[idx as int];
            if causal { (f0 & 0x0000_1fff_ffff_ffffu64) == 0u64 } else { f0 == 0u64 }
        }),
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 22nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 22nat) < u64::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 3nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 1nat) <= u32::MAX
        ),
    ensures
        r0 < 4,
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        (final(flags)@[idx as int] & 0xf0u64) == 0u64,
        r0 < 1 ==> (!crate::specs::fast_sig_bit(final(flags)@[idx as int], 1) && !final(mq).ghost_plane@.coefficients[(4 * s + 1) * w + x].significant),
        r0 < 2 ==> (!crate::specs::fast_sig_bit(final(flags)@[idx as int], 2) && !final(mq).ghost_plane@.coefficients[(4 * s + 2) * w + x].significant),
        r0 < 3 ==> (!crate::specs::fast_sig_bit(final(flags)@[idx as int], 3) && !final(mq).ghost_plane@.coefficients[(4 * s + 3) * w + x].significant),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_match_cleanup(w, h, final(flags)@, final(mq).ghost_bp@, s as int, x as int),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_cleanup_interrupt(pre_frame, x as u16, (4 * s) as u16, orientation, causal)
                == crate::specs::part1_legacy_cleanup_rows(post_frame, x as u16, (4 * s) as u16, (r0 + 1) as nat, 4, orientation, causal)
                && final(mq).ghost_stats@.coefficients_scanned == old(mq).ghost_stats@.coefficients_scanned
                && final(mq).ghost_stats@.coding_symbols == (old(mq).ghost_stats@.coding_symbols + 3u32) as u32
                && final(mq).ghost_stats@.newly_significant == (old(mq).ghost_stats@.newly_significant + 1u32) as u32
                && final(mq).ghost_stats@.refined_coefficients == old(mq).ghost_stats@.refined_coefficients
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 22u64
        }),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover, verifier::rlimit(25))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn cleanup_run_prefix(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    fw: usize,
    idx: usize,
    x: usize,
    s: usize,
    w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] orientation: SubbandOrientation,
    causal: bool,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) -> usize {
    let y0 = 4 * s;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost frame_after_run = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
        fast_cleanup_run_f0_insig(w, h, flags@, mag@, mq.ghost_plane@, x, s, causal);
    }
    let hi = mq.decode_uniform();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mq_after_hi = mq.ghost_mq@;
        let ghost ov_after_hi = mq.ov_mask;
    }
    let lo = mq.decode_uniform();
    let r0 = (if hi { 2_usize } else { 0_usize }) + (if lo { 1_usize } else { 0_usize });
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mid_ov = mq.ov_mask;
        let ghost pre_sign_flags = flags@;
        let ghost pre_sign_plane = mq.ghost_plane@;
        let ghost mq_after_lo = mq.ghost_mq@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            mq.ghost_stats@ = Tier1PassStatistics {
                coding_symbols: (mq.ghost_stats@.coding_symbols + 2u32) as u32,
                ..mq.ghost_stats@
            };
        }
        assert(r0 == 0 || r0 == 1 || r0 == 2 || r0 == 3);
        assert((y0 + r0) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r0 < h;
        assert(!mq.ghost_plane@.coefficients[((y0 + r0) * w + x) as int].significant);
    }
    decode_sign_and_mark(
        mq,
        flags,
        mag,
        fw,
        idx,
        r0,
        x,
        y0 + r0,
        w,
        oneplushalf,
        causal,
        #[cfg(verus_keep_ghost)]
        h,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        fast_mark_preserves_vis_cleanup(w, h, pre_sign_flags, flags@, mq.ghost_bp@, s as int, x as int);
        assert((flags@[idx as int] & 0xf0u64) == (pre_sign_flags[idx as int] & 0xf0u64));
        assert((flags@[idx as int] & 0xf0u64) == 0u64);
        fast_cleanup_run_rem_insig(
            w, h, flags@, mag@, pre_sign_plane, mq.ghost_plane@, x, s, r0,
            mq.ghost_bp@.bitplane,
            mq.ghost_plane@.coefficients[((y0 + r0) * w + x) as int].negative,
        );
        if mq.ov_mask == 0u32 {
            assert(mid_ov == 0u32 && ov_after_hi == 0u32);
            let frame_after_sign = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
            fast_cleanup_interrupt_prefix(
                frame_after_run, mq_after_hi, mq_after_lo, frame_after_sign,
                x, s, orientation, causal, hi, lo,
            );
        }
    }
    r0
}

/// Single-row helper for the interrupted run-mode tail in non-causal Cleanup (full 4-row stripe).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        r < 4,
        x < w && 4 * s + 4 <= h && fw == w + 2 && idx == (s + 1) * fw + (x + 1),
        (old(flags)@[idx as int] & 0xf0u64) == 0u64,
        !crate::specs::fast_sig_bit(old(flags)@[idx as int], r as int),
        !old(mq).ghost_plane@.coefficients[(4 * s + r) * w + x].significant,
        r < 1 ==> (!crate::specs::fast_sig_bit(old(flags)@[idx as int], 1) && !old(mq).ghost_plane@.coefficients[(4 * s + 1) * w + x].significant),
        r < 2 ==> (!crate::specs::fast_sig_bit(old(flags)@[idx as int], 2) && !old(mq).ghost_plane@.coefficients[(4 * s + 2) * w + x].significant),
        r < 3 ==> (!crate::specs::fast_sig_bit(old(flags)@[idx as int], 3) && !old(mq).ghost_plane@.coefficients[(4 * s + 3) * w + x].significant),
        zero_lut@ == match orientation {
            SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
            SubbandOrientation::Hl => ZERO_HL@,
            SubbandOrientation::Hh => ZERO_HH@,
        },
        old(mq).mq_ok(),
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_match_cleanup(w, h, old(flags)@, old(mq).ghost_bp@, s as int, x as int),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 32nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 32nat) < u64::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 2nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 1nat) <= u32::MAX
        ),
    ensures
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        (final(flags)@[idx as int] & 0xf0u64) == 0u64,
        r < 1 ==> (!crate::specs::fast_sig_bit(final(flags)@[idx as int], 1) && !final(mq).ghost_plane@.coefficients[(4 * s + 1) * w + x].significant),
        r < 2 ==> (!crate::specs::fast_sig_bit(final(flags)@[idx as int], 2) && !final(mq).ghost_plane@.coefficients[(4 * s + 2) * w + x].significant),
        r < 3 ==> (!crate::specs::fast_sig_bit(final(flags)@[idx as int], 3) && !final(mq).ghost_plane@.coefficients[(4 * s + 3) * w + x].significant),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_match_cleanup(w, h, final(flags)@, final(mq).ghost_bp@, s as int, x as int),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_cleanup_rows(pre_frame, x as u16, (4 * s) as u16, r as nat, 4, orientation, false)
                == crate::specs::part1_legacy_cleanup_rows(post_frame, x as u16, (4 * s) as u16, (r + 1) as nat, 4, orientation, false)
                && final(mq).ghost_stats@.coefficients_scanned == old(mq).ghost_stats@.coefficients_scanned
                && final(mq).ghost_stats@.coding_symbols as nat <= old(mq).ghost_stats@.coding_symbols as nat + 2nat
                && final(mq).ghost_stats@.newly_significant as nat <= old(mq).ghost_stats@.newly_significant as nat + 1nat
                && final(mq).ghost_stats@.refined_coefficients == old(mq).ghost_stats@.refined_coefficients
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 32u64
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn cleanup_run_tail_row_noncausal(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    zero_lut: &[u8; 256],
    fw: usize,
    idx: usize,
    x: usize,
    s: usize,
    r: usize,
    w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] orientation: SubbandOrientation,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    let y0 = 4 * s;
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
    }
    let fc = flags[idx];
    let zc_bits = ((fc >> (16 + 8 * r)) & 0xff) as u8;
    let cx = usize::from(zero_lut[usize::from(zc_bits)]);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost cell_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
        let ghost pre_cell_flags = flags@;
        let ghost pre_cell_mag = mag@;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        fast_zero_lut_matches(orientation, zc_bits);
        assert(cx < 18usize);
    }
    let sig = mq.decode_fast_mps(cx);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mid_mq = mq.ghost_mq@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            mq.ghost_stats@ = Tier1PassStatistics {
                coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                ..cell_frame.statistics
            };
        }
    }
    if sig {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y0 + r) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r < h;
            let _c = mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int];
            assert(!_c.significant);
        }
        decode_sign_and_mark(
            mq,
            flags,
            mag,
            fw,
            idx,
            r,
            x,
            y0 + r,
            w,
            oneplushalf,
            false,
            #[cfg(verus_keep_ghost)]
            h,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            fast_mark_preserves_vis_cleanup(w, h, pre_cell_flags, flags@, mq.ghost_bp@, s as int, x as int);
            fast_cleanup_run_rem_insig(
                w, h, flags@, mag@, cell_frame.plane, mq.ghost_plane@, x, s, r,
                mq.ghost_bp@.bitplane,
                mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int].negative,
            );
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
            assert(!crate::specs::fast_vis_bit(fc, r as int)) by (bit_vector)
                requires (r as u64) < 4u64, (fc & 0xf0u64) == 0u64;
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
            fast_cleanup_cell_step(
                w, h, pre_cell_flags, pre_cell_mag, cell_frame, post_frame,
                x, (y0 + r) as usize, orientation, false, true, sig, mid_mq, false,
            );
            reveal_with_fuel(crate::specs::part1_legacy_cleanup_rows, 2);
        }
    }
}

/// Single-row helper for non-run-mode columns in non-causal Cleanup (full 4-row stripe).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        r < 4,
        x < w && 4 * s + 4 <= h && fw == w + 2 && idx == (s + 1) * fw + (x + 1),
        zero_lut@ == match orientation {
            SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
            SubbandOrientation::Hl => ZERO_HL@,
            SubbandOrientation::Hh => ZERO_HH@,
        },
        old(mq).mq_ok(),
        old(mq).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq).ghost_bp@.bitplane as u32))),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_match_cleanup(w, h, old(flags)@, old(mq).ghost_bp@, s as int, x as int),
        old(mq).ov_mask == 0u32 ==> (
            (old(mq).ghost_mq@.work_units as nat + 34nat) <= old(mq).ghost_mq@.maximum_work_units as nat
            && (old(mq).ghost_mq@.work_units as nat + 34nat) < u64::MAX
            && (old(mq).ghost_stats@.coefficients_scanned as nat + 1nat) <= u32::MAX
            && (old(mq).ghost_stats@.coding_symbols as nat + 2nat) <= u32::MAX
            && (old(mq).ghost_stats@.newly_significant as nat + 1nat) <= u32::MAX
        ),
    ensures
        final(mq).mq_ok(),
        final(mq).padded@ == old(mq).padded@,
        final(mq).ghost_mq@.input == old(mq).ghost_mq@.input,
        final(mq).ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
        final(mq).ghost_bp@ == old(mq).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@),
        crate::specs::fast_vis_match_cleanup(w, h, final(flags)@, final(mq).ghost_bp@, s as int, x as int),
        old(mq).ov_mask != 0u32 ==> final(mq).ov_mask != 0u32,
        final(mq).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq).ghost_plane@,
                state: old(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: old(mq).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq).ghost_plane@,
                state: final(mq).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq).ghost_mq@),
                statistics: final(mq).ghost_stats@,
            };
            crate::specs::part1_legacy_rows(pre_frame, x as u16, (4 * s) as u16, r as nat, 4, orientation, false, 2u8)
                == crate::specs::part1_legacy_rows(post_frame, x as u16, (4 * s) as u16, (r + 1) as nat, 4, orientation, false, 2u8)
                && final(mq).ghost_stats@.coefficients_scanned == (old(mq).ghost_stats@.coefficients_scanned + 1u32) as u32
                && final(mq).ghost_stats@.coding_symbols as nat <= old(mq).ghost_stats@.coding_symbols as nat + 2nat
                && final(mq).ghost_stats@.newly_significant as nat <= old(mq).ghost_stats@.newly_significant as nat + 1nat
                && final(mq).ghost_stats@.refined_coefficients == old(mq).ghost_stats@.refined_coefficients
                && final(mq).ghost_stats@.run_mode_columns == old(mq).ghost_stats@.run_mode_columns
                && final(mq).ghost_mq@.work_units <= old(mq).ghost_mq@.work_units + 34u64
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn cleanup_row_noncausal(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    zero_lut: &[u8; 256],
    fw: usize,
    idx: usize,
    x: usize,
    s: usize,
    r: usize,
    w: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] orientation: SubbandOrientation,
    oneplushalf: u32,
    #[cfg(verus_keep_ghost)] h: usize,
) {
    let y0 = 4 * s;
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
    }
    let fc = flags[idx];
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost cell_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
        let ghost pre_cell_flags = flags@;
        let ghost pre_cell_mag = mag@;
    }
    let skip_bit = (1_u64 << r) | (1_u64 << (4 + r));
    #[cfg(verus_keep_ghost)]
    proof! {
        let ru: u64 = r as u64;
        assert(((fc & skip_bit) != 0u64) == ((fc & (1u64 << ru)) != 0u64 || (fc & (1u64 << (4u64 + ru))) != 0u64)) by (bit_vector)
            requires ru < 4u64, skip_bit == ((1u64 << ru) | (1u64 << (4u64 + ru)));
    }
    if (fc & skip_bit) != 0 {
        #[cfg(verus_keep_ghost)]
        proof! {
            if mq.ov_mask == 0u32 {
                let post_frame = crate::specs::Part1LegacyFrame {
                    statistics: Tier1PassStatistics {
                        coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                        ..cell_frame.statistics
                    },
                    ..cell_frame
                };
                fast_cleanup_cell_step(
                    w, h, pre_cell_flags, pre_cell_mag, cell_frame, post_frame,
                    x, (y0 + r) as usize, orientation, false, false, false, mq.ghost_mq@, true,
                );
                mq.ghost_stats@ = post_frame.statistics;
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
            }
        }
        return;
    }
    let zc_bits = ((fc >> (16 + 8 * r)) & 0xff) as u8;
    let cx = usize::from(zero_lut[usize::from(zc_bits)]);
    #[cfg(verus_keep_ghost)]
    proof! {
        fast_zero_lut_matches(orientation, zc_bits);
        assert(cx < 18usize);
    }
    let sig = mq.decode_fast_mps(cx);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mid_mq = mq.ghost_mq@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            mq.ghost_stats@ = Tier1PassStatistics {
                coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                ..cell_frame.statistics
            };
        }
    }
    if sig {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y0 + r) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r < h;
            let _c = mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int];
            assert(!_c.significant);
        }
        decode_sign_and_mark(
            mq,
            flags,
            mag,
            fw,
            idx,
            r,
            x,
            y0 + r,
            w,
            oneplushalf,
            false,
            #[cfg(verus_keep_ghost)]
            h,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            fast_mark_preserves_vis_cleanup(w, h, pre_cell_flags, flags@, mq.ghost_bp@, s as int, x as int);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if mq.ov_mask == 0u32 {
            assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
            fast_cleanup_cell_step(
                w, h, pre_cell_flags, pre_cell_mag, cell_frame, post_frame,
                x, (y0 + r) as usize, orientation, false, true, sig, mid_mq, true,
            );
            reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
        }
    }
}

/// General Cleanup pass (handles both non-causal and causal modes, run-length mode, column skip,
/// and per-column VIS clearing so VIS bits are all zero upon return).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(mq_out).mq_ok(),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq_out).ghost_plane@),
        crate::specs::fast_vis_match_cleanup(w, h, old(flags)@, old(mq_out).ghost_bp@, 0, 0),
        old(mq_out).ghost_bp@.bitplane < 31u16,
        oneplushalf == (((1u32 << (old(mq_out).ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (old(mq_out).ghost_bp@.bitplane as u32))),
        old(mq_out).ghost_stats@ == crate::specs::tier1_statistics_zero(),
        old(mq_out).ov_mask == 0u32 ==> (
            (old(mq_out).ghost_mq@.work_units as nat + (w * h) as nat * 34nat) <= old(mq_out).ghost_mq@.maximum_work_units as nat
            && (old(mq_out).ghost_mq@.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
        ),
    ensures
        final(mq_out).mq_ok(),
        final(mq_out).padded@ == old(mq_out).padded@,
        final(mq_out).ghost_mq@.input == old(mq_out).ghost_mq@.input,
        final(mq_out).ghost_mq@.maximum_work_units == old(mq_out).ghost_mq@.maximum_work_units,
        final(mq_out).ghost_bp@ == old(mq_out).ghost_bp@,
        final(flags)@.len() == old(flags)@.len(),
        final(mag)@.len() == old(mag)@.len(),
        crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq_out).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, final(flags)@),
        old(mq_out).ov_mask != 0u32 ==> final(mq_out).ov_mask != 0u32,
        final(mq_out).ov_mask == 0u32 ==> ({
            let pre_frame = crate::specs::Part1LegacyFrame {
                plane: old(mq_out).ghost_plane@,
                state: old(mq_out).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq_out).ghost_mq@),
                statistics: old(mq_out).ghost_stats@,
            };
            let post_frame = crate::specs::Part1LegacyFrame {
                plane: final(mq_out).ghost_plane@,
                state: final(mq_out).ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(final(mq_out).ghost_mq@),
                statistics: final(mq_out).ghost_stats@,
            };
            crate::specs::part1_legacy_stripes(pre_frame, 0, w as u16, h as u16, orientation, causal, 2u8)
                == (Ok::<(), crate::DecodeError>(()), post_frame)
                && fast_stats_bounded(final(mq_out).ghost_stats@, (w * h) as nat)
                && final(mq_out).ghost_mq@.work_units <= old(mq_out).ghost_mq@.work_units + ((w * h) * 34) as u64
        }),
))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn pass_cleanup(
    mq_out: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    w: usize,
    h: usize,
    orientation: SubbandOrientation,
    causal: bool,
    oneplushalf: u32,
) {
    let mut mq = *mq_out;
    let zero_lut = zero_lut_for_orientation(orientation);
    let fw = w + 2;
    let full_stripes = h / 4;
    #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_mq = mq.ghost_mq@;
        let ghost init_ov = mq.ov_mask;
        let ghost init_frame = crate::specs::Part1LegacyFrame {
            plane: mq.ghost_plane@,
            state: mq.ghost_bp@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: mq.ghost_stats@,
        };
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(0nat * (w as nat) == 0nat) by (nonlinear_arith);
    }
    let mut s = 0_usize;
    if !causal {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                !causal,
                s <= full_stripes,
                full_stripes == h / 4,
                sh == (h + 3) / 4,
                fw == w + 2,
                zero_lut@ == match orientation {
                    SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                    SubbandOrientation::Hl => ZERO_HL@,
                    SubbandOrientation::Hh => ZERO_HH@,
                },
                mq.mq_ok(),
                mq.padded@ == old(mq_out).padded@,
                mq.ghost_mq@.input == init_mq.input,
                mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                mq.ghost_bp@ == old(mq_out).ghost_bp@,
                mq.ghost_bp@.bitplane < 31u16,
                oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                flags@.len() == old(flags)@.len(),
                mag@.len() == old(mag)@.len(),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                crate::specs::fast_vis_match_cleanup(w, h, flags@, mq.ghost_bp@, s as int, 0),
                init_ov != 0u32 ==> mq.ov_mask != 0u32,
                init_ov == 0u32 ==> (
                    (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                    && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                ),
                mq.ov_mask == 0u32 ==> ({
                    let done_rows: nat = (4 * s) as nat;
                    let cur_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    crate::specs::part1_legacy_stripes(init_frame, 0, w as u16, h as u16, orientation, false, 2u8)
                        == crate::specs::part1_legacy_stripes(cur_frame, done_rows, w as u16, h as u16, orientation, false, 2u8)
                        && fast_stats_bounded(mq.ghost_stats@, done_rows * (w as nat))
                        && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + done_rows * (w as nat) * 34nat
                }),
            decreases full_stripes - s,
        ))]
        while s < full_stripes {
            #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
            let y0 = 4 * s;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                    requires s < full_stripes, full_stripes == h / 4, h <= 4096, fw == w + 2, w <= 4096;
            }
            let row_base = (s + 1) * fw + 1;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost stripe_ov = mq.ov_mask;
                let ghost stripe_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y0 + 4 <= h);
                assert((y0 * w) as nat + (w * 4) as nat == ((y0 + 4) * w) as nat) by (nonlinear_arith);
                assert(((y0 + 4) * w) as nat <= (w * h) as nat) by (nonlinear_arith) requires y0 + 4 <= h;
                crate::specs::fast_idx_bounds(w, h, 0, s);
                crate::specs::fast_idx_bounds(w, h, (w - 1) as usize, s);
            }
            if row_base < fw + 1 || row_base + fw + w >= flags.len() || (y0 + 4) * w > mag.len() {
                break;
            }
            let mut x = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    !causal,
                    s < full_stripes,
                    full_stripes == h / 4,
                    x <= w,
                    y0 == 4 * s,
                    y0 + 4 <= h,
                    row_base == (s + 1) * fw + 1,
                    fw == w + 2,
                    zero_lut@ == match orientation {
                        SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                        SubbandOrientation::Hl => ZERO_HL@,
                        SubbandOrientation::Hh => ZERO_HH@,
                    },
                    mq.mq_ok(),
                    mq.padded@ == old(mq_out).padded@,
                    mq.ghost_mq@.input == init_mq.input,
                    mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                    mq.ghost_bp@ == old(mq_out).ghost_bp@,
                    mq.ghost_bp@.bitplane < 31u16,
                    oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                    flags@.len() == old(flags)@.len(),
                    mag@.len() == old(mag)@.len(),
                    crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                    crate::specs::fast_vis_match_cleanup(w, h, flags@, mq.ghost_bp@, s as int, x as int),
                    init_ov != 0u32 ==> mq.ov_mask != 0u32,
                    stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                    init_ov == 0u32 ==> (
                        (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                        && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                    ),
                    mq.ov_mask == 0u32 ==> ({
                        let scanned: nat = (y0 * w) as nat + (x * 4) as nat;
                        let cur_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        crate::specs::part1_legacy_columns(stripe_frame, 0, y0 as u16, 4, w as u16, orientation, false, 2u8)
                            == crate::specs::part1_legacy_columns(cur_frame, x as nat, y0 as u16, 4, w as u16, orientation, false, 2u8)
                            && fast_stats_bounded(mq.ghost_stats@, scanned)
                            && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + scanned * 34nat
                    }),
                decreases w - x,
            ))]
            while x < w {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::specs::fast_idx_bounds(w, h, x, s);
                    assert(row_base + x == (s + 1) * fw + (x + 1));
                }
                let idx = row_base + x;
                #[cfg(verus_keep_ghost)]
                proof_decl! {
                    let ghost col_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    let ghost col_scanned: nat = (y0 * w) as nat + (x * 4) as nat;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(col_scanned + 4nat == (y0 * w) as nat + ((x + 1) * 4) as nat) by (nonlinear_arith)
                        requires col_scanned == (y0 * w) as nat + (x * 4) as nat;
                    assert(col_scanned + 4nat <= (w * h) as nat) by (nonlinear_arith)
                        requires x < w, y0 + 4 <= h, col_scanned == (y0 * w) as nat + (x * 4) as nat;
                }
                let f0 = flags[idx];
                if (!(f0 | (f0 >> 4)) & 0xf) == 0 {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost pre_clr = flags@; }
                    flags[idx] = f0 & 0xffff_ffff_ffff_ff0f;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if mq.ov_mask == 0u32 {
                            assert(f0 != 0u64) by (bit_vector)
                                requires (!(f0 | (f0 >> 4u64)) & 0xfu64) == 0u64;
                            crate::specs::fast_cleanup_run_check_equiv(w, h, pre_clr, mag@, col_frame.plane, col_frame.state, x, s, false);
                            reveal(crate::specs::part1_legacy_cleanup_column);
                            crate::specs::fast_cleanup_skip_column(w, h, pre_clr, mag@, col_frame, x, s, 4, orientation, false);
                            mq.ghost_stats@ = Tier1PassStatistics {
                                coefficients_scanned: (col_frame.statistics.coefficients_scanned + 4u32) as u32,
                                ..col_frame.statistics
                            };
                        }
                        crate::specs::fast_clear_vis_col_preserves_plane(
                            w, h, pre_clr, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s,
                        );
                        reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                    }
                    x += 1;
                    continue;
                }
                if f0 == 0 {
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost pre_run_ov = mq.ov_mask; }
                    let interrupted = mq.decode_fast_mps(17);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if mq.ov_mask == 0u32 {
                            assert(pre_run_ov == 0u32);
                            fast_cleanup_run_col_step(w, h, flags@, mag@, col_frame, mq.ghost_mq@, x, s, orientation, false, interrupted);
                            mq.ghost_stats@ = Tier1PassStatistics {
                                coefficients_scanned: (col_frame.statistics.coefficients_scanned + 4u32) as u32,
                                coding_symbols: (col_frame.statistics.coding_symbols + 1u32) as u32,
                                run_mode_columns: (col_frame.statistics.run_mode_columns + 1u32) as u32,
                                ..col_frame.statistics
                            };
                        }
                    }
                    if interrupted {
                        let r0 = cleanup_run_prefix(
                            &mut mq,
                            flags,
                            mag,
                            fw,
                            idx,
                            x,
                            s,
                            w,
                            orientation,
                            false,
                            oneplushalf,
                            #[cfg(verus_keep_ghost)]
                            h,
                        );
                        if r0 < 1 {
                            cleanup_run_tail_row_noncausal(
                                &mut mq,
                                flags,
                                mag,
                                zero_lut,
                                fw,
                                idx,
                                x,
                                s,
                                1,
                                w,
                                orientation,
                                oneplushalf,
                                #[cfg(verus_keep_ghost)]
                                h,
                            );
                        }
                        if r0 < 2 {
                            cleanup_run_tail_row_noncausal(
                                &mut mq,
                                flags,
                                mag,
                                zero_lut,
                                fw,
                                idx,
                                x,
                                s,
                                2,
                                w,
                                orientation,
                                oneplushalf,
                                #[cfg(verus_keep_ghost)]
                                h,
                            );
                        }
                        if r0 < 3 {
                            cleanup_run_tail_row_noncausal(
                                &mut mq,
                                flags,
                                mag,
                                zero_lut,
                                fw,
                                idx,
                                x,
                                s,
                                3,
                                w,
                                orientation,
                                oneplushalf,
                                #[cfg(verus_keep_ghost)]
                                h,
                            );
                        }
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert((f0 & 0xf0u64) == 0u64) by (bit_vector) requires f0 == 0u64;
                        let f_end = flags@[idx as int];
                        assert((f_end & 0xffff_ffff_ffff_ff0fu64) == f_end) by (bit_vector)
                            requires (f_end & 0xf0u64) == 0u64;
                        assert(flags@ == flags@.update(idx as int, f_end & 0xffff_ffff_ffff_ff0fu64)) by {
                            assert(flags@ =~= flags@.update(idx as int, f_end & 0xffff_ffff_ffff_ff0fu64));
                        }
                        crate::specs::fast_clear_vis_col_preserves_plane(
                            w, h, flags@, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s,
                        );
                    }
                } else {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if mq.ov_mask == 0u32 {
                            crate::specs::fast_cleanup_run_check_equiv(w, h, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s, false);
                            reveal(crate::specs::part1_legacy_cleanup_column);
                        }
                    }
                    cleanup_row_noncausal(
                        &mut mq,
                        flags,
                        mag,
                        zero_lut,
                        fw,
                        idx,
                        x,
                        s,
                        0,
                        w,
                        orientation,
                        oneplushalf,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    cleanup_row_noncausal(
                        &mut mq,
                        flags,
                        mag,
                        zero_lut,
                        fw,
                        idx,
                        x,
                        s,
                        1,
                        w,
                        orientation,
                        oneplushalf,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    cleanup_row_noncausal(
                        &mut mq,
                        flags,
                        mag,
                        zero_lut,
                        fw,
                        idx,
                        x,
                        s,
                        2,
                        w,
                        orientation,
                        oneplushalf,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    cleanup_row_noncausal(
                        &mut mq,
                        flags,
                        mag,
                        zero_lut,
                        fw,
                        idx,
                        x,
                        s,
                        3,
                        w,
                        orientation,
                        oneplushalf,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost pre_clr = flags@; }
                    flags[idx] &= 0xffff_ffff_ffff_ff0f;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        crate::specs::fast_clear_vis_col_preserves_plane(
                            w, h, pre_clr, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s,
                        );
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                    reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
                    reveal_with_fuel(crate::specs::part1_legacy_cleanup_rows, 2);
                }
                x += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                fast_cleanup_vis_next_stripe(w, h, flags@, mq.ghost_bp@, s);
                if mq.ov_mask == 0u32 {
                    assert((y0 * w) as nat + (w * 4) as nat == (4 * (s + 1)) as nat * (w as nat)) by (nonlinear_arith)
                        requires y0 == 4 * s;
                }
                reveal_with_fuel(crate::specs::part1_legacy_stripes, 2);
                reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
            }
            s += 1;
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= sh,
            sh == (h + 3) / 4,
            fw == w + 2,
            zero_lut@ == match orientation {
                SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                SubbandOrientation::Hl => ZERO_HL@,
                SubbandOrientation::Hh => ZERO_HH@,
            },
            mq.mq_ok(),
            mq.padded@ == old(mq_out).padded@,
            mq.ghost_mq@.input == init_mq.input,
            mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
            mq.ghost_bp@ == old(mq_out).ghost_bp@,
            mq.ghost_bp@.bitplane < 31u16,
            oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
            flags@.len() == old(flags)@.len(),
            mag@.len() == old(mag)@.len(),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
            crate::specs::fast_vis_match_cleanup(w, h, flags@, mq.ghost_bp@, s as int, 0),
            init_ov != 0u32 ==> mq.ov_mask != 0u32,
            init_ov == 0u32 ==> (
                (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
            ),
            mq.ov_mask == 0u32 ==> ({
                let done_rows: nat = if 4 * s <= h { (4 * s) as nat } else { h as nat };
                let cur_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                crate::specs::part1_legacy_stripes(init_frame, 0, w as u16, h as u16, orientation, causal, 2u8)
                    == crate::specs::part1_legacy_stripes(cur_frame, done_rows, w as u16, h as u16, orientation, causal, 2u8)
                    && fast_stats_bounded(mq.ghost_stats@, done_rows * (w as nat))
                    && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + done_rows * (w as nat) * 34nat
            }),
        decreases sh - s,
    ))]
    while s < sh {
        let y0 = 4 * s;
        let rem = h - y0;
        let rows = if rem < 4 { rem } else { 4 };
        let row_mask: u64 = if rows == 4 {
            0xf
        } else if rows == 3 {
            0x7
        } else if rows == 2 {
            0x3
        } else {
            0x1
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < sh, sh == (h + 3) / 4, h <= 4096, fw == w + 2, w <= 4096;
        }
        let row_base = (s + 1) * fw + 1;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost stripe_ov = mq.ov_mask;
            let ghost stripe_frame = crate::specs::Part1LegacyFrame {
                plane: mq.ghost_plane@,
                state: mq.ghost_bp@,
                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                statistics: mq.ghost_stats@,
            };
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((y0 * w) as nat + (w * rows) as nat == ((y0 + rows) * w) as nat) by (nonlinear_arith);
            assert(((y0 + rows) * w) as nat <= (w * h) as nat) by (nonlinear_arith) requires y0 + rows <= h;
        }
        let mut x = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < sh,
                x <= w,
                y0 == 4 * s,
                rows == if h - y0 < 4 { h - y0 } else { 4 },
                0 < rows && rows <= 4 && y0 + rows <= h,
                row_mask == if rows == 4 { 0xfu64 } else if rows == 3 { 0x7u64 } else if rows == 2 { 0x3u64 } else { 0x1u64 },
                row_base == (s + 1) * fw + 1,
                fw == w + 2,
                zero_lut@ == match orientation {
                    SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                    SubbandOrientation::Hl => ZERO_HL@,
                    SubbandOrientation::Hh => ZERO_HH@,
                },
                mq.mq_ok(),
                mq.padded@ == old(mq_out).padded@,
                mq.ghost_mq@.input == init_mq.input,
                mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                mq.ghost_bp@ == old(mq_out).ghost_bp@,
                mq.ghost_bp@.bitplane < 31u16,
                oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                flags@.len() == old(flags)@.len(),
                mag@.len() == old(mag)@.len(),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                crate::specs::fast_vis_match_cleanup(w, h, flags@, mq.ghost_bp@, s as int, x as int),
                init_ov != 0u32 ==> mq.ov_mask != 0u32,
                stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                init_ov == 0u32 ==> (
                    (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                    && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                ),
                mq.ov_mask == 0u32 ==> ({
                    let scanned: nat = (y0 * w) as nat + (x * rows) as nat;
                    let cur_frame = crate::specs::Part1LegacyFrame {
                        plane: mq.ghost_plane@,
                        state: mq.ghost_bp@,
                        symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                        statistics: mq.ghost_stats@,
                    };
                    crate::specs::part1_legacy_columns(stripe_frame, 0, y0 as u16, rows as nat, w as u16, orientation, causal, 2u8)
                        == crate::specs::part1_legacy_columns(cur_frame, x as nat, y0 as u16, rows as nat, w as u16, orientation, causal, 2u8)
                        && fast_stats_bounded(mq.ghost_stats@, scanned)
                        && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + scanned * 34nat
                }),
            decreases w - x,
        ))]
        while x < w {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(row_base + x == (s + 1) * fw + (x + 1));
            }
            let idx = row_base + x;
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost col_ov = mq.ov_mask;
                let ghost col_frame = crate::specs::Part1LegacyFrame {
                    plane: mq.ghost_plane@,
                    state: mq.ghost_bp@,
                    symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                    statistics: mq.ghost_stats@,
                };
                let ghost col_scanned: nat = (y0 * w) as nat + (x * rows) as nat;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(col_scanned + rows as nat == (y0 * w) as nat + ((x + 1) * rows) as nat) by (nonlinear_arith) requires col_scanned == (y0 * w) as nat + (x * rows) as nat;
                assert(col_scanned + rows as nat <= (w * h) as nat) by (nonlinear_arith)
                    requires x < w, y0 + rows <= h, col_scanned == (y0 * w) as nat + (x * rows) as nat;
            }
            let f0 = flags[idx];
            if (!(f0 | (f0 >> 4)) & row_mask) == 0 {
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost pre_clr = flags@; }
                flags[idx] = f0 & 0xffff_ffff_ffff_ff0f;
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        assert((row_mask & 1u64) == 1u64) by (bit_vector)
                            requires row_mask == 0xfu64 || row_mask == 0x7u64 || row_mask == 0x3u64 || row_mask == 0x1u64;
                        assert((f0 & 0xf0u64) != 0u64 || (f0 & row_mask) != 0u64) by (bit_vector)
                            requires (!(f0 | (f0 >> 4u64)) & row_mask) == 0u64, (row_mask & 1u64) == 1u64;
                        assert(if causal { (f0 & 0x0000_1fff_ffff_ffffu64) != 0u64 } else { f0 != 0u64 }) by (bit_vector)
                            requires (!(f0 | (f0 >> 4u64)) & row_mask) == 0u64, (row_mask & 1u64) == 1u64;
                        if rows == 4 { crate::specs::fast_cleanup_run_check_equiv(w, h, pre_clr, mag@, col_frame.plane, col_frame.state, x, s, causal); } else { reveal(crate::specs::part1_legacy_cleanup_run); }
                        reveal(crate::specs::part1_legacy_cleanup_column);
                        crate::specs::fast_cleanup_skip_column(w, h, pre_clr, mag@, col_frame, x, s, rows, orientation, causal);
                        mq.ghost_stats@ = Tier1PassStatistics {
                            coefficients_scanned: (col_frame.statistics.coefficients_scanned + rows as u32) as u32,
                            ..col_frame.statistics
                        };
                    }
                    crate::specs::fast_clear_vis_col_preserves_plane(
                        w, h, pre_clr, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s,
                    );
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                }
                x += 1;
                continue;
            }
            let run_ok = rows == 4
                && if causal {
                    (f0 & 0x0000_1fff_ffff_ffff) == 0
                } else {
                    f0 == 0
                };
            if run_ok {
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost pre_run_ov = mq.ov_mask; }
                let interrupted = mq.decode_fast_mps(17);
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        assert(pre_run_ov == 0u32);
                        fast_cleanup_run_col_step(w, h, flags@, mag@, col_frame, mq.ghost_mq@, x, s, orientation, causal, interrupted);
                        mq.ghost_stats@ = Tier1PassStatistics {
                            coefficients_scanned: (col_frame.statistics.coefficients_scanned + 4u32) as u32,
                            coding_symbols: (col_frame.statistics.coding_symbols + 1u32) as u32,
                            run_mode_columns: (col_frame.statistics.run_mode_columns + 1u32) as u32,
                            ..col_frame.statistics
                        };
                    }
                }
                if interrupted {
                    let r0 = cleanup_run_prefix(
                        &mut mq,
                        flags,
                        mag,
                        fw,
                        idx,
                        x,
                        s,
                        w,
                        orientation,
                        causal,
                        oneplushalf,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                    cleanup_run_tail(
                        &mut mq,
                        flags,
                        mag,
                        zero_lut,
                        fw,
                        idx,
                        x,
                        s,
                        r0,
                        w,
                        orientation,
                        causal,
                        oneplushalf,
                        #[cfg(verus_keep_ghost)]
                        h,
                    );
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert((f0 & 0xf0u64) == 0u64) by (bit_vector)
                        requires if causal { (f0 & 0x0000_1fff_ffff_ffffu64) == 0u64 } else { f0 == 0u64 };
                    let f_end = flags@[idx as int];
                    assert((f_end & 0xffff_ffff_ffff_ff0fu64) == f_end) by (bit_vector)
                        requires (f_end & 0xf0u64) == 0u64;
                    assert(flags@ == flags@.update(idx as int, f_end & 0xffff_ffff_ffff_ff0fu64)) by {
                        assert(flags@ =~= flags@.update(idx as int, f_end & 0xffff_ffff_ffff_ff0fu64));
                    }
                    crate::specs::fast_clear_vis_col_preserves_plane(
                        w, h, flags@, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s,
                    );
                }
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if mq.ov_mask == 0u32 {
                        if rows == 4 { crate::specs::fast_cleanup_run_check_equiv(w, h, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s, causal); } else { reveal(crate::specs::part1_legacy_cleanup_run); }
                        reveal(crate::specs::part1_legacy_cleanup_column);
                    }
                }
                let mut r = 0_usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        r <= rows,
                        s < sh && x < w && y0 == 4 * s && 0 < rows && rows <= 4 && y0 + rows <= h,
                        idx == (s + 1) * fw + (x + 1),
                        idx < flags@.len(),
                        fw == w + 2,
                        col_scanned == (y0 * w) as nat + (x * rows) as nat,
                        col_scanned + rows as nat <= (w * h) as nat,
                        zero_lut@ == match orientation {
                            SubbandOrientation::Ll | SubbandOrientation::Lh => ZERO_NORMAL@,
                            SubbandOrientation::Hl => ZERO_HL@,
                            SubbandOrientation::Hh => ZERO_HH@,
                        },
                        mq.mq_ok(),
                        mq.padded@ == old(mq_out).padded@,
                        mq.ghost_mq@.input == init_mq.input,
                        mq.ghost_mq@.maximum_work_units == init_mq.maximum_work_units,
                        mq.ghost_bp@ == old(mq_out).ghost_bp@,
                        mq.ghost_bp@.bitplane < 31u16,
                        oneplushalf == (((1u32 << (mq.ghost_bp@.bitplane as u32)) << 1u32) | (1u32 << (mq.ghost_bp@.bitplane as u32))),
                        flags@.len() == old(flags)@.len(),
                        mag@.len() == old(mag)@.len(),
                        crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
                        crate::specs::fast_vis_match_cleanup(w, h, flags@, mq.ghost_bp@, s as int, x as int),
                        init_ov != 0u32 ==> mq.ov_mask != 0u32,
                        stripe_ov != 0u32 ==> mq.ov_mask != 0u32,
                        col_ov != 0u32 ==> mq.ov_mask != 0u32,
                        init_ov == 0u32 ==> (
                            (init_mq.work_units as nat + (w * h) as nat * 34nat) <= init_mq.maximum_work_units as nat
                            && (init_mq.work_units as nat + (w * h) as nat * 34nat) < u64::MAX
                        ),
                        mq.ov_mask == 0u32 ==> ({
                            let cur_frame = crate::specs::Part1LegacyFrame {
                                plane: mq.ghost_plane@,
                                state: mq.ghost_bp@,
                                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                                statistics: mq.ghost_stats@,
                            };
                            crate::specs::part1_legacy_cleanup_column(col_frame, x as u16, y0 as u16, rows as u16, orientation, causal)
                                == crate::specs::part1_legacy_rows(cur_frame, x as u16, y0 as u16, r as nat, rows as nat, orientation, causal, 2u8)
                                && fast_stats_bounded(mq.ghost_stats@, col_scanned + r as nat)
                                && mq.ghost_mq@.work_units as nat <= init_mq.work_units as nat + (col_scanned + r as nat) * 34nat
                        }),
                    decreases rows - r,
                ))]
                while r < rows {
                    let fc = flags[idx];
                    #[cfg(verus_keep_ghost)]
                    proof_decl! {
                        let ghost cell_frame = crate::specs::Part1LegacyFrame {
                            plane: mq.ghost_plane@,
                            state: mq.ghost_bp@,
                            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                            statistics: mq.ghost_stats@,
                        };
                        let ghost pre_cell_flags = flags@;
                        let ghost pre_cell_mag = mag@;
                    }
                    let skip_bit = (1_u64 << r) | (1_u64 << (4 + r));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let ru: u64 = r as u64;
                        assert(((fc & skip_bit) != 0u64) == ((fc & (1u64 << ru)) != 0u64 || (fc & (1u64 << (4u64 + ru))) != 0u64)) by (bit_vector)
                            requires ru < 4u64, skip_bit == ((1u64 << ru) | (1u64 << (4u64 + ru)));
                    }
                    if (fc & skip_bit) != 0 {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            if mq.ov_mask == 0u32 {
                                let post_frame = crate::specs::Part1LegacyFrame {
                                    statistics: Tier1PassStatistics {
                                        coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                                        ..cell_frame.statistics
                                    },
                                    ..cell_frame
                                };
                                fast_cleanup_cell_step(
                                    w, h, pre_cell_flags, pre_cell_mag, cell_frame, post_frame,
                                    x, (y0 + r) as usize, orientation, causal, false, false, mq.ghost_mq@, true,
                                );
                                mq.ghost_stats@ = post_frame.statistics;
                            }
                        }
                        r += 1;
                        continue;
                    }
                    let mut zc_bits = ((fc >> (16 + 8 * r)) & 0xff) as u8;
                    if causal && r == 3 {
                        zc_bits &= 0x1f;
                    }
                    let cx = usize::from(zero_lut[usize::from(zc_bits)]);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        fast_zero_lut_matches(orientation, zc_bits);
                        assert(cx < 18usize);
                    }
                    let sig = mq.decode_fast_mps(cx);
                    #[cfg(verus_keep_ghost)]
                    proof_decl! { let ghost mid_mq = mq.ghost_mq@; }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if mq.ov_mask == 0u32 {
                            mq.ghost_stats@ = Tier1PassStatistics {
                                coefficients_scanned: (cell_frame.statistics.coefficients_scanned + 1u32) as u32,
                                coding_symbols: (cell_frame.statistics.coding_symbols + 1u32) as u32,
                                ..cell_frame.statistics
                            };
                        }
                    }
                    if sig {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert((y0 + r) * w + x < w * h) by (nonlinear_arith) requires x < w, y0 + r < h;
                            let _c = mq.ghost_plane@.coefficients[((y0 + r) * w + x) as int];
                            assert(!_c.significant);
                        }
                        decode_sign_and_mark(
                            &mut mq,
                            flags,
                            mag,
                            fw,
                            idx,
                            r,
                            x,
                            y0 + r,
                            w,
                            oneplushalf,
                            causal,
                            #[cfg(verus_keep_ghost)]
                            h,
                        );
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            fast_mark_preserves_vis_cleanup(w, h, pre_cell_flags, flags@, mq.ghost_bp@, s as int, x as int);
                        }
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if mq.ov_mask == 0u32 {
                            if !(causal && r == 3) {
                                assert((zc_bits & 0xffu8) == zc_bits) by (bit_vector);
                            }
                            let post_frame = crate::specs::Part1LegacyFrame {
                                plane: mq.ghost_plane@,
                                state: mq.ghost_bp@,
                                symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
                                statistics: mq.ghost_stats@,
                            };
                            fast_cleanup_cell_step(
                                w, h, pre_cell_flags, pre_cell_mag, cell_frame, post_frame,
                                x, (y0 + r) as usize, orientation, causal, true, sig, mid_mq, true,
                            );
                        }
                    }
                    r += 1;
                }
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost pre_clr = flags@; }
                flags[idx] &= 0xffff_ffff_ffff_ff0f;
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::specs::fast_clear_vis_col_preserves_plane(
                        w, h, pre_clr, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@, x, s,
                    );
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
                reveal_with_fuel(crate::specs::part1_legacy_rows, 2);
                reveal_with_fuel(crate::specs::part1_legacy_cleanup_rows, 2);
            }
            x += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            fast_cleanup_vis_next_stripe(w, h, flags@, mq.ghost_bp@, s);
            if mq.ov_mask == 0u32 {
                let done_next: nat = (y0 + rows) as nat;
                assert(done_next == if 4 * (s + 1) <= h { (4 * (s + 1)) as nat } else { h as nat });
                assert((y0 * w) as nat + (w * rows) as nat == done_next * (w as nat)) by (nonlinear_arith)
                    requires done_next == (y0 + rows) as nat;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(crate::specs::part1_legacy_stripes, 2);
            reveal_with_fuel(crate::specs::part1_legacy_columns, 2);
        }
        s += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        fast_cleanup_vis_done_to_zero(w, h, flags@, mag@, mq.ghost_plane@, mq.ghost_bp@);
        if mq.ov_mask == 0u32 {
            assert((if 4 * sh <= h { (4 * sh) as nat } else { h as nat }) == h as nat);
            assert((h as nat) * (w as nat) == (w * h) as nat) by (nonlinear_arith);
        }
    }
    *mq_out = mq;
}

#[cfg(verus_keep_ghost)]
verus! {

#[verifier::spinoff_prover]
proof fn fast_stats_bounded_le(stats: Tier1PassStatistics, cells: nat)
    requires
        fast_stats_bounded(stats, cells),
    ensures
        crate::specs::compact_statistics_le(stats, (16 * cells) as nat),
{
}

#[verifier::spinoff_prover]
proof fn fast_step_cleanup_segment(
    run: crate::specs::Part1LegacySegmentRun,
    ready_bp: crate::specs::Part1LegacyBitplane,
    post_plane: crate::specs::Tier1RawPlane,
    post_mq: crate::specs::Part1MqState,
    pass_stats: Tier1PassStatistics,
    w: usize,
    h: usize,
    pass_idx: u32,
)
    requires
        run.symbols is Mq,
        run.decoder.plane.width == w as u16 && run.decoder.plane.height == h as u16,
        run.decoder.plane.coefficients.len() == w * h && w * h <= 4096,
        run.decoder.next_pass == pass_idx && pass_idx < run.decoder.maximum_passes && pass_idx < 91u32,
        pass_idx % 3 == 0,
        !run.decoder.style.selective_arithmetic_coding_bypass,
        !run.decoder.style.reset_contexts,
        !run.decoder.style.terminate_all_passes,
        !run.decoder.style.segmentation_symbols,
        !run.decoder.style.predictable_termination,
        run.decoder.bitplane < 31u16,
        pass_idx + 1 < run.decoder.maximum_passes ==> run.decoder.bitplane > 0u16,
        match run.decoder.bitplane_state {
            None => crate::specs::part1_legacy_bitplane_initial(run.decoder.plane, run.decoder.bitplane) == Ok(ready_bp),
            Some(st) => st == ready_bp && st.significance_propagation_complete && st.magnitude_refinement_complete && !st.cleanup_complete,
        },
        ready_bp.width == w as u16 && ready_bp.height == h as u16,
        ready_bp.significant_before.len() == w * h && ready_bp.significance_visited.len() == w * h,
        ready_bp.bitplane == run.decoder.bitplane,
        crate::specs::compact_statistics_le(run.statistics, (16 * (w * h) * pass_idx) as nat),
        fast_stats_bounded(pass_stats, (w * h) as nat),
        crate::specs::part1_legacy_stripes(
            crate::specs::Part1LegacyFrame {
                plane: run.decoder.plane,
                state: ready_bp,
                symbols: run.symbols,
                statistics: crate::specs::tier1_statistics_zero(),
            },
            0, w as u16, h as u16, run.decoder.orientation, run.decoder.style.vertical_causal_context, 2u8,
        ) == (Ok::<(), crate::DecodeError>(()), crate::specs::Part1LegacyFrame {
            plane: post_plane,
            state: ready_bp,
            symbols: crate::specs::Part1LegacySymbols::Mq(post_mq),
            statistics: pass_stats,
        }),
    ensures
        ({
            let step = crate::specs::part1_legacy_segment_step(run);
            let merged = crate::specs::tier1_statistics_merge(run.statistics, pass_stats);
            let next_bp = if pass_idx + 1 < run.decoder.maximum_passes {
                (run.decoder.bitplane - 1) as u16
            } else {
                run.decoder.bitplane
            };
            step.0.is_ok()
                && merged.0.is_ok()
                && crate::specs::compact_statistics_le(merged.1, (16 * (w * h) * (pass_idx + 1)) as nat)
                && step.1 == crate::specs::Part1LegacySegmentRun {
                    decoder: crate::specs::Tier1DecoderState {
                        plane: post_plane,
                        next_pass: (pass_idx + 1) as u32,
                        bitplane: next_bp,
                        bitplane_state: None,
                        ..run.decoder
                    },
                    symbols: crate::specs::Part1LegacySymbols::Mq(post_mq),
                    statistics: merged.1,
                }
        }),
{
    assert(crate::specs::part1_tier1_pass_code(pass_idx as nat) == 2u8) by {
        assert(pass_idx % 3 == 0);
        if pass_idx == 0 {
            assert(crate::specs::part1_tier1_pass_code(0) == 2u8);
        } else {
            assert(((pass_idx - 1) as nat) % 3 == 2);
        }
    }
    fast_stats_bounded_le(pass_stats, (w * h) as nat);
    crate::specs::compact_total_merge(run.statistics, pass_stats, (w * h) as nat, pass_idx);
    reveal(crate::specs::part1_legacy_decode_pass);
    reveal(crate::specs::part1_legacy_segment_step);
}

#[verifier::spinoff_prover]
proof fn fast_step_sigprop_segment(
    run: crate::specs::Part1LegacySegmentRun,
    ready_bp: crate::specs::Part1LegacyBitplane,
    post_plane: crate::specs::Tier1RawPlane,
    post_bp: crate::specs::Part1LegacyBitplane,
    post_mq: crate::specs::Part1MqState,
    pass_stats: Tier1PassStatistics,
    w: usize,
    h: usize,
    pass_idx: u32,
)
    requires
        run.symbols is Mq,
        run.decoder.plane.width == w as u16 && run.decoder.plane.height == h as u16,
        run.decoder.plane.coefficients.len() == w * h && w * h <= 4096,
        run.decoder.next_pass == pass_idx && pass_idx < run.decoder.maximum_passes && pass_idx < 91u32,
        pass_idx % 3 == 1,
        !run.decoder.style.selective_arithmetic_coding_bypass,
        !run.decoder.style.reset_contexts,
        !run.decoder.style.terminate_all_passes,
        !run.decoder.style.segmentation_symbols,
        !run.decoder.style.predictable_termination,
        run.decoder.bitplane_state.is_none(),
        crate::specs::part1_legacy_bitplane_initial(run.decoder.plane, run.decoder.bitplane) == Ok(ready_bp),
        crate::specs::compact_statistics_le(run.statistics, (16 * (w * h) * pass_idx) as nat),
        fast_stats_bounded(pass_stats, (w * h) as nat),
        crate::specs::part1_legacy_stripes(
            crate::specs::Part1LegacyFrame {
                plane: run.decoder.plane,
                state: ready_bp,
                symbols: run.symbols,
                statistics: crate::specs::tier1_statistics_zero(),
            },
            0, w as u16, h as u16, run.decoder.orientation, run.decoder.style.vertical_causal_context, 0u8,
        ) == (Ok::<(), crate::DecodeError>(()), crate::specs::Part1LegacyFrame {
            plane: post_plane,
            state: post_bp,
            symbols: crate::specs::Part1LegacySymbols::Mq(post_mq),
            statistics: pass_stats,
        }),
    ensures
        ({
            let step = crate::specs::part1_legacy_segment_step(run);
            let merged = crate::specs::tier1_statistics_merge(run.statistics, pass_stats);
            let done_bp = crate::specs::Part1LegacyBitplane {
                significance_propagation_complete: true,
                ..post_bp
            };
            step.0.is_ok()
                && merged.0.is_ok()
                && crate::specs::compact_statistics_le(merged.1, (16 * (w * h) * (pass_idx + 1)) as nat)
                && step.1 == crate::specs::Part1LegacySegmentRun {
                    decoder: crate::specs::Tier1DecoderState {
                        plane: post_plane,
                        next_pass: (pass_idx + 1) as u32,
                        bitplane_state: Some(done_bp),
                        ..run.decoder
                    },
                    symbols: crate::specs::Part1LegacySymbols::Mq(post_mq),
                    statistics: merged.1,
                }
        }),
{
    assert(crate::specs::part1_tier1_pass_code(pass_idx as nat) == 0u8);
    fast_stats_bounded_le(pass_stats, (w * h) as nat);
    crate::specs::compact_total_merge(run.statistics, pass_stats, (w * h) as nat, pass_idx);
    reveal(crate::specs::part1_legacy_decode_pass);
    reveal(crate::specs::part1_legacy_segment_step);
}

#[verifier::spinoff_prover]
proof fn fast_step_magref_segment(
    run: crate::specs::Part1LegacySegmentRun,
    ready_bp: crate::specs::Part1LegacyBitplane,
    post_plane: crate::specs::Tier1RawPlane,
    post_mq: crate::specs::Part1MqState,
    pass_stats: Tier1PassStatistics,
    w: usize,
    h: usize,
    pass_idx: u32,
)
    requires
        run.symbols is Mq,
        run.decoder.plane.width == w as u16 && run.decoder.plane.height == h as u16,
        run.decoder.plane.coefficients.len() == w * h && w * h <= 4096,
        run.decoder.next_pass == pass_idx && pass_idx < run.decoder.maximum_passes && pass_idx < 91u32,
        pass_idx % 3 == 2,
        !run.decoder.style.selective_arithmetic_coding_bypass,
        !run.decoder.style.reset_contexts,
        !run.decoder.style.terminate_all_passes,
        !run.decoder.style.segmentation_symbols,
        !run.decoder.style.predictable_termination,
        run.decoder.bitplane_state == Some(ready_bp),
        ready_bp.width == w as u16 && ready_bp.height == h as u16,
        ready_bp.significant_before.len() == w * h && ready_bp.significance_visited.len() == w * h,
        ready_bp.significance_propagation_complete && !ready_bp.magnitude_refinement_complete && !ready_bp.cleanup_complete,
        crate::specs::compact_statistics_le(run.statistics, (16 * (w * h) * pass_idx) as nat),
        fast_stats_bounded(pass_stats, (w * h) as nat),
        crate::specs::part1_legacy_stripes(
            crate::specs::Part1LegacyFrame {
                plane: run.decoder.plane,
                state: ready_bp,
                symbols: run.symbols,
                statistics: crate::specs::tier1_statistics_zero(),
            },
            0, w as u16, h as u16, SubbandOrientation::Ll, run.decoder.style.vertical_causal_context, 1u8,
        ) == (Ok::<(), crate::DecodeError>(()), crate::specs::Part1LegacyFrame {
            plane: post_plane,
            state: ready_bp,
            symbols: crate::specs::Part1LegacySymbols::Mq(post_mq),
            statistics: pass_stats,
        }),
    ensures
        ({
            let step = crate::specs::part1_legacy_segment_step(run);
            let merged = crate::specs::tier1_statistics_merge(run.statistics, pass_stats);
            let done_bp = crate::specs::Part1LegacyBitplane {
                magnitude_refinement_complete: true,
                ..ready_bp
            };
            step.0.is_ok()
                && merged.0.is_ok()
                && crate::specs::compact_statistics_le(merged.1, (16 * (w * h) * (pass_idx + 1)) as nat)
                && step.1 == crate::specs::Part1LegacySegmentRun {
                    decoder: crate::specs::Tier1DecoderState {
                        plane: post_plane,
                        next_pass: (pass_idx + 1) as u32,
                        bitplane_state: Some(done_bp),
                        ..run.decoder
                    },
                    symbols: crate::specs::Part1LegacySymbols::Mq(post_mq),
                    statistics: merged.1,
                }
        }),
{
    assert(crate::specs::part1_tier1_pass_code(pass_idx as nat) == 1u8);
    fast_stats_bounded_le(pass_stats, (w * h) as nat);
    crate::specs::compact_total_merge(run.statistics, pass_stats, (w * h) as nat, pass_idx);
    reveal(crate::specs::part1_legacy_decode_pass);
    reveal(crate::specs::part1_legacy_segment_step);
}

#[verifier::spinoff_prover]
proof fn fast_lbp_sig_to_mag_progress(
    plane: crate::specs::Tier1RawPlane,
    state: crate::specs::Part1LegacyBitplane,
)
    requires
        plane.coefficients.len() == plane.width as nat * plane.height as nat,
        state.significant_before.len() == plane.coefficients.len(),
        crate::specs::fast_lbp_sigprop(plane, state),
    ensures
        crate::specs::fast_lbp_mag_progress(plane, state, 0, 0, 0, 0),
{
    let w = plane.width as int;
    let h = plane.height as int;
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h
        && (#[trigger] plane.coefficients[ty * w + tx]).significant implies {
            let done = (ty < 0) || (0 <= ty && ty < 0 && (tx < 0 || (tx == 0 && ty < 0)));
            plane.coefficients[ty * w + tx].legacy_bitplane == Some(
                if state.significant_before[ty * w + tx] && !done {
                    (state.bitplane + 1) as u16
                } else {
                    state.bitplane
                }
            )
        } by {
        assert(ty * w + tx < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h;
        let _c = plane.coefficients[ty * w + tx];
    }
}

#[verifier::spinoff_prover]
proof fn fast_vis_state_flag_update(
    w: usize,
    h: usize,
    flags: Seq<u64>,
    plane: crate::specs::Tier1RawPlane,
    s1: crate::specs::Part1LegacyBitplane,
    s2: crate::specs::Part1LegacyBitplane,
)
    requires
        crate::specs::fast_vis_match_state(w, h, flags, plane, s1),
        s2.width == s1.width,
        s2.height == s1.height,
        s2.significant_before == s1.significant_before,
        s2.significance_visited == s1.significance_visited,
    ensures
        crate::specs::fast_vis_match_state(w, h, flags, plane, s2),
{
    assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies {
        let f = flags[crate::specs::fast_flag_idx((w + 2) as int, tx, ty / 4)];
        let r = ty % 4;
        crate::specs::fast_vis_bit(f, r) == #[trigger] s2.significance_visited[ty * (w as int) + tx]
            && s2.significant_before[ty * (w as int) + tx]
                == (plane.coefficients[ty * (w as int) + tx].significant && !s2.significance_visited[ty * (w as int) + tx])
    } by {
        let _v = s1.significance_visited[ty * (w as int) + tx];
    }
}

} // verus!

/// Export packed 64-bit flags and shifted `u32` magnitudes into row-major compact `u64` words.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
        old(out)@.len() == w * h,
    ensures
        final(out)@.len() == w * h,
        crate::specs::private_legacy_compact_plane(w as u16, h as u16, final(out)@) == ghost_plane@,
))]
#[inline(never)]
fn export_compact_words(
    flags: &[u64],
    mag: &[u32],
    out: &mut [u64],
    w: usize,
    h: usize,
    #[cfg(verus_keep_ghost)] ghost_plane: Ghost<crate::specs::Tier1RawPlane>,
) {
    let fw = w + 2;
    #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
    let mut s = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= sh,
            sh == (h + 3) / 4,
            fw == w + 2,
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
            out@.len() == w * h,
            forall|ty: int, tx: int| 0 <= ty < h && ty < 4 * s && 0 <= tx < w ==>
                crate::specs::compact_coefficient(#[trigger] out@[ty * (w as int) + tx])
                    == ghost_plane@.coefficients[ty * (w as int) + tx],
        decreases sh - s,
    ))]
    while s < sh {
        let y0 = 4 * s;
        let rem = h - y0;
        let rows = if rem < 4 { rem } else { 4 };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < sh, sh == (h + 3) / 4, h <= 4096, fw == w + 2, w <= 4096;
        }
        let f_base = (s + 1) * fw + 1;
        let mut r = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < sh && r <= rows && 0 < rows && rows <= 4 && y0 == 4 * s && y0 + rows <= h,
                fw == w + 2 && f_base == (s + 1) * fw + 1,
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
                out@.len() == w * h,
                forall|ty: int, tx: int| 0 <= ty < h && ty < y0 + r && 0 <= tx < w ==>
                    crate::specs::compact_coefficient(#[trigger] out@[ty * (w as int) + tx])
                        == ghost_plane@.coefficients[ty * (w as int) + tx],
            decreases rows - r,
        ))]
        while r < rows {
            let y = y0 + r;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y * w + w <= w * h && w * h <= 4096) by (nonlinear_arith)
                    requires y < h, w * h <= 4096;
            }
            let row_off = y * w;
            let sig_bit = 1_u64 << r;
            let ref_bit = 1_u64 << (8 + r);
            let sign_bit = 1_u64 << (12 + r);
            let mut x = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s < sh && r < rows && 0 < rows && rows <= 4 && y0 == 4 * s && y == y0 + r && y < h,
                    x <= w && fw == w + 2 && f_base == (s + 1) * fw + 1 && row_off == y * w,
                    row_off + w <= w * h,
                    sig_bit == (1u64 << (r as u64)),
                    ref_bit == (1u64 << ((8 + r) as u64)),
                    sign_bit == (1u64 << ((12 + r) as u64)),
                    crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
                    out@.len() == w * h,
                    forall|ty: int, tx: int| 0 <= ty < h && (ty < y || (ty == y && tx < x)) && 0 <= tx < w ==>
                        crate::specs::compact_coefficient(#[trigger] out@[ty * (w as int) + tx])
                            == ghost_plane@.coefficients[ty * (w as int) + tx],
                decreases w - x,
            ))]
            while x < w {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::specs::fast_idx_bounds(w, h, x, s);
                    assert(f_base + x == (s + 1) * fw + (x + 1));
                }
                let f = flags[f_base + x];
                let p = row_off + x;
                let word = if (f & sig_bit) == 0 {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let _c = ghost_plane@.coefficients[p as int];
                        crate::specs::compact_empty_word();
                    }
                    EMPTY_WORD
                } else {
                    let m = mag[p];
                    let last_bp = m.trailing_zeros();
                    let raw_mag = (m & m.wrapping_sub(1)) >> 1;
                    let mut wd = u64::from(raw_mag) | (u64::from(last_bp) << 32) | WORD_SIG;
                    if (f & sign_bit) != 0 {
                        wd |= WORD_NEG;
                    }
                    if (f & ref_bit) != 0 {
                        wd |= WORD_REFINED;
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let c = ghost_plane@.coefficients[p as int];
                        assert(c.significant);
                        let neg = (f & sign_bit) != 0u64;
                        let refined = (f & ref_bit) != 0u64;
                        crate::specs::fast_export_word_equiv(m, c, neg, refined);
                        let bpu: u64 = vstd::std_specs::bits::u32_trailing_zeros(m) as u64;
                        let rmu: u64 = ((m & m.wrapping_sub(1u32)) >> 1u32) as u64;
                        assert(wd == (rmu
                            | (bpu << 32u64)
                            | 0x0000_0040_0000_0000u64
                            | (if neg { 0x0000_0080_0000_0000u64 } else { 0u64 })
                            | (if refined { 0x0000_0100_0000_0000u64 } else { 0u64 }))) by (bit_vector)
                            requires
                                bpu == (last_bp as u64),
                                rmu == (raw_mag as u64),
                                wd == ({
                                    let w0 = rmu | (bpu << 32u64) | 0x0000_0040_0000_0000u64;
                                    let w1 = if neg { w0 | 0x0000_0080_0000_0000u64 } else { w0 };
                                    if refined { w1 | 0x0000_0100_0000_0000u64 } else { w1 }
                                });
                        assert(crate::specs::compact_coefficient(wd) == c);
                    }
                    wd
                };
                out[p] = word;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|ty: int, tx: int| 0 <= ty < h && (ty < y || (ty == y && tx < x + 1)) && 0 <= tx < w implies
                        crate::specs::compact_coefficient(#[trigger] out@[ty * (w as int) + tx])
                            == ghost_plane@.coefficients[ty * (w as int) + tx] by {
                        if ty * (w as int) + tx == p as int {
                            crate::specs::compact_coordinate_injective(w, tx, ty, x as int, y as int);
                        }
                    }
                }
                x += 1;
            }
            r += 1;
        }
        s += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let exported = crate::specs::private_legacy_compact_plane(w as u16, h as u16, out@);
        assert(exported.coefficients.len() == ghost_plane@.coefficients.len());
        assert forall|i: int| 0 <= i < (w * h) as int implies
            exported.coefficients[i] == ghost_plane@.coefficients[i] by {
            let ty = i / (w as int);
            let tx = i % (w as int);
            assert(0 <= ty < h && 0 <= tx < w && ty * (w as int) + tx == i) by (nonlinear_arith)
                requires w > 0, h > 0, 0 <= i < w * h, ty == i / (w as int), tx == i % (w as int);
            let _w = out@[ty * (w as int) + tx];
        }
        assert(exported.coefficients =~= ghost_plane@.coefficients);
        assert(exported == ghost_plane@);
    }
}

/// Core multi-bitplane fast Legacy Tier-1 loop.
/// Returns `true` on clean completion (zero overflow), with `flags`/`mag` matching the final plane
/// of `part1_legacy_segment_run(init_run, passes)`.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires
        old(mq).mq_ok(),
        old(mq).ov_mask == 0u32,
        old(mq).ghost_mq@.work_units == 0u64,
        w > 0 && h > 0 && w <= 4096 && h <= 4096 && w * h <= 4096,
        effective_bitplanes > 0 && effective_bitplanes <= 31,
        passes > 0 && passes <= 3 * (effective_bitplanes as nat) - 2,
        ((passes as nat) * ((w * h) as nat) * 34nat + 64nat) <= old(mq).ghost_mq@.maximum_work_units as nat,
        old(mq).ghost_plane@ == crate::specs::private_legacy_empty_plane(w as u16, h as u16),
        crate::specs::fast_flags_match_plane(w, h, old(flags)@, old(mag)@, old(mq).ghost_plane@),
        crate::specs::fast_vis_all_zero(w, h, old(flags)@),
        init_decoder@.plane == old(mq).ghost_plane@,
        init_decoder@.orientation == orientation,
        init_decoder@.style.vertical_causal_context == causal,
        !init_decoder@.style.selective_arithmetic_coding_bypass,
        !init_decoder@.style.reset_contexts,
        !init_decoder@.style.terminate_all_passes,
        !init_decoder@.style.segmentation_symbols,
        !init_decoder@.style.predictable_termination,
        init_decoder@.maximum_passes == (3 * (effective_bitplanes as nat) - 2) as u32,
        init_decoder@.next_pass == 0u32,
        init_decoder@.bitplane == (effective_bitplanes - 1) as u16,
        init_decoder@.bitplane_state.is_none(),
    ensures
        ok ==> ({
            let init_run = crate::specs::Part1LegacySegmentRun {
                decoder: init_decoder@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: crate::specs::tier1_statistics_zero(),
            };
            let res = crate::specs::part1_legacy_segment_run(init_run, passes as nat);
            res.0.is_ok()
                && res.1.symbols is Mq
                && res.1.decoder.plane == final(mq).ghost_plane@
                && res.1.decoder.style == init_decoder@.style
                && res.1.decoder.decoded_segments == init_decoder@.decoded_segments
                && res.1.decoder.decoded_bytes == init_decoder@.decoded_bytes
                && crate::specs::fast_flags_match_plane(w, h, final(flags)@, final(mag)@, final(mq).ghost_plane@)
        }),
))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn decode_fast_legacy_core(
    mq: &mut FastMq<'_>,
    flags: &mut [u64],
    mag: &mut [u32],
    w: usize,
    h: usize,
    effective_bitplanes: u16,
    passes: u32,
    orientation: SubbandOrientation,
    causal: bool,
    #[cfg(verus_keep_ghost)] init_decoder: Ghost<crate::specs::Tier1DecoderState>,
) -> bool {
    let top_bp = effective_bitplanes - 1;
    let top_half = 1_u32 << u32::from(top_bp);
    let top_oneplushalf = (top_half << 1) | top_half;

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost init_run = crate::specs::Part1LegacySegmentRun {
            decoder: init_decoder@,
            symbols: crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            statistics: crate::specs::tier1_statistics_zero(),
        };
        let ghost mut cur_run = init_run;
        let ghost p0_bp = crate::specs::part1_legacy_bitplane_initial(mq.ghost_plane@, top_bp).get_Ok_0();
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let count = w * h;
        assert(passes <= 91u32 && count <= 4096usize);
        assert((passes as nat) * ((w * h) as nat) * 34nat + 64nat <= 91nat * 4096nat * 34nat + 64nat) by (nonlinear_arith)
            requires passes <= 91u32, w * h <= 4096usize;
        assert(((w * h) as nat) * 34nat <= (passes as nat) * ((w * h) as nat) * 34nat) by (nonlinear_arith)
            requires passes >= 1u32;
        mq.ghost_bp@ = p0_bp;
        mq.ghost_stats@ = crate::specs::tier1_statistics_zero();
        assert forall|tx: int, ty: int| 0 <= tx < w && 0 <= ty < h implies
            !(#[trigger] mq.ghost_plane@.coefficients[ty * (w as int) + tx]).significant by {
            assert(ty * (w as int) + tx < w * h) by (nonlinear_arith) requires 0 <= tx < w, 0 <= ty < h;
        }
        assert(fast_pass0_future_insig(w, h, mq.ghost_plane@, 0, 0, 0));
    }

    // Pass 0: top bitplane Cleanup.
    if !causal {
        pass_cleanup_first_noncausal(mq, flags, mag, w, h, orientation, top_oneplushalf);
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            fast_vis_all_zero_to_cleanup(w, h, flags@, mq.ghost_bp@, 0, 0);
        }
        pass_cleanup(mq, flags, mag, w, h, orientation, true, top_oneplushalf);
    }
    if mq.ov_mask != 0 {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let p0_frame = crate::specs::Part1LegacyFrame {
            plane: init_run.decoder.plane,
            state: p0_bp,
            symbols: init_run.symbols,
            statistics: crate::specs::tier1_statistics_zero(),
        };
        crate::specs::fast_lbp_cleanup_stripes(p0_frame, 0, w as u16, h as u16, orientation, causal);
        fast_step_cleanup_segment(init_run, p0_bp, mq.ghost_plane@, mq.ghost_mq@, mq.ghost_stats@, w, h, 0u32);
        let step0 = crate::specs::part1_legacy_segment_step(init_run);
        cur_run = step0.1;
        reveal_with_fuel(crate::specs::part1_legacy_segment_run, 2);
        assert(crate::specs::part1_legacy_segment_run(init_run, passes as nat)
            == crate::specs::part1_legacy_segment_run(cur_run, (passes - 1) as nat));
    }

    let mut pass_idx = 1_u32;
    let mut bp = top_bp;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1u32 <= pass_idx && pass_idx <= passes,
            passes <= 3 * (effective_bitplanes as nat) - 2 && effective_bitplanes <= 31,
            top_bp == (effective_bitplanes - 1) as u16,
            bp <= top_bp,
            pass_idx % 3 == 1 || pass_idx == passes,
            pass_idx < passes ==> (bp > 0u16 && cur_run.decoder.bitplane == (bp - 1) as u16),
            pass_idx < passes ==> pass_idx == (3 * ((top_bp as nat) - (bp as nat)) + 1) as u32,
            pass_idx < passes ==> cur_run.decoder.bitplane_state.is_none(),
            pass_idx < passes ==> crate::specs::fast_lbp_exact(mq.ghost_plane@, bp),
            pass_idx < passes ==> crate::specs::fast_vis_all_zero(w, h, flags@),
            mq.mq_ok(),
            mq.ov_mask == 0u32,
            mq.ghost_mq@.maximum_work_units == old(mq).ghost_mq@.maximum_work_units,
            ((passes as nat) * ((w * h) as nat) * 34nat + 64nat) <= mq.ghost_mq@.maximum_work_units as nat,
            mq.ghost_mq@.work_units as nat <= (pass_idx as nat) * ((w * h) as nat) * 34nat,
            w > 0 && h > 0 && w <= 4096 && h <= 4096 && w * h <= 4096,
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, mq.ghost_plane@),
            cur_run.symbols == crate::specs::Part1LegacySymbols::Mq(mq.ghost_mq@),
            cur_run.decoder.plane == mq.ghost_plane@,
            cur_run.decoder.orientation == orientation,
            cur_run.decoder.style == init_decoder@.style,
            cur_run.decoder.style.vertical_causal_context == causal,
            !cur_run.decoder.style.selective_arithmetic_coding_bypass,
            !cur_run.decoder.style.reset_contexts,
            !cur_run.decoder.style.terminate_all_passes,
            !cur_run.decoder.style.segmentation_symbols,
            !cur_run.decoder.style.predictable_termination,
            cur_run.decoder.maximum_passes == init_decoder@.maximum_passes,
            init_decoder@.maximum_passes == (3 * (effective_bitplanes as nat) - 2) as u32,
            cur_run.decoder.next_pass == pass_idx,
            cur_run.decoder.decoded_segments == init_decoder@.decoded_segments,
            cur_run.decoder.decoded_bytes == init_decoder@.decoded_bytes,
            crate::specs::compact_statistics_le(cur_run.statistics, (16 * (w * h) * pass_idx) as nat),
            init_run == (crate::specs::Part1LegacySegmentRun {
                decoder: init_decoder@,
                symbols: crate::specs::Part1LegacySymbols::Mq(old(mq).ghost_mq@),
                statistics: crate::specs::tier1_statistics_zero(),
            }),
            crate::specs::part1_legacy_segment_run(init_run, passes as nat)
                == crate::specs::part1_legacy_segment_run(cur_run, (passes - pass_idx) as nat),
        decreases passes - pass_idx,
    ))]
    while pass_idx < passes {
        bp -= 1;
        let half = 1_u32 << u32::from(bp);
        let oneplushalf = (half << 1) | half;

        // 1. Significance Propagation pass.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost sp_bp_init = crate::specs::part1_legacy_bitplane_initial(mq.ghost_plane@, bp).get_Ok_0();
            let ghost pre_sp_run = cur_run;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((pass_idx as nat + 1nat) * ((w * h) as nat) * 34nat <= (passes as nat) * ((w * h) as nat) * 34nat) by (nonlinear_arith)
                requires pass_idx < passes;
            assert((pass_idx as nat) * ((w * h) as nat) * 34nat + ((w * h) as nat) * 34nat == (pass_idx as nat + 1nat) * ((w * h) as nat) * 34nat) by (nonlinear_arith);
            assert((passes as nat) * ((w * h) as nat) * 34nat + 64nat <= 91nat * 4096nat * 34nat + 64nat) by (nonlinear_arith)
                requires passes <= 91u32, w * h <= 4096usize;
            fast_vis_all_zero_to_sigprop_state(w, h, flags@, mag@, mq.ghost_plane@, bp);
            mq.ghost_bp@ = sp_bp_init;
            mq.ghost_stats@ = crate::specs::tier1_statistics_zero();
        }
        pass_sigprop(mq, flags, mag, w, h, orientation, causal, oneplushalf);
        if mq.ov_mask != 0 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let sp_frame = crate::specs::Part1LegacyFrame {
                plane: pre_sp_run.decoder.plane,
                state: sp_bp_init,
                symbols: pre_sp_run.symbols,
                statistics: crate::specs::tier1_statistics_zero(),
            };
            assert(crate::specs::fast_lbp_sigprop(pre_sp_run.decoder.plane, sp_bp_init)) by {
                assert forall|i: int| 0 <= i < pre_sp_run.decoder.plane.coefficients.len()
                    && (#[trigger] pre_sp_run.decoder.plane.coefficients[i]).significant implies
                    pre_sp_run.decoder.plane.coefficients[i].legacy_bitplane == Some(
                        if sp_bp_init.significant_before[i] { (sp_bp_init.bitplane + 1) as u16 } else { sp_bp_init.bitplane }
                    ) by {
                    let _c = pre_sp_run.decoder.plane.coefficients[i];
                }
            }
            crate::specs::fast_lbp_sig_stripes(sp_frame, 0, w as u16, h as u16, orientation, causal);
            fast_step_sigprop_segment(
                pre_sp_run, sp_bp_init, mq.ghost_plane@, mq.ghost_bp@, mq.ghost_mq@, mq.ghost_stats@, w, h, pass_idx,
            );
            let step_sp = crate::specs::part1_legacy_segment_step(pre_sp_run);
            cur_run = step_sp.1;
            reveal_with_fuel(crate::specs::part1_legacy_segment_run, 2);
            assert(crate::specs::part1_legacy_segment_run(init_run, passes as nat)
                == crate::specs::part1_legacy_segment_run(cur_run, (passes - pass_idx - 1) as nat));
            let sp_bp_after = mq.ghost_bp@;
            mq.ghost_bp@ = cur_run.decoder.bitplane_state.get_Some_0();
            fast_vis_state_flag_update(w, h, flags@, mq.ghost_plane@, sp_bp_after, mq.ghost_bp@);
        }
        pass_idx += 1;
        if pass_idx >= passes {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_with_fuel(crate::specs::part1_legacy_segment_run, 1);
            }
            return true;
        }

        // 2. Magnitude Refinement pass.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mr_bp = mq.ghost_bp@;
            let ghost pre_mr_run = cur_run;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((pass_idx as nat + 1nat) * ((w * h) as nat) * 34nat <= (passes as nat) * ((w * h) as nat) * 34nat) by (nonlinear_arith)
                requires pass_idx < passes;
            assert((pass_idx as nat) * ((w * h) as nat) * 34nat + ((w * h) as nat) * 34nat == (pass_idx as nat + 1nat) * ((w * h) as nat) * 34nat) by (nonlinear_arith);
            mq.ghost_stats@ = crate::specs::tier1_statistics_zero();
            assert forall|i: int| 0 <= i < (w * h) as int && mq.ghost_bp@.significant_before[i] implies (
                mq.ghost_plane@.coefficients[i].significant
                && mq.ghost_plane@.coefficients[i].legacy_bitplane == Some((mq.ghost_bp@.bitplane + 1u16) as u16)
            ) by {
                let _c = mq.ghost_plane@.coefficients[i];
            }
        }
        pass_magref(mq, flags, mag, w, h, causal, half);
        if mq.ov_mask != 0 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            fast_lbp_sig_to_mag_progress(pre_mr_run.decoder.plane, mr_bp);
            let mr_frame = crate::specs::Part1LegacyFrame {
                plane: pre_mr_run.decoder.plane,
                state: mr_bp,
                symbols: pre_mr_run.symbols,
                statistics: crate::specs::tier1_statistics_zero(),
            };
            crate::specs::fast_lbp_mag_stripes(mr_frame, 0, w as u16, h as u16, causal);
            fast_step_magref_segment(
                pre_mr_run, mr_bp, mq.ghost_plane@, mq.ghost_mq@, mq.ghost_stats@, w, h, pass_idx,
            );
            let step_mr = crate::specs::part1_legacy_segment_step(pre_mr_run);
            cur_run = step_mr.1;
            reveal_with_fuel(crate::specs::part1_legacy_segment_run, 2);
            assert(crate::specs::part1_legacy_segment_run(init_run, passes as nat)
                == crate::specs::part1_legacy_segment_run(cur_run, (passes - pass_idx - 1) as nat));
            mq.ghost_bp@ = cur_run.decoder.bitplane_state.get_Some_0();
            fast_vis_state_flag_update(w, h, flags@, mq.ghost_plane@, mr_bp, mq.ghost_bp@);
        }
        pass_idx += 1;
        if pass_idx >= passes {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_with_fuel(crate::specs::part1_legacy_segment_run, 1);
            }
            return true;
        }

        // 3. Cleanup pass.
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost cu_bp = mq.ghost_bp@;
            let ghost pre_cu_run = cur_run;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((pass_idx as nat + 1nat) * ((w * h) as nat) * 34nat <= (passes as nat) * ((w * h) as nat) * 34nat) by (nonlinear_arith)
                requires pass_idx < passes;
            assert((pass_idx as nat) * ((w * h) as nat) * 34nat + ((w * h) as nat) * 34nat == (pass_idx as nat + 1nat) * ((w * h) as nat) * 34nat) by (nonlinear_arith);
            fast_vis_state_to_cleanup(w, h, flags@, mq.ghost_plane@, cu_bp);
            mq.ghost_stats@ = crate::specs::tier1_statistics_zero();
        }
        pass_cleanup(mq, flags, mag, w, h, orientation, causal, oneplushalf);
        if mq.ov_mask != 0 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let cu_frame = crate::specs::Part1LegacyFrame {
                plane: pre_cu_run.decoder.plane,
                state: cu_bp,
                symbols: pre_cu_run.symbols,
                statistics: crate::specs::tier1_statistics_zero(),
            };
            crate::specs::fast_lbp_cleanup_stripes(cu_frame, 0, w as u16, h as u16, orientation, causal);
            fast_step_cleanup_segment(
                pre_cu_run, cu_bp, mq.ghost_plane@, mq.ghost_mq@, mq.ghost_stats@, w, h, pass_idx,
            );
            let step_cu = crate::specs::part1_legacy_segment_step(pre_cu_run);
            cur_run = step_cu.1;
            reveal_with_fuel(crate::specs::part1_legacy_segment_run, 2);
            assert(crate::specs::part1_legacy_segment_run(init_run, passes as nat)
                == crate::specs::part1_legacy_segment_run(cur_run, (passes - pass_idx - 1) as nat));
        }
        pass_idx += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(crate::specs::part1_legacy_segment_run, 1);
    }
    true
}

const DIRECT_MAX_5_3_INPUT: u32 = 134_217_728;
const DIRECT_MAX_9_7_INPUT: i64 = 67_108_864;

/// Single-row cell helper for full 4-row column-major 5/3 direct-to-`i32` export.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires
        r < 4,
        x < w && 4 * s + 4 <= h,
        dst_idx < old(plane)@.len(),
        crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
        f == flags@[((s + 1) * (w + 2) + (x + 1)) as int],
        m_row@.len() == w && m_row@[x as int] == mag@[((4 * s + r) * w + x) as int],
        old(plane)@[dst_idx as int] == 0i32,
    ensures
        final(plane)@.len() == old(plane)@.len(),
        !*final(nz) ==> !*old(nz),
        ok ==> ({
            let p = (4 * s + r) * w + x;
            let values = crate::specs::part2_fused_values(ghost_plane@, 0u8, 1i64, true);
            let c_spec = ghost_plane@.coefficients[p as int];
            let mv = crate::specs::part2_narrow_magnitude(c_spec);
            mv.is_some()
                && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                    <= crate::specs::part2_fused_maximum(1i64, true)
                && -134_217_728i64 <= values[p as int]
                && values[p as int] <= 134_217_728i64
                && final(plane)@[dst_idx as int] == values[p as int] as i32
                && (forall|i: int| 0 <= i < old(plane)@.len() && i != dst_idx as int ==>
                    #[trigger] final(plane)@[i] == old(plane)@[i])
                && ((f & (1u64 << (r as u64))) != 0u64 ==> *final(nz))
                && (!*final(nz) ==> final(plane)@[dst_idx as int] == 0i32)
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn export_5_3_cell(
    f: u64,
    m_row: &[u32],
    x: usize,
    r: usize,
    plane: &mut [i32],
    dst_idx: usize,
    nz: &mut bool,
    #[cfg(verus_keep_ghost)] w: usize,
    #[cfg(verus_keep_ghost)] h: usize,
    #[cfg(verus_keep_ghost)] s: usize,
    #[cfg(verus_keep_ghost)] flags: Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] mag: Ghost<Seq<u32>>,
    #[cfg(verus_keep_ghost)] ghost_plane: Ghost<crate::specs::Tier1RawPlane>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
        assert((4 * s + r) * w + x < w * h) by (nonlinear_arith)
            requires x < w, 4 * s + 4 <= h, r < 4;
    }
    if (f & (1_u64 << r)) != 0 {
        let raw = m_row[x] >> 1;
        if raw > DIRECT_MAX_5_3_INPUT {
            return false;
        }
        let v = raw as i32;
        let sample = if (f & (1_u64 << (12 + r))) != 0 {
            -v
        } else {
            v
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = (4 * s + r) * w + x;
            let c = ghost_plane@.coefficients[p as int];
            assert(c.significant);
            let neg = (f & (1u64 << ((12 + r) as u64))) != 0u64;
            assert(neg == c.negative);
            crate::specs::fast_direct_5_3_sample_equiv(m_row@[x as int], c, neg);
        }
        plane[dst_idx] = sample;
        *nz = true;
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = (4 * s + r) * w + x;
            let c = ghost_plane@.coefficients[p as int];
            assert(!c.significant);
            crate::specs::fast_direct_empty_sample_equiv(c, 1i64, true);
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires
        crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
        stride > 0 && plan_h > 0,
        old(plane)@.len() == stride * plan_h,
        dst_x + w <= stride && dst_y + h <= plan_h,
        forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==>
            #[trigger] old(plane)@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
    ensures
        final(plane)@.len() == old(plane)@.len(),
        ok ==> ({
            let values = crate::specs::part2_fused_values(ghost_plane@, 0u8, 1i64, true);
            (forall|k: int| 0 <= k < (w * h) as int ==> {
                let c_spec = #[trigger] ghost_plane@.coefficients[k];
                let mv = crate::specs::part2_narrow_magnitude(c_spec);
                mv.is_some()
                    && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                        <= crate::specs::part2_fused_maximum(1i64, true)
                    && -134_217_728i64 <= values[k]
                    && values[k] <= 134_217_728i64
            })
            && (forall|pr: int, pc: int| #![trigger final(plane)@[pr * (stride as int) + pc]]
                0 <= pr < plan_h && 0 <= pc < stride ==> {
                    let in_block = dst_y as int <= pr && pr < (dst_y + h) as int
                        && dst_x as int <= pc && pc < (dst_x + w) as int;
                    final(plane)@[pr * (stride as int) + pc] == if in_block {
                        values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                    } else {
                        old(plane)@[pr * (stride as int) + pc]
                    }
                })
            && (!*final(nonzero) ==> (!*old(nonzero)
                && forall|pr: int, pc: int| #![trigger final(plane)@[pr * (stride as int) + pc]]
                    dst_y as int <= pr && pr < (dst_y + h) as int
                        && dst_x as int <= pc && pc < (dst_x + w) as int ==>
                        final(plane)@[pr * (stride as int) + pc] == 0i32))
        }),
))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn export_fast_legacy_5_3_to_i32_plane(
    flags: &[u64],
    mag: &[u32],
    w: usize,
    h: usize,
    plane: &mut [i32],
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plan_h: usize,
    nonzero: &mut bool,
    #[cfg(verus_keep_ghost)] ghost_plane: Ghost<crate::specs::Tier1RawPlane>,
) -> bool {
    let fw = w + 2;
    let full_stripes = h / 4;
    #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
    let plane_len = plane.len();
    let max_5_3 = DIRECT_MAX_5_3_INPUT;
    let mut nz = *nonzero;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost orig_plane = plane@;
        let ghost orig_nz = *nonzero;
        let ghost values = crate::specs::part2_fused_values(ghost_plane@, 0u8, 1i64, true);
    }
    let mut s = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= full_stripes,
            full_stripes == h / 4,
            sh == (h + 3) / 4,
            fw == w + 2,
            max_5_3 == 134_217_728u32,
            stride > 0 && plan_h > 0,
            orig_plane == old(plane)@,
            plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
            dst_x + w <= stride && dst_y + h <= plan_h,
            orig_nz == *old(nonzero),
            !nz ==> !orig_nz,
            values == crate::specs::part2_fused_values(ghost_plane@, 0u8, 1i64, true),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
            forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==>
                #[trigger] orig_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
            forall|ty: int, tx: int| 0 <= ty < h && ty < 4 * s && 0 <= tx < w ==> {
                let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                let mv = crate::specs::part2_narrow_magnitude(c_spec);
                mv.is_some()
                    && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                        <= crate::specs::part2_fused_maximum(1i64, true)
                    && -134_217_728i64 <= values[ty * (w as int) + tx]
                    && values[ty * (w as int) + tx] <= 134_217_728i64
            },
            forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                0 <= pr < plan_h && 0 <= pc < stride ==> {
                    let in_written = dst_y as int <= pr && pr < dst_y as int + 4 * (s as int)
                        && dst_x as int <= pc && pc < (dst_x + w) as int;
                    plane@[pr * (stride as int) + pc] == if in_written {
                        values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                    } else {
                        orig_plane[pr * (stride as int) + pc]
                    }
                },
            !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                dst_y as int <= pr && pr < dst_y as int + 4 * (s as int)
                    && dst_x as int <= pc && pc < (dst_x + w) as int ==>
                    plane@[pr * (stride as int) + pc] == 0i32,
        decreases full_stripes - s,
    ))]
    while s < full_stripes {
        let y0 = 4 * s;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(y0 + 4 <= h);
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < full_stripes, full_stripes == h / 4, h <= 4096, fw == w + 2, w <= 4096;
            crate::specs::fast_idx_bounds(w, h, 0, s);
            assert((s + 1) * fw + 1 + w <= flags@.len()) by (nonlinear_arith)
                requires s < full_stripes, full_stripes <= sh, sh == (h + 3) / 4, fw == w + 2,
                    flags@.len() >= fw * (sh + 2);
            assert(
                y0 * w + w == (y0 + 1) * w
                && y0 * w + 2 * w == (y0 + 2) * w
                && y0 * w + 3 * w == (y0 + 3) * w
                && y0 * w + 4 * w == (y0 + 4) * w
                && (y0 + 4) * w <= w * h && w * h <= 4096
            ) by (nonlinear_arith)
                requires y0 + 4 <= h, w * h <= 4096;
            assert(
                (dst_y + y0) * stride + dst_x + stride == (dst_y + y0 + 1) * stride + dst_x
                && (dst_y + y0) * stride + dst_x + 2 * stride == (dst_y + y0 + 2) * stride + dst_x
                && (dst_y + y0) * stride + dst_x + 3 * stride == (dst_y + y0 + 3) * stride + dst_x
                && (dst_y + y0 + 3) * stride + dst_x + w <= stride * plan_h
                && (dst_y + y0 + 3) * stride + dst_x + w <= usize::MAX
                && (dst_y + y0) * stride + dst_x <= usize::MAX
                && (dst_y + y0) * stride <= usize::MAX
            ) by (nonlinear_arith)
                requires y0 + 4 <= h, dst_x + w <= stride, dst_y + h <= plan_h,
                    stride * plan_h == plane_len, plane_len <= usize::MAX;
        }
        let f_base = (s + 1) * fw + 1;
        let f_row = &flags[f_base..f_base + w];
        let r0_off = y0 * w;
        let r1_off = r0_off + w;
        let r2_off = r1_off + w;
        let r3_off = r2_off + w;
        let m0 = &mag[r0_off..r0_off + w];
        let m1 = &mag[r1_off..r1_off + w];
        let m2 = &mag[r2_off..r2_off + w];
        let m3 = &mag[r3_off..r3_off + w];
        let d0 = (dst_y + y0) * stride + dst_x;
        let d1 = d0 + stride;
        let d2 = d1 + stride;
        let d3 = d2 + stride;
        if d3 + w > plane_len {
            return false;
        }
        let mut x = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < full_stripes && full_stripes == h / 4 && y0 == 4 * s && y0 + 4 <= h,
                x <= w && fw == w + 2 && f_base == (s + 1) * fw + 1 && f_base + w <= flags@.len(),
                f_row@.len() == w && f_row@ == flags@.subrange(f_base as int, (f_base + w) as int),
                r0_off == y0 * w && r1_off == r0_off + w && r2_off == r1_off + w && r3_off == r2_off + w,
                r1_off == (y0 + 1) * w && r2_off == (y0 + 2) * w && r3_off == (y0 + 3) * w,
                r3_off + w <= w * h && r3_off + w <= mag@.len(),
                m0@.len() == w && m0@ == mag@.subrange(r0_off as int, (r0_off + w) as int),
                m1@.len() == w && m1@ == mag@.subrange(r1_off as int, (r1_off + w) as int),
                m2@.len() == w && m2@ == mag@.subrange(r2_off as int, (r2_off + w) as int),
                m3@.len() == w && m3@ == mag@.subrange(r3_off as int, (r3_off + w) as int),
                d0 == (dst_y + y0) * stride + dst_x,
                d1 == d0 + stride && d2 == d1 + stride && d3 == d2 + stride,
                d1 == (dst_y + y0 + 1) * stride + dst_x,
                d2 == (dst_y + y0 + 2) * stride + dst_x,
                d3 == (dst_y + y0 + 3) * stride + dst_x,
                d3 + w <= plane_len,
                max_5_3 == 134_217_728u32,
                stride > 0 && plan_h > 0,
                orig_plane == old(plane)@,
                plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
                dst_x + w <= stride && dst_y + h <= plan_h,
                orig_nz == *old(nonzero),
                !nz ==> !orig_nz,
                values == crate::specs::part2_fused_values(ghost_plane@, 0u8, 1i64, true),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
                forall|r0: int, c0: int| 0 <= r0 < h && 0 <= c0 < w ==>
                    #[trigger] orig_plane[(dst_y as int + r0) * (stride as int) + (dst_x as int + c0)] == 0i32,
                forall|ty: int, tx: int| 0 <= ty < h && (ty < y0 || (ty < y0 + 4 && tx < x)) && 0 <= tx < w ==> {
                    let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                    let mv = crate::specs::part2_narrow_magnitude(c_spec);
                    mv.is_some()
                        && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                            <= crate::specs::part2_fused_maximum(1i64, true)
                        && -134_217_728i64 <= values[ty * (w as int) + tx]
                        && values[ty * (w as int) + tx] <= 134_217_728i64
                },
                forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    0 <= pr < plan_h && 0 <= pc < stride ==> {
                        let in_written = (dst_y as int <= pr && pr < (dst_y + y0) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int)
                            || ((dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int
                                && dst_x as int <= pc && pc < (dst_x + x) as int);
                        plane@[pr * (stride as int) + pc] == if in_written {
                            values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                        } else {
                            orig_plane[pr * (stride as int) + pc]
                        }
                    },
                !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    ((dst_y as int <= pr && pr < (dst_y + y0) as int
                        && dst_x as int <= pc && pc < (dst_x + w) as int)
                        || ((dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int
                            && dst_x as int <= pc && pc < (dst_x + x) as int)) ==>
                        plane@[pr * (stride as int) + pc] == 0i32,
            decreases w - x,
        ))]
        while x < w {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(f_base + x == (s + 1) * fw + (x + 1));
                assert(f_row@[x as int] == flags@[(f_base + x) as int]);
                assert(m0@[x as int] == mag@[(r0_off + x) as int]);
                assert(m1@[x as int] == mag@[(r1_off + x) as int]);
                assert(m2@[x as int] == mag@[(r2_off + x) as int]);
                assert(m3@[x as int] == mag@[(r3_off + x) as int]);
            }
            let f = f_row[x];
            if (f & 0xf) == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(
                        (f & (1u64 << 0u64)) == 0u64
                        && (f & (1u64 << 1u64)) == 0u64
                        && (f & (1u64 << 2u64)) == 0u64
                        && (f & (1u64 << 3u64)) == 0u64
                    ) by (bit_vector) requires (f & 0xfu64) == 0u64;
                    let c0 = ghost_plane@.coefficients[(r0_off + x) as int];
                    let c1 = ghost_plane@.coefficients[(r1_off + x) as int];
                    let c2 = ghost_plane@.coefficients[(r2_off + x) as int];
                    let c3 = ghost_plane@.coefficients[(r3_off + x) as int];
                    assert(!c0.significant && !c1.significant && !c2.significant && !c3.significant);
                    crate::specs::fast_direct_empty_sample_equiv(c0, 1i64, true);
                    crate::specs::fast_direct_empty_sample_equiv(c1, 1i64, true);
                    crate::specs::fast_direct_empty_sample_equiv(c2, 1i64, true);
                    crate::specs::fast_direct_empty_sample_equiv(c3, 1i64, true);
                    let _ = orig_plane[(dst_y as int + (y0 as int)) * (stride as int) + (dst_x as int + (x as int))];
                    let _ = orig_plane[(dst_y as int + (y0 as int + 1)) * (stride as int) + (dst_x as int + (x as int))];
                    let _ = orig_plane[(dst_y as int + (y0 as int + 2)) * (stride as int) + (dst_x as int + (x as int))];
                    let _ = orig_plane[(dst_y as int + (y0 as int + 3)) * (stride as int) + (dst_x as int + (x as int))];
                    assert(plane@[((dst_y + y0) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    assert(plane@[((dst_y + y0 + 1) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    assert(plane@[((dst_y + y0 + 2) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    assert(plane@[((dst_y + y0 + 3) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    assert forall|ty: int, tx: int| 0 <= ty < h && (ty < y0 || (ty < y0 + 4 && tx < x + 1)) && 0 <= tx < w implies {
                        let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                        let mv = crate::specs::part2_narrow_magnitude(c_spec);
                        mv.is_some()
                            && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                                <= crate::specs::part2_fused_maximum(1i64, true)
                            && -134_217_728i64 <= values[ty * (w as int) + tx]
                            && values[ty * (w as int) + tx] <= 134_217_728i64
                    } by {
                        if y0 as int <= ty && ty < (y0 + 4) as int && tx == x as int {
                            assert(ty == y0 as int || ty == y0 as int + 1 || ty == y0 as int + 2 || ty == y0 as int + 3);
                        }
                    }
                    assert forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                        0 <= pr < plan_h && 0 <= pc < stride implies {
                            let in_written = (dst_y as int <= pr && pr < (dst_y + y0) as int
                                && dst_x as int <= pc && pc < (dst_x + w) as int)
                                || ((dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int
                                    && dst_x as int <= pc && pc < (dst_x + x + 1) as int);
                            plane@[pr * (stride as int) + pc] == if in_written {
                                values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                            } else {
                                orig_plane[pr * (stride as int) + pc]
                            }
                        } by {
                        if (dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int && pc == (dst_x + x) as int {
                            assert(pr == (dst_y + y0) as int || pr == (dst_y + y0 + 1) as int
                                || pr == (dst_y + y0 + 2) as int || pr == (dst_y + y0 + 3) as int);
                        }
                    }
                }
                x += 1;
                continue;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let _ = orig_plane[(dst_y as int + (y0 as int)) * (stride as int) + (dst_x as int + (x as int))];
                let _ = orig_plane[(dst_y as int + (y0 as int + 1)) * (stride as int) + (dst_x as int + (x as int))];
                let _ = orig_plane[(dst_y as int + (y0 as int + 2)) * (stride as int) + (dst_x as int + (x as int))];
                let _ = orig_plane[(dst_y as int + (y0 as int + 3)) * (stride as int) + (dst_x as int + (x as int))];
                assert(d0 + x < d1 + x && d1 + x < d2 + x && d2 + x < d3 + x && d3 + x < plane_len);
                let _ = plane@[(dst_y + y0) as int * (stride as int) + (dst_x + x) as int];
                let _ = plane@[(dst_y + y0 + 1) as int * (stride as int) + (dst_x + x) as int];
                let _ = plane@[(dst_y + y0 + 2) as int * (stride as int) + (dst_x + x) as int];
                let _ = plane@[(dst_y + y0 + 3) as int * (stride as int) + (dst_x + x) as int];
            }
            if !export_5_3_cell(
                f,
                m0,
                x,
                0,
                plane,
                d0 + x,
                &mut nz,
                #[cfg(verus_keep_ghost)]
                w,
                #[cfg(verus_keep_ghost)]
                h,
                #[cfg(verus_keep_ghost)]
                s,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(flags@)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(mag@)),
                #[cfg(verus_keep_ghost)]
                ghost_plane,
            ) {
                return false;
            }
            if !export_5_3_cell(
                f,
                m1,
                x,
                1,
                plane,
                d1 + x,
                &mut nz,
                #[cfg(verus_keep_ghost)]
                w,
                #[cfg(verus_keep_ghost)]
                h,
                #[cfg(verus_keep_ghost)]
                s,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(flags@)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(mag@)),
                #[cfg(verus_keep_ghost)]
                ghost_plane,
            ) {
                return false;
            }
            if !export_5_3_cell(
                f,
                m2,
                x,
                2,
                plane,
                d2 + x,
                &mut nz,
                #[cfg(verus_keep_ghost)]
                w,
                #[cfg(verus_keep_ghost)]
                h,
                #[cfg(verus_keep_ghost)]
                s,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(flags@)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(mag@)),
                #[cfg(verus_keep_ghost)]
                ghost_plane,
            ) {
                return false;
            }
            if !export_5_3_cell(
                f,
                m3,
                x,
                3,
                plane,
                d3 + x,
                &mut nz,
                #[cfg(verus_keep_ghost)]
                w,
                #[cfg(verus_keep_ghost)]
                h,
                #[cfg(verus_keep_ghost)]
                s,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(flags@)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(mag@)),
                #[cfg(verus_keep_ghost)]
                ghost_plane,
            ) {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(
                    (f & (1u64 << 0u64)) != 0u64
                    || (f & (1u64 << 1u64)) != 0u64
                    || (f & (1u64 << 2u64)) != 0u64
                    || (f & (1u64 << 3u64)) != 0u64
                ) by (bit_vector) requires (f & 0xfu64) != 0u64;
                assert(nz);
                assert forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    0 <= pr < plan_h && 0 <= pc < stride implies {
                        let in_written = (dst_y as int <= pr && pr < (dst_y + y0) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int)
                            || ((dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int
                                && dst_x as int <= pc && pc < (dst_x + x + 1) as int);
                        plane@[pr * (stride as int) + pc] == if in_written {
                            values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                        } else {
                            orig_plane[pr * (stride as int) + pc]
                        }
                    } by {
                    let idx_p = pr * (stride as int) + pc;
                    assert(0 <= idx_p && idx_p < plane_len as int) by (nonlinear_arith)
                        requires 0 <= pr < plan_h, 0 <= pc < stride,
                            stride * plan_h == plane_len, idx_p == pr * (stride as int) + pc;
                    crate::specs::rowwise_index(pr, pc, stride as int);
                    if idx_p == (d0 + x) as int {
                        crate::specs::rowwise_index((dst_y + y0) as int, (dst_x + x) as int, stride as int);
                    } else if idx_p == (d1 + x) as int {
                        crate::specs::rowwise_index((dst_y + y0 + 1) as int, (dst_x + x) as int, stride as int);
                    } else if idx_p == (d2 + x) as int {
                        crate::specs::rowwise_index((dst_y + y0 + 2) as int, (dst_x + x) as int, stride as int);
                    } else if idx_p == (d3 + x) as int {
                        crate::specs::rowwise_index((dst_y + y0 + 3) as int, (dst_x + x) as int, stride as int);
                    }
                }
                assert forall|ty: int, tx: int| 0 <= ty < h && (ty < y0 || (ty < y0 + 4 && tx < x + 1)) && 0 <= tx < w implies {
                    let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                    let mv = crate::specs::part2_narrow_magnitude(c_spec);
                    mv.is_some()
                        && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                            <= crate::specs::part2_fused_maximum(1i64, true)
                        && -134_217_728i64 <= values[ty * (w as int) + tx]
                        && values[ty * (w as int) + tx] <= 134_217_728i64
                } by {
                    if y0 as int <= ty && ty < (y0 + 4) as int && tx == x as int {
                        assert(ty == y0 as int || ty == y0 as int + 1 || ty == y0 as int + 2 || ty == y0 as int + 3);
                    }
                }
            }
            x += 1;
        }
        s += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= sh,
            sh == (h + 3) / 4,
            fw == w + 2,
            max_5_3 == 134_217_728u32,
            stride > 0 && plan_h > 0,
            orig_plane == old(plane)@,
            plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
            dst_x + w <= stride && dst_y + h <= plan_h,
            orig_nz == *old(nonzero),
            !nz ==> !orig_nz,
            values == crate::specs::part2_fused_values(ghost_plane@, 0u8, 1i64, true),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
            forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==>
                #[trigger] orig_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
            forall|ty: int, tx: int| 0 <= ty < h && ty < 4 * s && 0 <= tx < w ==> {
                let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                let mv = crate::specs::part2_narrow_magnitude(c_spec);
                mv.is_some()
                    && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                        <= crate::specs::part2_fused_maximum(1i64, true)
                    && -134_217_728i64 <= values[ty * (w as int) + tx]
                    && values[ty * (w as int) + tx] <= 134_217_728i64
            },
            forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                0 <= pr < plan_h && 0 <= pc < stride ==> {
                    let done_h: int = if 4 * s <= h { 4 * (s as int) } else { h as int };
                    let in_written = dst_y as int <= pr && pr < dst_y as int + done_h
                        && dst_x as int <= pc && pc < (dst_x + w) as int;
                    plane@[pr * (stride as int) + pc] == if in_written {
                        values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                    } else {
                        orig_plane[pr * (stride as int) + pc]
                    }
                },
            !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                dst_y as int <= pr && pr < dst_y as int + (if 4 * s <= h { 4 * (s as int) } else { h as int })
                    && dst_x as int <= pc && pc < (dst_x + w) as int ==>
                    plane@[pr * (stride as int) + pc] == 0i32,
        decreases sh - s,
    ))]
    while s < sh {
        let y0 = 4 * s;
        let rem = h - y0;
        let rows = if rem < 4 { rem } else { 4 };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < sh, sh == (h + 3) / 4, h <= 4096, fw == w + 2, w <= 4096;
            crate::specs::fast_idx_bounds(w, h, 0, s);
            assert((s + 1) * fw + 1 + w <= flags@.len()) by (nonlinear_arith)
                requires s < sh, sh == (h + 3) / 4, fw == w + 2,
                    flags@.len() >= fw * (sh + 2);
        }
        let f_base = (s + 1) * fw + 1;
        let f_row = &flags[f_base..f_base + w];
        let mut r = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < sh && r <= rows && 0 < rows && rows <= 4 && y0 == 4 * s && y0 + rows <= h,
                fw == w + 2 && f_base == (s + 1) * fw + 1 && f_base + w <= flags@.len(),
                f_row@.len() == w && f_row@ == flags@.subrange(f_base as int, (f_base + w) as int),
                max_5_3 == 134_217_728u32,
                stride > 0 && plan_h > 0,
                orig_plane == old(plane)@,
                plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
                dst_x + w <= stride && dst_y + h <= plan_h,
                orig_nz == *old(nonzero),
                !nz ==> !orig_nz,
                values == crate::specs::part2_fused_values(ghost_plane@, 0u8, 1i64, true),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
                forall|r0: int, c0: int| 0 <= r0 < h && 0 <= c0 < w ==>
                    #[trigger] orig_plane[(dst_y as int + r0) * (stride as int) + (dst_x as int + c0)] == 0i32,
                forall|ty: int, tx: int| 0 <= ty < h && ty < y0 + r && 0 <= tx < w ==> {
                    let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                    let mv = crate::specs::part2_narrow_magnitude(c_spec);
                    mv.is_some()
                        && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                            <= crate::specs::part2_fused_maximum(1i64, true)
                        && -134_217_728i64 <= values[ty * (w as int) + tx]
                        && values[ty * (w as int) + tx] <= 134_217_728i64
                },
                forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    0 <= pr < plan_h && 0 <= pc < stride ==> {
                        let in_written = dst_y as int <= pr && pr < (dst_y + y0 + r) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int;
                        plane@[pr * (stride as int) + pc] == if in_written {
                            values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                        } else {
                            orig_plane[pr * (stride as int) + pc]
                        }
                    },
                !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    dst_y as int <= pr && pr < (dst_y + y0 + r) as int
                        && dst_x as int <= pc && pc < (dst_x + w) as int ==>
                        plane@[pr * (stride as int) + pc] == 0i32,
            decreases rows - r,
        ))]
        while r < rows {
            let y = y0 + r;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y * w + w <= w * h && w * h <= 4096) by (nonlinear_arith)
                    requires y < h, w * h <= 4096;
                assert((dst_y + y) * stride + dst_x + w <= stride * plan_h
                    && (dst_y + y) * stride + dst_x + w <= usize::MAX
                    && (dst_y + y) * stride + dst_x <= usize::MAX
                    && (dst_y + y) * stride <= usize::MAX) by (nonlinear_arith)
                    requires y < h, dst_x + w <= stride, dst_y + h <= plan_h,
                        stride * plan_h == plane_len, plane_len <= usize::MAX;
            }
            let row_off = y * w;
            let dst_start = (dst_y + y) * stride + dst_x;
            if dst_start + w > plane_len {
                return false;
            }
            let m_row = &mag[row_off..row_off + w];
            let sig_bit = 1_u64 << r;
            let sign_bit = 1_u64 << (12 + r);
            let mut x = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s < sh && r < rows && 0 < rows && rows <= 4 && y0 == 4 * s && y == y0 + r && y < h,
                    x <= w && fw == w + 2 && f_base == (s + 1) * fw + 1 && f_base + w <= flags@.len(),
                    row_off == y * w && row_off + w <= w * h && row_off + w <= mag@.len(),
                    dst_start == (dst_y + y) * stride + dst_x && dst_start + w <= plane_len,
                    f_row@.len() == w && f_row@ == flags@.subrange(f_base as int, (f_base + w) as int),
                    m_row@.len() == w && m_row@ == mag@.subrange(row_off as int, (row_off + w) as int),
                    sig_bit == (1u64 << (r as u64)),
                    sign_bit == (1u64 << ((12 + r) as u64)),
                    max_5_3 == 134_217_728u32,
                    stride > 0 && plan_h > 0,
                    orig_plane == old(plane)@,
                    plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
                    dst_x + w <= stride && dst_y + h <= plan_h,
                    orig_nz == *old(nonzero),
                    !nz ==> !orig_nz,
                    values == crate::specs::part2_fused_values(ghost_plane@, 0u8, 1i64, true),
                    crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
                    forall|r0: int, c0: int| 0 <= r0 < h && 0 <= c0 < w ==>
                        #[trigger] orig_plane[(dst_y as int + r0) * (stride as int) + (dst_x as int + c0)] == 0i32,
                    forall|ty: int, tx: int| 0 <= ty < h && (ty < y || (ty == y && tx < x)) && 0 <= tx < w ==> {
                        let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                        let mv = crate::specs::part2_narrow_magnitude(c_spec);
                        mv.is_some()
                            && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                                <= crate::specs::part2_fused_maximum(1i64, true)
                            && -134_217_728i64 <= values[ty * (w as int) + tx]
                            && values[ty * (w as int) + tx] <= 134_217_728i64
                    },
                    forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                        0 <= pr < plan_h && 0 <= pc < stride ==> {
                            let in_written = (dst_y as int <= pr && pr < (dst_y + y) as int
                                && dst_x as int <= pc && pc < (dst_x + w) as int)
                                || (pr == (dst_y + y) as int && dst_x as int <= pc && pc < (dst_x + x) as int);
                            plane@[pr * (stride as int) + pc] == if in_written {
                                values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                            } else {
                                orig_plane[pr * (stride as int) + pc]
                            }
                        },
                    !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                        ((dst_y as int <= pr && pr < (dst_y + y) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int)
                            || (pr == (dst_y + y) as int && dst_x as int <= pc && pc < (dst_x + x) as int)) ==>
                            plane@[pr * (stride as int) + pc] == 0i32,
                decreases w - x,
            ))]
            while x < w {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::specs::fast_idx_bounds(w, h, x, s);
                    assert(f_base + x == (s + 1) * fw + (x + 1));
                    assert(f_row@[x as int] == flags@[(f_base + x) as int]);
                    assert(m_row@[x as int] == mag@[(row_off + x) as int]);
                }
                let f = f_row[x];
                if (f & sig_bit) != 0 {
                    let raw = m_row[x] >> 1;
                    if raw > max_5_3 {
                        return false;
                    }
                    let v = raw as i32;
                    let sample = if (f & sign_bit) != 0 { -v } else { v };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let p = row_off + x;
                        let c = ghost_plane@.coefficients[p as int];
                        assert(c.significant);
                        let neg = (f & sign_bit) != 0u64;
                        assert(neg == c.negative);
                        crate::specs::fast_direct_5_3_sample_equiv(m_row@[x as int], c, neg);
                        assert(values[p as int] == sample as i64);
                        assert(dst_start as int + x as int == ((dst_y + y) as int) * (stride as int) + (dst_x + x) as int);
                        assert forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                            0 <= pr < plan_h && 0 <= pc < stride
                            && !(pr == (dst_y + y) as int && pc == (dst_x + x) as int) implies
                            pr * (stride as int) + pc != dst_start as int + x as int by {
                            crate::specs::rowwise_index(pr, pc, stride as int);
                            crate::specs::rowwise_index((dst_y + y) as int, (dst_x + x) as int, stride as int);
                        }
                    }
                    plane[dst_start + x] = sample;
                    nz = true;
                } else {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let p = row_off + x;
                        let c = ghost_plane@.coefficients[p as int];
                        assert(!c.significant);
                        crate::specs::fast_direct_empty_sample_equiv(c, 1i64, true);
                        assert(values[p as int] == 0i64);
                        let _ = orig_plane[(dst_y as int + y as int) * (stride as int) + (dst_x as int + x as int)];
                        assert(plane@[((dst_y + y) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|ty: int, tx: int| 0 <= ty < h && (ty < y || (ty == y && tx < x + 1)) && 0 <= tx < w implies {
                        let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                        let mv = crate::specs::part2_narrow_magnitude(c_spec);
                        mv.is_some()
                            && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                                <= crate::specs::part2_fused_maximum(1i64, true)
                            && -134_217_728i64 <= values[ty * (w as int) + tx]
                            && values[ty * (w as int) + tx] <= 134_217_728i64
                    } by {
                        if ty == y as int && tx == x as int {
                            let _c = ghost_plane@.coefficients[(row_off + x) as int];
                        }
                    }
                }
                x += 1;
            }
            r += 1;
        }
        s += 1;
    }
    *nonzero = nz;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(4 * sh >= h);
        assert forall|k: int| 0 <= k < (w * h) as int implies {
            let c_spec = #[trigger] ghost_plane@.coefficients[k];
            let mv = crate::specs::part2_narrow_magnitude(c_spec);
            mv.is_some()
                && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                    <= crate::specs::part2_fused_maximum(1i64, true)
                && -134_217_728i64 <= values[k]
                && values[k] <= 134_217_728i64
        } by {
            let ty = k / (w as int);
            let tx = k % (w as int);
            assert(0 <= ty < h && 0 <= tx < w && ty * (w as int) + tx == k) by (nonlinear_arith)
                requires w > 0, h > 0, 0 <= k < w * h, ty == k / (w as int), tx == k % (w as int);
            let _c = ghost_plane@.coefficients[ty * (w as int) + tx];
        }
    }
    true
}

/// Single-row cell helper for full 4-row column-major 9/7 direct-to-`i32` export.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires
        r < 4,
        x < w && 4 * s + 4 <= h,
        dst_idx < old(plane)@.len(),
        step > 0i64,
        half_step == (step >> 1i64),
        eff_max == if half_step > 67_108_864i64 {
            0u32
        } else {
            ((67_108_864int - half_step as int) / (step as int)) as u32
        },
        step_i32 == if eff_max == 0 { 0i32 } else { step as i32 },
        half_step_i32 == if eff_max == 0 { 0i32 } else { half_step as i32 },
        crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
        f == flags@[((s + 1) * (w + 2) + (x + 1)) as int],
        m_row@.len() == w && m_row@[x as int] == mag@[((4 * s + r) * w + x) as int],
        old(plane)@[dst_idx as int] == 0i32,
    ensures
        final(plane)@.len() == old(plane)@.len(),
        !*final(nz) ==> !*old(nz),
        ok ==> ({
            let p = (4 * s + r) * w + x;
            let values = crate::specs::part2_fused_values(ghost_plane@, 0u8, step, false);
            let c_spec = ghost_plane@.coefficients[p as int];
            let mv = crate::specs::part2_narrow_magnitude(c_spec);
            mv.is_some()
                && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                    <= crate::specs::part2_fused_maximum(step, false)
                && -67_108_864i64 <= values[p as int]
                && values[p as int] <= 67_108_864i64
                && final(plane)@[dst_idx as int] == values[p as int] as i32
                && (forall|i: int| 0 <= i < old(plane)@.len() && i != dst_idx as int ==>
                    #[trigger] final(plane)@[i] == old(plane)@[i])
                && ((f & (1u64 << (r as u64))) != 0u64 ==> *final(nz))
                && (!*final(nz) ==> final(plane)@[dst_idx as int] == 0i32)
        }),
))]
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn export_9_7_cell(
    f: u64,
    m_row: &[u32],
    x: usize,
    r: usize,
    plane: &mut [i32],
    dst_idx: usize,
    eff_max: u32,
    step_i32: i32,
    half_step_i32: i32,
    nz: &mut bool,
    #[cfg(verus_keep_ghost)] w: usize,
    #[cfg(verus_keep_ghost)] h: usize,
    #[cfg(verus_keep_ghost)] s: usize,
    #[cfg(verus_keep_ghost)] step: i64,
    #[cfg(verus_keep_ghost)] half_step: i64,
    #[cfg(verus_keep_ghost)] flags: Ghost<Seq<u64>>,
    #[cfg(verus_keep_ghost)] mag: Ghost<Seq<u32>>,
    #[cfg(verus_keep_ghost)] ghost_plane: Ghost<crate::specs::Tier1RawPlane>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::specs::fast_idx_bounds(w, h, x, s);
        assert((4 * s + r) * w + x < w * h) by (nonlinear_arith)
            requires x < w, 4 * s + 4 <= h, r < 4;
    }
    if (f & (1_u64 << r)) != 0 {
        let raw = m_row[x] >> 1;
        if raw > eff_max {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = (4 * s + r) * w + x;
            let c = ghost_plane@.coefficients[p as int];
            assert(c.significant);
            let neg = (f & (1u64 << ((12 + r) as u64))) != 0u64;
            assert(neg == c.negative);
            crate::specs::fast_direct_9_7_sample_equiv(
                m_row@[x as int], c, neg, step, half_step, eff_max,
            );
        }
        let q = (raw as i32) * step_i32 + half_step_i32;
        let sample = if (f & (1_u64 << (12 + r))) != 0 {
            -q
        } else {
            q
        };
        plane[dst_idx] = sample;
        *nz = true;
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = (4 * s + r) * w + x;
            let c = ghost_plane@.coefficients[p as int];
            assert(!c.significant);
            crate::specs::fast_direct_empty_sample_equiv(c, step, false);
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires
        crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
        stride > 0 && plan_h > 0,
        old(plane)@.len() == stride * plan_h,
        dst_x + w <= stride && dst_y + h <= plan_h,
        step > 0i64,
        forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==>
            #[trigger] old(plane)@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
    ensures
        final(plane)@.len() == old(plane)@.len(),
        ok ==> ({
            let values = crate::specs::part2_fused_values(ghost_plane@, 0u8, step, false);
            (forall|k: int| 0 <= k < (w * h) as int ==> {
                let c_spec = #[trigger] ghost_plane@.coefficients[k];
                let mv = crate::specs::part2_narrow_magnitude(c_spec);
                mv.is_some()
                    && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                        <= crate::specs::part2_fused_maximum(step, false)
                    && -67_108_864i64 <= values[k]
                    && values[k] <= 67_108_864i64
            })
            && (forall|pr: int, pc: int| #![trigger final(plane)@[pr * (stride as int) + pc]]
                0 <= pr < plan_h && 0 <= pc < stride ==> {
                    let in_block = dst_y as int <= pr && pr < (dst_y + h) as int
                        && dst_x as int <= pc && pc < (dst_x + w) as int;
                    final(plane)@[pr * (stride as int) + pc] == if in_block {
                        values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                    } else {
                        old(plane)@[pr * (stride as int) + pc]
                    }
                })
            && (!*final(nonzero) ==> (!*old(nonzero)
                && forall|pr: int, pc: int| #![trigger final(plane)@[pr * (stride as int) + pc]]
                    dst_y as int <= pr && pr < (dst_y + h) as int
                        && dst_x as int <= pc && pc < (dst_x + w) as int ==>
                        final(plane)@[pr * (stride as int) + pc] == 0i32))
        }),
))]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn export_fast_legacy_9_7_to_i32_plane(
    flags: &[u64],
    mag: &[u32],
    w: usize,
    h: usize,
    plane: &mut [i32],
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] plan_h: usize,
    step: i64,
    nonzero: &mut bool,
    #[cfg(verus_keep_ghost)] ghost_plane: Ghost<crate::specs::Tier1RawPlane>,
) -> bool {
    let fw = w + 2;
    let full_stripes = h / 4;
    #[allow(clippy::manual_div_ceil)]
    let sh = (h + 3) / 4;
    let plane_len = plane.len();
    let half_step = step >> 1;
    let max_9_7 = DIRECT_MAX_9_7_INPUT;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(half_step >= 0i64) by (bit_vector)
            requires step > 0i64, half_step == (step >> 1i64);
    }
    let eff_max: u32 = if half_step > max_9_7 {
        0
    } else {
        ((max_9_7 - half_step) / step) as u32
    };
    let step_i32: i32 = if eff_max == 0 { 0 } else { step as i32 };
    let half_step_i32: i32 = if eff_max == 0 { 0 } else { half_step as i32 };
    let mut nz = *nonzero;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost orig_plane = plane@;
        let ghost orig_nz = *nonzero;
        let ghost values = crate::specs::part2_fused_values(ghost_plane@, 0u8, step, false);
    }
    let mut s = 0_usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= full_stripes,
            full_stripes == h / 4,
            sh == (h + 3) / 4,
            fw == w + 2,
            step > 0i64,
            half_step == (step >> 1i64),
            max_9_7 == 67_108_864i64,
            eff_max == if half_step > 67_108_864i64 {
                0u32
            } else {
                ((67_108_864int - half_step as int) / (step as int)) as u32
            },
            step_i32 == if eff_max == 0 { 0i32 } else { step as i32 },
            half_step_i32 == if eff_max == 0 { 0i32 } else { half_step as i32 },
            stride > 0 && plan_h > 0,
            orig_plane == old(plane)@,
            plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
            dst_x + w <= stride && dst_y + h <= plan_h,
            orig_nz == *old(nonzero),
            !nz ==> !orig_nz,
            values == crate::specs::part2_fused_values(ghost_plane@, 0u8, step, false),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
            forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==>
                #[trigger] orig_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
            forall|ty: int, tx: int| 0 <= ty < h && ty < 4 * s && 0 <= tx < w ==> {
                let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                let mv = crate::specs::part2_narrow_magnitude(c_spec);
                mv.is_some()
                    && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                        <= crate::specs::part2_fused_maximum(step, false)
                    && -67_108_864i64 <= values[ty * (w as int) + tx]
                    && values[ty * (w as int) + tx] <= 67_108_864i64
            },
            forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                0 <= pr < plan_h && 0 <= pc < stride ==> {
                    let in_written = dst_y as int <= pr && pr < dst_y as int + 4 * (s as int)
                        && dst_x as int <= pc && pc < (dst_x + w) as int;
                    plane@[pr * (stride as int) + pc] == if in_written {
                        values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                    } else {
                        orig_plane[pr * (stride as int) + pc]
                    }
                },
            !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                dst_y as int <= pr && pr < dst_y as int + 4 * (s as int)
                    && dst_x as int <= pc && pc < (dst_x + w) as int ==>
                    plane@[pr * (stride as int) + pc] == 0i32,
        decreases full_stripes - s,
    ))]
    while s < full_stripes {
        let y0 = 4 * s;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(y0 + 4 <= h);
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < full_stripes, full_stripes == h / 4, h <= 4096, fw == w + 2, w <= 4096;
            crate::specs::fast_idx_bounds(w, h, 0, s);
            assert((s + 1) * fw + 1 + w <= flags@.len()) by (nonlinear_arith)
                requires s < full_stripes, full_stripes <= sh, sh == (h + 3) / 4, fw == w + 2,
                    flags@.len() >= fw * (sh + 2);
            assert(
                y0 * w + w == (y0 + 1) * w
                && y0 * w + 2 * w == (y0 + 2) * w
                && y0 * w + 3 * w == (y0 + 3) * w
                && y0 * w + 4 * w == (y0 + 4) * w
                && (y0 + 4) * w <= w * h && w * h <= 4096
            ) by (nonlinear_arith)
                requires y0 + 4 <= h, w * h <= 4096;
            assert(
                (dst_y + y0) * stride + dst_x + stride == (dst_y + y0 + 1) * stride + dst_x
                && (dst_y + y0) * stride + dst_x + 2 * stride == (dst_y + y0 + 2) * stride + dst_x
                && (dst_y + y0) * stride + dst_x + 3 * stride == (dst_y + y0 + 3) * stride + dst_x
                && (dst_y + y0 + 3) * stride + dst_x + w <= stride * plan_h
                && (dst_y + y0 + 3) * stride + dst_x + w <= usize::MAX
                && (dst_y + y0) * stride + dst_x <= usize::MAX
                && (dst_y + y0) * stride <= usize::MAX
            ) by (nonlinear_arith)
                requires y0 + 4 <= h, dst_x + w <= stride, dst_y + h <= plan_h,
                    stride * plan_h == plane_len, plane_len <= usize::MAX;
        }
        let f_base = (s + 1) * fw + 1;
        let f_row = &flags[f_base..f_base + w];
        let r0_off = y0 * w;
        let r1_off = r0_off + w;
        let r2_off = r1_off + w;
        let r3_off = r2_off + w;
        let m0 = &mag[r0_off..r0_off + w];
        let m1 = &mag[r1_off..r1_off + w];
        let m2 = &mag[r2_off..r2_off + w];
        let m3 = &mag[r3_off..r3_off + w];
        let d0 = (dst_y + y0) * stride + dst_x;
        let d1 = d0 + stride;
        let d2 = d1 + stride;
        let d3 = d2 + stride;
        if d3 + w > plane_len {
            return false;
        }
        let mut x = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < full_stripes && full_stripes == h / 4 && y0 == 4 * s && y0 + 4 <= h,
                x <= w && fw == w + 2 && f_base == (s + 1) * fw + 1 && f_base + w <= flags@.len(),
                f_row@.len() == w && f_row@ == flags@.subrange(f_base as int, (f_base + w) as int),
                r0_off == y0 * w && r1_off == r0_off + w && r2_off == r1_off + w && r3_off == r2_off + w,
                r1_off == (y0 + 1) * w && r2_off == (y0 + 2) * w && r3_off == (y0 + 3) * w,
                r3_off + w <= w * h && r3_off + w <= mag@.len(),
                m0@.len() == w && m0@ == mag@.subrange(r0_off as int, (r0_off + w) as int),
                m1@.len() == w && m1@ == mag@.subrange(r1_off as int, (r1_off + w) as int),
                m2@.len() == w && m2@ == mag@.subrange(r2_off as int, (r2_off + w) as int),
                m3@.len() == w && m3@ == mag@.subrange(r3_off as int, (r3_off + w) as int),
                d0 == (dst_y + y0) * stride + dst_x,
                d1 == d0 + stride && d2 == d1 + stride && d3 == d2 + stride,
                d1 == (dst_y + y0 + 1) * stride + dst_x,
                d2 == (dst_y + y0 + 2) * stride + dst_x,
                d3 == (dst_y + y0 + 3) * stride + dst_x,
                d3 + w <= plane_len,
                step > 0i64,
                half_step == (step >> 1i64),
                max_9_7 == 67_108_864i64,
                eff_max == if half_step > 67_108_864i64 {
                    0u32
                } else {
                    ((67_108_864int - half_step as int) / (step as int)) as u32
                },
                step_i32 == if eff_max == 0 { 0i32 } else { step as i32 },
                half_step_i32 == if eff_max == 0 { 0i32 } else { half_step as i32 },
                stride > 0 && plan_h > 0,
                orig_plane == old(plane)@,
                plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
                dst_x + w <= stride && dst_y + h <= plan_h,
                orig_nz == *old(nonzero),
                !nz ==> !orig_nz,
                values == crate::specs::part2_fused_values(ghost_plane@, 0u8, step, false),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
                forall|r0: int, c0: int| 0 <= r0 < h && 0 <= c0 < w ==>
                    #[trigger] orig_plane[(dst_y as int + r0) * (stride as int) + (dst_x as int + c0)] == 0i32,
                forall|ty: int, tx: int| 0 <= ty < h && (ty < y0 || (ty < y0 + 4 && tx < x)) && 0 <= tx < w ==> {
                    let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                    let mv = crate::specs::part2_narrow_magnitude(c_spec);
                    mv.is_some()
                        && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                            <= crate::specs::part2_fused_maximum(step, false)
                        && -67_108_864i64 <= values[ty * (w as int) + tx]
                        && values[ty * (w as int) + tx] <= 67_108_864i64
                },
                forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    0 <= pr < plan_h && 0 <= pc < stride ==> {
                        let in_written = (dst_y as int <= pr && pr < (dst_y + y0) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int)
                            || ((dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int
                                && dst_x as int <= pc && pc < (dst_x + x) as int);
                        plane@[pr * (stride as int) + pc] == if in_written {
                            values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                        } else {
                            orig_plane[pr * (stride as int) + pc]
                        }
                    },
                !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    ((dst_y as int <= pr && pr < (dst_y + y0) as int
                        && dst_x as int <= pc && pc < (dst_x + w) as int)
                        || ((dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int
                            && dst_x as int <= pc && pc < (dst_x + x) as int)) ==>
                        plane@[pr * (stride as int) + pc] == 0i32,
            decreases w - x,
        ))]
        while x < w {
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::specs::fast_idx_bounds(w, h, x, s);
                assert(f_base + x == (s + 1) * fw + (x + 1));
                assert(f_row@[x as int] == flags@[(f_base + x) as int]);
                assert(m0@[x as int] == mag@[(r0_off + x) as int]);
                assert(m1@[x as int] == mag@[(r1_off + x) as int]);
                assert(m2@[x as int] == mag@[(r2_off + x) as int]);
                assert(m3@[x as int] == mag@[(r3_off + x) as int]);
            }
            let f = f_row[x];
            if (f & 0xf) == 0 {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(
                        (f & (1u64 << 0u64)) == 0u64
                        && (f & (1u64 << 1u64)) == 0u64
                        && (f & (1u64 << 2u64)) == 0u64
                        && (f & (1u64 << 3u64)) == 0u64
                    ) by (bit_vector) requires (f & 0xfu64) == 0u64;
                    let c0 = ghost_plane@.coefficients[(r0_off + x) as int];
                    let c1 = ghost_plane@.coefficients[(r1_off + x) as int];
                    let c2 = ghost_plane@.coefficients[(r2_off + x) as int];
                    let c3 = ghost_plane@.coefficients[(r3_off + x) as int];
                    assert(!c0.significant && !c1.significant && !c2.significant && !c3.significant);
                    crate::specs::fast_direct_empty_sample_equiv(c0, step, false);
                    crate::specs::fast_direct_empty_sample_equiv(c1, step, false);
                    crate::specs::fast_direct_empty_sample_equiv(c2, step, false);
                    crate::specs::fast_direct_empty_sample_equiv(c3, step, false);
                    let _ = orig_plane[(dst_y as int + (y0 as int)) * (stride as int) + (dst_x as int + (x as int))];
                    let _ = orig_plane[(dst_y as int + (y0 as int + 1)) * (stride as int) + (dst_x as int + (x as int))];
                    let _ = orig_plane[(dst_y as int + (y0 as int + 2)) * (stride as int) + (dst_x as int + (x as int))];
                    let _ = orig_plane[(dst_y as int + (y0 as int + 3)) * (stride as int) + (dst_x as int + (x as int))];
                    assert(plane@[((dst_y + y0) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    assert(plane@[((dst_y + y0 + 1) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    assert(plane@[((dst_y + y0 + 2) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    assert(plane@[((dst_y + y0 + 3) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    assert forall|ty: int, tx: int| 0 <= ty < h && (ty < y0 || (ty < y0 + 4 && tx < x + 1)) && 0 <= tx < w implies {
                        let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                        let mv = crate::specs::part2_narrow_magnitude(c_spec);
                        mv.is_some()
                            && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                                <= crate::specs::part2_fused_maximum(step, false)
                            && -67_108_864i64 <= values[ty * (w as int) + tx]
                            && values[ty * (w as int) + tx] <= 67_108_864i64
                    } by {
                        if y0 as int <= ty && ty < (y0 + 4) as int && tx == x as int {
                            assert(ty == y0 as int || ty == y0 as int + 1 || ty == y0 as int + 2 || ty == y0 as int + 3);
                        }
                    }
                    assert forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                        0 <= pr < plan_h && 0 <= pc < stride implies {
                            let in_written = (dst_y as int <= pr && pr < (dst_y + y0) as int
                                && dst_x as int <= pc && pc < (dst_x + w) as int)
                                || ((dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int
                                    && dst_x as int <= pc && pc < (dst_x + x + 1) as int);
                            plane@[pr * (stride as int) + pc] == if in_written {
                                values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                            } else {
                                orig_plane[pr * (stride as int) + pc]
                            }
                        } by {
                        if (dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int && pc == (dst_x + x) as int {
                            assert(pr == (dst_y + y0) as int || pr == (dst_y + y0 + 1) as int
                                || pr == (dst_y + y0 + 2) as int || pr == (dst_y + y0 + 3) as int);
                        }
                    }
                }
                x += 1;
                continue;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let _ = orig_plane[(dst_y as int + (y0 as int)) * (stride as int) + (dst_x as int + (x as int))];
                let _ = orig_plane[(dst_y as int + (y0 as int + 1)) * (stride as int) + (dst_x as int + (x as int))];
                let _ = orig_plane[(dst_y as int + (y0 as int + 2)) * (stride as int) + (dst_x as int + (x as int))];
                let _ = orig_plane[(dst_y as int + (y0 as int + 3)) * (stride as int) + (dst_x as int + (x as int))];
                assert(d0 + x < d1 + x && d1 + x < d2 + x && d2 + x < d3 + x && d3 + x < plane_len);
                let _ = plane@[(dst_y + y0) as int * (stride as int) + (dst_x + x) as int];
                let _ = plane@[(dst_y + y0 + 1) as int * (stride as int) + (dst_x + x) as int];
                let _ = plane@[(dst_y + y0 + 2) as int * (stride as int) + (dst_x + x) as int];
                let _ = plane@[(dst_y + y0 + 3) as int * (stride as int) + (dst_x + x) as int];
            }
            if !export_9_7_cell(
                f,
                m0,
                x,
                0,
                plane,
                d0 + x,
                eff_max,
                step_i32,
                half_step_i32,
                &mut nz,
                #[cfg(verus_keep_ghost)]
                w,
                #[cfg(verus_keep_ghost)]
                h,
                #[cfg(verus_keep_ghost)]
                s,
                #[cfg(verus_keep_ghost)]
                step,
                #[cfg(verus_keep_ghost)]
                half_step,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(flags@)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(mag@)),
                #[cfg(verus_keep_ghost)]
                ghost_plane,
            ) {
                return false;
            }
            if !export_9_7_cell(
                f,
                m1,
                x,
                1,
                plane,
                d1 + x,
                eff_max,
                step_i32,
                half_step_i32,
                &mut nz,
                #[cfg(verus_keep_ghost)]
                w,
                #[cfg(verus_keep_ghost)]
                h,
                #[cfg(verus_keep_ghost)]
                s,
                #[cfg(verus_keep_ghost)]
                step,
                #[cfg(verus_keep_ghost)]
                half_step,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(flags@)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(mag@)),
                #[cfg(verus_keep_ghost)]
                ghost_plane,
            ) {
                return false;
            }
            if !export_9_7_cell(
                f,
                m2,
                x,
                2,
                plane,
                d2 + x,
                eff_max,
                step_i32,
                half_step_i32,
                &mut nz,
                #[cfg(verus_keep_ghost)]
                w,
                #[cfg(verus_keep_ghost)]
                h,
                #[cfg(verus_keep_ghost)]
                s,
                #[cfg(verus_keep_ghost)]
                step,
                #[cfg(verus_keep_ghost)]
                half_step,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(flags@)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(mag@)),
                #[cfg(verus_keep_ghost)]
                ghost_plane,
            ) {
                return false;
            }
            if !export_9_7_cell(
                f,
                m3,
                x,
                3,
                plane,
                d3 + x,
                eff_max,
                step_i32,
                half_step_i32,
                &mut nz,
                #[cfg(verus_keep_ghost)]
                w,
                #[cfg(verus_keep_ghost)]
                h,
                #[cfg(verus_keep_ghost)]
                s,
                #[cfg(verus_keep_ghost)]
                step,
                #[cfg(verus_keep_ghost)]
                half_step,
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(flags@)),
                #[cfg(verus_keep_ghost)]
                verus_exec_expr!(Ghost(mag@)),
                #[cfg(verus_keep_ghost)]
                ghost_plane,
            ) {
                return false;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(
                    (f & (1u64 << 0u64)) != 0u64
                    || (f & (1u64 << 1u64)) != 0u64
                    || (f & (1u64 << 2u64)) != 0u64
                    || (f & (1u64 << 3u64)) != 0u64
                ) by (bit_vector) requires (f & 0xfu64) != 0u64;
                assert(nz);
                assert forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    0 <= pr < plan_h && 0 <= pc < stride implies {
                        let in_written = (dst_y as int <= pr && pr < (dst_y + y0) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int)
                            || ((dst_y + y0) as int <= pr && pr < (dst_y + y0 + 4) as int
                                && dst_x as int <= pc && pc < (dst_x + x + 1) as int);
                        plane@[pr * (stride as int) + pc] == if in_written {
                            values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                        } else {
                            orig_plane[pr * (stride as int) + pc]
                        }
                    } by {
                    let idx_p = pr * (stride as int) + pc;
                    assert(0 <= idx_p && idx_p < plane_len as int) by (nonlinear_arith)
                        requires 0 <= pr < plan_h, 0 <= pc < stride,
                            stride * plan_h == plane_len, idx_p == pr * (stride as int) + pc;
                    crate::specs::rowwise_index(pr, pc, stride as int);
                    if idx_p == (d0 + x) as int {
                        crate::specs::rowwise_index((dst_y + y0) as int, (dst_x + x) as int, stride as int);
                    } else if idx_p == (d1 + x) as int {
                        crate::specs::rowwise_index((dst_y + y0 + 1) as int, (dst_x + x) as int, stride as int);
                    } else if idx_p == (d2 + x) as int {
                        crate::specs::rowwise_index((dst_y + y0 + 2) as int, (dst_x + x) as int, stride as int);
                    } else if idx_p == (d3 + x) as int {
                        crate::specs::rowwise_index((dst_y + y0 + 3) as int, (dst_x + x) as int, stride as int);
                    }
                }
                assert forall|ty: int, tx: int| 0 <= ty < h && (ty < y0 || (ty < y0 + 4 && tx < x + 1)) && 0 <= tx < w implies {
                    let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                    let mv = crate::specs::part2_narrow_magnitude(c_spec);
                    mv.is_some()
                        && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                            <= crate::specs::part2_fused_maximum(step, false)
                        && -67_108_864i64 <= values[ty * (w as int) + tx]
                        && values[ty * (w as int) + tx] <= 67_108_864i64
                } by {
                    if y0 as int <= ty && ty < (y0 + 4) as int && tx == x as int {
                        assert(ty == y0 as int || ty == y0 as int + 1 || ty == y0 as int + 2 || ty == y0 as int + 3);
                    }
                }
            }
            x += 1;
        }
        s += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s <= sh,
            sh == (h + 3) / 4,
            fw == w + 2,
            step > 0i64,
            half_step == (step >> 1i64),
            max_9_7 == 67_108_864i64,
            eff_max == if half_step > 67_108_864i64 {
                0u32
            } else {
                ((67_108_864int - half_step as int) / (step as int)) as u32
            },
            step_i32 == if eff_max == 0 { 0i32 } else { step as i32 },
            half_step_i32 == if eff_max == 0 { 0i32 } else { half_step as i32 },
            stride > 0 && plan_h > 0,
            orig_plane == old(plane)@,
            plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
            dst_x + w <= stride && dst_y + h <= plan_h,
            orig_nz == *old(nonzero),
            !nz ==> !orig_nz,
            values == crate::specs::part2_fused_values(ghost_plane@, 0u8, step, false),
            crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
            forall|r: int, c: int| 0 <= r < h && 0 <= c < w ==>
                #[trigger] orig_plane[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
            forall|ty: int, tx: int| 0 <= ty < h && ty < 4 * s && 0 <= tx < w ==> {
                let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                let mv = crate::specs::part2_narrow_magnitude(c_spec);
                mv.is_some()
                    && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                        <= crate::specs::part2_fused_maximum(step, false)
                    && -67_108_864i64 <= values[ty * (w as int) + tx]
                    && values[ty * (w as int) + tx] <= 67_108_864i64
            },
            forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                0 <= pr < plan_h && 0 <= pc < stride ==> {
                    let done_h: int = if 4 * s <= h { 4 * (s as int) } else { h as int };
                    let in_written = dst_y as int <= pr && pr < dst_y as int + done_h
                        && dst_x as int <= pc && pc < (dst_x + w) as int;
                    plane@[pr * (stride as int) + pc] == if in_written {
                        values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                    } else {
                        orig_plane[pr * (stride as int) + pc]
                    }
                },
            !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                dst_y as int <= pr && pr < dst_y as int + (if 4 * s <= h { 4 * (s as int) } else { h as int })
                    && dst_x as int <= pc && pc < (dst_x + w) as int ==>
                    plane@[pr * (stride as int) + pc] == 0i32,
        decreases sh - s,
    ))]
    while s < sh {
        let y0 = 4 * s;
        let rem = h - y0;
        let rows = if rem < 4 { rem } else { 4 };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((s + 1) * fw <= 1025 * 4098) by (nonlinear_arith)
                requires s < sh, sh == (h + 3) / 4, h <= 4096, fw == w + 2, w <= 4096;
            crate::specs::fast_idx_bounds(w, h, 0, s);
            assert((s + 1) * fw + 1 + w <= flags@.len()) by (nonlinear_arith)
                requires s < sh, sh == (h + 3) / 4, fw == w + 2,
                    flags@.len() >= fw * (sh + 2);
        }
        let f_base = (s + 1) * fw + 1;
        let f_row = &flags[f_base..f_base + w];
        let mut r = 0_usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s < sh && r <= rows && 0 < rows && rows <= 4 && y0 == 4 * s && y0 + rows <= h,
                fw == w + 2 && f_base == (s + 1) * fw + 1 && f_base + w <= flags@.len(),
                f_row@.len() == w && f_row@ == flags@.subrange(f_base as int, (f_base + w) as int),
                step > 0i64,
                half_step == (step >> 1i64),
                max_9_7 == 67_108_864i64,
                eff_max == if half_step > 67_108_864i64 {
                    0u32
                } else {
                    ((67_108_864int - half_step as int) / (step as int)) as u32
                },
                step_i32 == if eff_max == 0 { 0i32 } else { step as i32 },
                half_step_i32 == if eff_max == 0 { 0i32 } else { half_step as i32 },
                stride > 0 && plan_h > 0,
                orig_plane == old(plane)@,
                plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
                dst_x + w <= stride && dst_y + h <= plan_h,
                orig_nz == *old(nonzero),
                !nz ==> !orig_nz,
                values == crate::specs::part2_fused_values(ghost_plane@, 0u8, step, false),
                crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
                forall|r0: int, c0: int| 0 <= r0 < h && 0 <= c0 < w ==>
                    #[trigger] orig_plane[(dst_y as int + r0) * (stride as int) + (dst_x as int + c0)] == 0i32,
                forall|ty: int, tx: int| 0 <= ty < h && ty < y0 + r && 0 <= tx < w ==> {
                    let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                    let mv = crate::specs::part2_narrow_magnitude(c_spec);
                    mv.is_some()
                        && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                            <= crate::specs::part2_fused_maximum(step, false)
                        && -67_108_864i64 <= values[ty * (w as int) + tx]
                        && values[ty * (w as int) + tx] <= 67_108_864i64
                },
                forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    0 <= pr < plan_h && 0 <= pc < stride ==> {
                        let in_written = dst_y as int <= pr && pr < (dst_y + y0 + r) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int;
                        plane@[pr * (stride as int) + pc] == if in_written {
                            values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                        } else {
                            orig_plane[pr * (stride as int) + pc]
                        }
                    },
                !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                    dst_y as int <= pr && pr < (dst_y + y0 + r) as int
                        && dst_x as int <= pc && pc < (dst_x + w) as int ==>
                        plane@[pr * (stride as int) + pc] == 0i32,
            decreases rows - r,
        ))]
        while r < rows {
            let y = y0 + r;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(y * w + w <= w * h && w * h <= 4096) by (nonlinear_arith)
                    requires y < h, w * h <= 4096;
                assert((dst_y + y) * stride + dst_x + w <= stride * plan_h
                    && (dst_y + y) * stride + dst_x + w <= usize::MAX
                    && (dst_y + y) * stride + dst_x <= usize::MAX
                    && (dst_y + y) * stride <= usize::MAX) by (nonlinear_arith)
                    requires y < h, dst_x + w <= stride, dst_y + h <= plan_h,
                        stride * plan_h == plane_len, plane_len <= usize::MAX;
            }
            let row_off = y * w;
            let dst_start = (dst_y + y) * stride + dst_x;
            if dst_start + w > plane_len {
                return false;
            }
            let m_row = &mag[row_off..row_off + w];
            let sig_bit = 1_u64 << r;
            let sign_bit = 1_u64 << (12 + r);
            let mut x = 0_usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s < sh && r < rows && 0 < rows && rows <= 4 && y0 == 4 * s && y == y0 + r && y < h,
                    x <= w && fw == w + 2 && f_base == (s + 1) * fw + 1 && f_base + w <= flags@.len(),
                    row_off == y * w && row_off + w <= w * h && row_off + w <= mag@.len(),
                    dst_start == (dst_y + y) * stride + dst_x && dst_start + w <= plane_len,
                    f_row@.len() == w && f_row@ == flags@.subrange(f_base as int, (f_base + w) as int),
                    m_row@.len() == w && m_row@ == mag@.subrange(row_off as int, (row_off + w) as int),
                    sig_bit == (1u64 << (r as u64)),
                    sign_bit == (1u64 << ((12 + r) as u64)),
                    step > 0i64,
                    half_step == (step >> 1i64),
                    max_9_7 == 67_108_864i64,
                    eff_max == if half_step > 67_108_864i64 {
                        0u32
                    } else {
                        ((67_108_864int - half_step as int) / (step as int)) as u32
                    },
                    step_i32 == if eff_max == 0 { 0i32 } else { step as i32 },
                    half_step_i32 == if eff_max == 0 { 0i32 } else { half_step as i32 },
                    stride > 0 && plan_h > 0,
                    orig_plane == old(plane)@,
                    plane_len == orig_plane.len() && plane@.len() == plane_len && orig_plane.len() == stride * plan_h,
                    dst_x + w <= stride && dst_y + h <= plan_h,
                    orig_nz == *old(nonzero),
                    !nz ==> !orig_nz,
                    values == crate::specs::part2_fused_values(ghost_plane@, 0u8, step, false),
                    crate::specs::fast_flags_match_plane(w, h, flags@, mag@, ghost_plane@),
                    forall|r0: int, c0: int| 0 <= r0 < h && 0 <= c0 < w ==>
                        #[trigger] orig_plane[(dst_y as int + r0) * (stride as int) + (dst_x as int + c0)] == 0i32,
                    forall|ty: int, tx: int| 0 <= ty < h && (ty < y || (ty == y && tx < x)) && 0 <= tx < w ==> {
                        let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                        let mv = crate::specs::part2_narrow_magnitude(c_spec);
                        mv.is_some()
                            && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                                <= crate::specs::part2_fused_maximum(step, false)
                            && -67_108_864i64 <= values[ty * (w as int) + tx]
                            && values[ty * (w as int) + tx] <= 67_108_864i64
                    },
                    forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                        0 <= pr < plan_h && 0 <= pc < stride ==> {
                            let in_written = (dst_y as int <= pr && pr < (dst_y + y) as int
                                && dst_x as int <= pc && pc < (dst_x + w) as int)
                                || (pr == (dst_y + y) as int && dst_x as int <= pc && pc < (dst_x + x) as int);
                            plane@[pr * (stride as int) + pc] == if in_written {
                                values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                            } else {
                                orig_plane[pr * (stride as int) + pc]
                            }
                        },
                    !nz ==> forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                        ((dst_y as int <= pr && pr < (dst_y + y) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int)
                            || (pr == (dst_y + y) as int && dst_x as int <= pc && pc < (dst_x + x) as int)) ==>
                            plane@[pr * (stride as int) + pc] == 0i32,
                decreases w - x,
            ))]
            while x < w {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::specs::fast_idx_bounds(w, h, x, s);
                    assert(f_base + x == (s + 1) * fw + (x + 1));
                    assert(f_row@[x as int] == flags@[(f_base + x) as int]);
                    assert(m_row@[x as int] == mag@[(row_off + x) as int]);
                }
                let f = f_row[x];
                if (f & sig_bit) != 0 {
                    let raw = m_row[x] >> 1;
                    if raw > eff_max {
                        return false;
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let p = row_off + x;
                        let c = ghost_plane@.coefficients[p as int];
                        assert(c.significant);
                        let neg = (f & sign_bit) != 0u64;
                        assert(neg == c.negative);
                        crate::specs::fast_direct_9_7_sample_equiv(
                            m_row@[x as int], c, neg, step, half_step, eff_max,
                        );
                    }
                    let q = (raw as i32) * step_i32 + half_step_i32;
                    let sample = if (f & sign_bit) != 0 { -q } else { q };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let p = row_off + x;
                        assert(values[p as int] == sample as i64);
                        assert(dst_start as int + x as int == ((dst_y + y) as int) * (stride as int) + (dst_x + x) as int);
                        assert forall|pr: int, pc: int| #![trigger plane@[pr * (stride as int) + pc]]
                            0 <= pr < plan_h && 0 <= pc < stride
                            && !(pr == (dst_y + y) as int && pc == (dst_x + x) as int) implies
                            pr * (stride as int) + pc != dst_start as int + x as int by {
                            crate::specs::rowwise_index(pr, pc, stride as int);
                            crate::specs::rowwise_index((dst_y + y) as int, (dst_x + x) as int, stride as int);
                        }
                    }
                    plane[dst_start + x] = sample;
                    nz = true;
                } else {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let p = row_off + x;
                        let c = ghost_plane@.coefficients[p as int];
                        assert(!c.significant);
                        crate::specs::fast_direct_empty_sample_equiv(c, step, false);
                        assert(values[p as int] == 0i64);
                        let _ = orig_plane[(dst_y as int + y as int) * (stride as int) + (dst_x as int + x as int)];
                        assert(plane@[((dst_y + y) as int) * (stride as int) + (dst_x + x) as int] == 0i32);
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|ty: int, tx: int| 0 <= ty < h && (ty < y || (ty == y && tx < x + 1)) && 0 <= tx < w implies {
                        let c_spec = #[trigger] ghost_plane@.coefficients[ty * (w as int) + tx];
                        let mv = crate::specs::part2_narrow_magnitude(c_spec);
                        mv.is_some()
                            && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                                <= crate::specs::part2_fused_maximum(step, false)
                            && -67_108_864i64 <= values[ty * (w as int) + tx]
                            && values[ty * (w as int) + tx] <= 67_108_864i64
                    } by {
                        if ty == y as int && tx == x as int {
                            let _c = ghost_plane@.coefficients[(row_off + x) as int];
                        }
                    }
                }
                x += 1;
            }
            r += 1;
        }
        s += 1;
    }
    *nonzero = nz;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(4 * sh >= h);
        assert forall|k: int| 0 <= k < (w * h) as int implies {
            let c_spec = #[trigger] ghost_plane@.coefficients[k];
            let mv = crate::specs::part2_narrow_magnitude(c_spec);
            mv.is_some()
                && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                    <= crate::specs::part2_fused_maximum(step, false)
                && -67_108_864i64 <= values[k]
                && values[k] <= 67_108_864i64
        } by {
            let ty = k / (w as int);
            let tx = k % (w as int);
            assert(0 <= ty < h && 0 <= tx < w && ty * (w as int) + tx == k) by (nonlinear_arith)
                requires w > 0, h > 0, 0 <= k < w * h, ty == k / (w as int), tx == k % (w as int);
            let _c = ghost_plane@.coefficients[ty * (w as int) + tx];
        }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires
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
        matches!(style.block_coding, super::Tier1BlockCoding::Legacy),
    ensures
        ok ==> {
            let initial_plane = crate::specs::private_legacy_empty_plane(width, height);
            let initial_state = crate::specs::Tier1DecoderState {
                plane: initial_plane,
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
                input@,
                passes,
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            );
            seg.0.is_ok()
                && crate::specs::fast_flags_match_plane(
                    width as usize,
                    height as usize,
                    final(fast_scratch).active_flags(width as usize, height as usize),
                    final(fast_scratch).active_mag(width as usize, height as usize),
                    seg.1.plane,
                )
        },
))]
#[allow(clippy::too_many_arguments)]
fn try_decode_fast_legacy_into_scratch(
    width: u16,
    height: u16,
    effective_bitplanes: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] zero_bitplanes: u16,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] allow_multiple_ht_sets: bool,
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))] ht_magnitude_bound: u8,
    orientation: SubbandOrientation,
    style: Tier1CodingStyle,
    input: &[u8],
    passes: u32,
    fast_scratch: &mut FastLegacyScratch,
    limits: &ResourceLimits,
) -> bool {
    #[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
    if crate::deadline::checkpoint().is_err() {
        return false;
    }
    let w = usize::from(width);
    let h = usize::from(height);
    let count = w * h;
    if input.is_empty()
        || passes > limits.maximum_code_block_passes()
        || (input.len() as u64) > limits.maximum_code_block_bytes()
        || (input.len() as u64) > limits.maximum_input_bytes()
        || (input.len() as u64) > 0xffff_fffd
    {
        return false;
    }
    let max_work = limits.maximum_work_units();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(w <= 4096 && h <= 4096) by (nonlinear_arith)
            requires w > 0, h > 0, w * h <= 4096;
        assert((passes as u64) * (count as u64) * 34u64 + 64u64 <= 91u64 * 4096u64 * 34u64 + 64u64) by (nonlinear_arith)
            requires passes <= 91u32, count <= 4096usize;
    }
    let work_needed = (u64::from(passes) * (count as u64) * 34) + 64;
    if work_needed > max_work {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((passes as nat) * ((w * h) as nat) * 34nat + 64nat == work_needed as nat) by (nonlinear_arith)
            requires
                passes <= 91u32,
                count == w * h,
                count <= 4096usize,
                work_needed == ((passes as u64) * (count as u64) * 34u64 + 64u64);
    }

    let fw = w + 2;
    #[allow(clippy::manual_div_ceil)]
    let fh = (h + 3) / 4 + 2;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(fw * fh <= 4098 * 1026) by (nonlinear_arith)
            requires fw == w + 2, w <= 4096, fh == (h + 3) / 4 + 2, h <= 4096;
    }
    let f_len = fw * fh;

    // Prepare sentinel-padded MQ payload: input + [0xff, 0xff].
    let padded_len = match input.len().checked_add(2) {
        Some(v) => v,
        None => return false,
    };
    let padded_slice: &[u8] = if padded_len <= INLINE_PADDED_CAP {
        fast_scratch.padded_inline[..input.len()].copy_from_slice(input);
        fast_scratch.padded_inline[input.len()] = 0xff;
        fast_scratch.padded_inline[input.len() + 1] = 0xff;
        &fast_scratch.padded_inline[..padded_len]
    } else {
        fast_scratch.padded.clear();
        if crate::allocation::reserve_additional(&mut fast_scratch.padded, padded_len).is_err() {
            return false;
        }
        fast_scratch.padded.extend_from_slice(input);
        fast_scratch.padded.push(0xff);
        fast_scratch.padded.push(0xff);
        &fast_scratch.padded
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(crate::specs::fast_mq_padded(padded_slice@, input@)) by {
            assert(padded_slice@.len() == input@.len() + 2);
            assert forall|i: int| 0 <= i < input@.len() implies padded_slice@[i] == input@[i] by {}
            assert(padded_slice@[input@.len() as int] == 0xffu8);
            assert(padded_slice@[(input@.len() + 1) as int] == 0xffu8);
        }
    }

    let mut mq = match fast_mq_init(
        padded_slice,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(input@)),
        #[cfg(verus_keep_ghost)]
        limits.maximum_input_bytes(),
        #[cfg(verus_keep_ghost)]
        max_work,
    ) {
        Some(v) => v,
        None => return false,
    };

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost initial_state = crate::specs::Tier1DecoderState {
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
        let ghost mq_init = mq.ghost_mq@;
    }

    // Prepare flags (zeroing only the active prefix `..f_len`) and mag buffers,
    // staying completely inline for standard `<= 64x64` code-blocks.
    let ok = if f_len <= INLINE_FLAGS_CAP && count <= INLINE_MAG_CAP {
        zero_flags_prefix(&mut fast_scratch.flags_inline[..f_len], f_len);
        #[cfg(verus_keep_ghost)]
        proof! {
            mq.ghost_plane@ = crate::specs::private_legacy_empty_plane(width, height);
            crate::specs::fast_initial_empty_plane(
                w,
                h,
                fast_scratch.flags_inline@.subrange(0, f_len as int),
                fast_scratch.mag_inline@.subrange(0, count as int),
            );
        }
        decode_fast_legacy_core(
            &mut mq,
            &mut fast_scratch.flags_inline[..f_len],
            &mut fast_scratch.mag_inline[..count],
            w,
            h,
            effective_bitplanes,
            passes,
            orientation,
            style.vertical_causal_context,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(initial_state)),
        )
    } else {
        if fast_scratch.flags.len() < f_len {
            let extra = f_len - fast_scratch.flags.len();
            if crate::allocation::reserve_additional(&mut fast_scratch.flags, extra).is_err() {
                return false;
            }
            fast_scratch.flags.resize(f_len, 0);
        }
        zero_flags_prefix(&mut fast_scratch.flags, f_len);
        if fast_scratch.mag.len() < count {
            let extra = count - fast_scratch.mag.len();
            if crate::allocation::reserve_additional(&mut fast_scratch.mag, extra).is_err() {
                return false;
            }
            fast_scratch.mag.resize(count, 0);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            mq.ghost_plane@ = crate::specs::private_legacy_empty_plane(width, height);
            crate::specs::fast_initial_empty_plane(w, h, fast_scratch.flags@, fast_scratch.mag@);
        }
        decode_fast_legacy_core(
            &mut mq,
            &mut fast_scratch.flags,
            &mut fast_scratch.mag,
            w,
            h,
            effective_bitplanes,
            passes,
            orientation,
            style.vertical_causal_context,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(initial_state)),
        )
    };
    if !ok {
        return false;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(crate::specs::part1_legacy_segment);
        reveal(crate::specs::part1_legacy_segment_admission);
        reveal(crate::specs::part1_legacy_segment_account);
        crate::specs::private_legacy_segment_passes_all(style, 0, passes);
        assert(crate::specs::part1_legacy_plan(style, 0).coding_mode is Mq);
        let mq_raw = crate::specs::part1_mq_initial(
            input@,
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        ).get_Ok_0();
        assert(crate::specs::part1_legacy_segment_setup(initial_state, mq_raw) == (initial_state, mq_init));
    }
    true
}

/// Fast Legacy Tier-1 decoder entry point for discarded resolution levels (skips word export).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires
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
        matches!(style.block_coding, super::Tier1BlockCoding::Legacy),
    ensures
        ok ==> {
            let initial_plane = crate::specs::private_legacy_empty_plane(width, height);
            let initial_state = crate::specs::Tier1DecoderState {
                plane: initial_plane,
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
            crate::specs::part1_legacy_segment(
                initial_state,
                input@,
                passes,
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            ).0.is_ok()
        },
))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_decode_fast_legacy_discard(
    width: u16,
    height: u16,
    effective_bitplanes: u16,
    zero_bitplanes: u16,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    orientation: SubbandOrientation,
    style: Tier1CodingStyle,
    input: &[u8],
    passes: u32,
    fast_scratch: &mut FastLegacyScratch,
    limits: &ResourceLimits,
) -> bool {
    try_decode_fast_legacy_into_scratch(
        width,
        height,
        effective_bitplanes,
        zero_bitplanes,
        allow_multiple_ht_sets,
        ht_magnitude_bound,
        orientation,
        style,
        input,
        passes,
        fast_scratch,
        limits,
    )
}

/// Fast Legacy Tier-1 decoder streaming decoded coefficients directly row-major into an `i32`
/// Mallat plane (for `roi_shift == 0`, with `step == 1` for 5/3 or `step > 0` for 9/7).
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(status =>
    requires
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
        matches!(style.block_coding, super::Tier1BlockCoding::Legacy),
        stride > 0 && plan_h > 0,
        old(plane)@.len() == stride * plan_h,
        dst_x + (width as usize) <= stride && dst_y + (height as usize) <= plan_h,
        if reversible { step == 1i64 } else { step > 0i64 },
        forall|r: int, c: int| 0 <= r < height && 0 <= c < width ==>
            #[trigger] old(plane)@[(dst_y as int + r) * (stride as int) + (dst_x as int + c)] == 0i32,
    ensures
        final(plane)@.len() == old(plane)@.len(),
        matches!(status, FastLegacyDirectStatus::Declined) ==> (
            final(plane)@ == old(plane)@ && *final(nonzero) == *old(nonzero)
        ),
        matches!(status, FastLegacyDirectStatus::Placed) ==> {
            let w = width as usize;
            let h = height as usize;
            let initial_plane = crate::specs::private_legacy_empty_plane(width, height);
            let initial_state = crate::specs::Tier1DecoderState {
                plane: initial_plane,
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
                input@,
                passes,
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            );
            let values = crate::specs::part2_fused_values(seg.1.plane, 0u8, step, reversible);
            let max_in: i64 = if reversible {
                134_217_728i64
            } else {
                67_108_864i64
            };
            seg.0.is_ok()
                && seg.1.plane.width == width
                && seg.1.plane.height == height
                && seg.1.plane.coefficients.len() == w * h
                && (forall|k: int| 0 <= k < (w * h) as int ==> {
                    let c_spec = #[trigger] seg.1.plane.coefficients[k];
                    let mv = crate::specs::part2_narrow_magnitude(c_spec);
                    c_spec.limbs.len() == 6
                        && mv.is_some()
                        && crate::specs::part1_maxshift_restore(mv.get_Some_0(), 0u8)
                            <= crate::specs::part2_fused_maximum(step, reversible)
                        && -max_in <= values[k]
                        && values[k] <= max_in
                })
                && (forall|pr: int, pc: int| #![trigger final(plane)@[pr * (stride as int) + pc]]
                    0 <= pr < plan_h && 0 <= pc < stride ==> {
                        let in_block = dst_y as int <= pr && pr < (dst_y + h) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int;
                        final(plane)@[pr * (stride as int) + pc] == if in_block {
                            values[(pr - dst_y as int) * (w as int) + (pc - dst_x as int)] as i32
                        } else {
                            old(plane)@[pr * (stride as int) + pc]
                        }
                    })
                && (!*final(nonzero) ==> (!*old(nonzero)
                    && forall|pr: int, pc: int| #![trigger final(plane)@[pr * (stride as int) + pc]]
                        dst_y as int <= pr && pr < (dst_y + h) as int
                            && dst_x as int <= pc && pc < (dst_x + w) as int ==>
                            final(plane)@[pr * (stride as int) + pc] == 0i32))
        },
))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_decode_fast_legacy_to_i32_plane(
    width: u16,
    height: u16,
    effective_bitplanes: u16,
    zero_bitplanes: u16,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    orientation: SubbandOrientation,
    style: Tier1CodingStyle,
    input: &[u8],
    passes: u32,
    fast_scratch: &mut FastLegacyScratch,
    plane: &mut [i32],
    stride: usize,
    dst_x: usize,
    dst_y: usize,
    plan_h: usize,
    step: i64,
    reversible: bool,
    nonzero: &mut bool,
    limits: &ResourceLimits,
) -> FastLegacyDirectStatus {
    if !try_decode_fast_legacy_into_scratch(
        width,
        height,
        effective_bitplanes,
        zero_bitplanes,
        allow_multiple_ht_sets,
        ht_magnitude_bound,
        orientation,
        style,
        input,
        passes,
        fast_scratch,
        limits,
    ) {
        return FastLegacyDirectStatus::Declined;
    }
    let w = usize::from(width);
    let h = usize::from(height);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost seg_plane = crate::specs::part1_legacy_segment(
            crate::specs::Tier1DecoderState {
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
            },
            input@,
            passes,
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        ).1.plane;
    }
    let flags = fast_scratch.flags_slice(w, h);
    let mag = fast_scratch.mag_slice(w, h);
    let placed = if reversible {
        export_fast_legacy_5_3_to_i32_plane(
            flags,
            mag,
            w,
            h,
            plane,
            stride,
            dst_x,
            dst_y,
            plan_h,
            nonzero,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(seg_plane)),
        )
    } else {
        export_fast_legacy_9_7_to_i32_plane(
            flags,
            mag,
            w,
            h,
            plane,
            stride,
            dst_x,
            dst_y,
            plan_h,
            step,
            nonzero,
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(Ghost(seg_plane)),
        )
    };
    if !placed {
        return FastLegacyDirectStatus::Overflow;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k: int| 0 <= k < (w * h) as int implies
            #[trigger] seg_plane.coefficients[k].limbs.len() == 6 by {
            let ty = k / (w as int);
            let tx = k % (w as int);
            assert(0 <= ty < h && 0 <= tx < w && ty * (w as int) + tx == k) by (nonlinear_arith)
                requires w > 0, h > 0, 0 <= k < w * h, ty == k / (w as int), tx == k % (w as int);
            let _c = seg_plane.coefficients[ty * (w as int) + tx];
            assert(crate::specs::tier1_empty_coefficient().limbs.len() == 6) by (compute);
        }
    }
    FastLegacyDirectStatus::Placed
}

/// Fast Legacy Tier-1 decoder entry point writing exact compact `u64` words into `scratch`.
///
/// Performs an upfront conservative work-budget check (`passes * count * 34 + 64 <= max_work_units`)
/// and returns `(false, scratch)` if the fast path cannot guarantee exact equivalence (e.g., tight
/// work budget, allocation failure, or MQ register overflow), allowing the caller to fall back cleanly
/// to the baseline compact legacy decoder.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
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
        matches!(style.block_coding, super::Tier1BlockCoding::Legacy),
    ensures
        result.0 ==> {
            let words = result.1@;
            let count = (width as nat) * (height as nat);
            let initial_plane = crate::specs::private_legacy_empty_plane(width, height);
            let initial_state = crate::specs::Tier1DecoderState {
                plane: initial_plane,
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
                input@,
                passes,
                crate::limits::resource_code_block_pass_limit(limits),
                crate::limits::resource_code_block_byte_limit(limits),
                crate::limits::resource_input_byte_limit(limits),
                crate::limits::resource_work_limit(limits),
            );
            words.len() == count
                && seg.0.is_ok()
                && seg.1.plane == crate::specs::private_legacy_compact_plane(width, height, words)
        },
))]
#[allow(clippy::too_many_arguments)]
pub(crate) fn try_decode_fast_legacy_scratch(
    width: u16,
    height: u16,
    effective_bitplanes: u16,
    zero_bitplanes: u16,
    allow_multiple_ht_sets: bool,
    ht_magnitude_bound: u8,
    orientation: SubbandOrientation,
    style: Tier1CodingStyle,
    input: &[u8],
    passes: u32,
    fast_scratch: &mut FastLegacyScratch,
    mut scratch: Vec<u64>,
    limits: &ResourceLimits,
) -> (bool, Vec<u64>) {
    if !try_decode_fast_legacy_into_scratch(
        width,
        height,
        effective_bitplanes,
        zero_bitplanes,
        allow_multiple_ht_sets,
        ht_magnitude_bound,
        orientation,
        style,
        input,
        passes,
        fast_scratch,
        limits,
    ) {
        return (false, scratch);
    }
    let w = usize::from(width);
    let h = usize::from(height);
    let count = w * h;
    // Prepare compact word output buffer.
    if scratch.len() < count {
        let extra = count - scratch.len();
        if crate::allocation::reserve_additional(&mut scratch, extra).is_err() {
            return (false, scratch);
        }
        scratch.resize(count, EMPTY_WORD);
    } else if scratch.len() > count {
        scratch.truncate(count);
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost seg_plane = crate::specs::part1_legacy_segment(
            crate::specs::Tier1DecoderState {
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
            },
            input@,
            passes,
            crate::limits::resource_code_block_pass_limit(limits),
            crate::limits::resource_code_block_byte_limit(limits),
            crate::limits::resource_input_byte_limit(limits),
            crate::limits::resource_work_limit(limits),
        ).1.plane;
    }
    export_compact_words(
        fast_scratch.flags_slice(w, h),
        fast_scratch.mag_slice(w, h),
        &mut scratch,
        w,
        h,
        #[cfg(verus_keep_ghost)]
        verus_exec_expr!(Ghost(seg_plane)),
    );
    (true, scratch)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tier1::{Tier1CodeBlockDecoder, decode_compact_legacy_with_fast_scratch};

    #[allow(clippy::too_many_arguments)]
    fn assert_matches_wide(
        w: u16,
        h: u16,
        effective_bitplanes: u16,
        orientation: SubbandOrientation,
        causal: bool,
        input: &[u8],
        passes: u32,
        fast_scratch: &mut FastLegacyScratch,
        scratch: Vec<u64>,
        limits: &ResourceLimits,
    ) -> Vec<u64> {
        let style = Tier1CodingStyle {
            vertical_causal_context: causal,
            ..Tier1CodingStyle::default()
        };
        let mut wide =
            Tier1CodeBlockDecoder::new(w, h, effective_bitplanes, orientation, style).unwrap();
        let wide_ok = wide.decode_segment(input, passes as u8, limits).is_ok();
        let (ok, words) = try_decode_fast_legacy_scratch(
            w,
            h,
            effective_bitplanes,
            0,
            false,
            74,
            orientation,
            style,
            input,
            passes,
            fast_scratch,
            scratch,
            limits,
        );
        assert_eq!(
            ok, wide_ok,
            "fast legacy ok={ok} vs wide_ok={wide_ok} ({w}x{h} bp={effective_bitplanes} passes={passes} causal={causal})"
        );
        if !wide_ok {
            return words;
        }
        assert_eq!(words.len(), usize::from(w) * usize::from(h));
        let coeffs = wide.plane().coefficients();
        assert_eq!(words.len(), coeffs.len());
        for (i, (&word, coeff)) in words.iter().zip(coeffs.iter()).enumerate() {
            let sig = (word & WORD_SIG) != 0;
            let neg = (word & WORD_NEG) != 0;
            let refined = (word & WORD_REFINED) != 0;
            let last_bp = ((word >> 32) & 0x3f) as u16;
            let raw_mag = word & 0xffff_ffff;
            assert_eq!(sig, coeff.significant, "sig mismatch at cell {i}");
            assert_eq!(neg, coeff.negative, "neg mismatch at cell {i}");
            assert_eq!(refined, coeff.refined, "refined mismatch at cell {i}");
            if sig {
                assert_eq!(
                    Some(last_bp),
                    coeff.legacy_bitplane,
                    "last_bp mismatch at cell {i}"
                );
                assert_eq!(raw_mag, coeff.magnitude, "mag mismatch at cell {i}");
            } else {
                assert_eq!(word, EMPTY_WORD, "empty word mismatch at cell {i}");
            }
        }
        words
    }

    #[test]
    fn fast_legacy_matches_wide_across_orientations_causal_partial_stripes_and_truncations() {
        let limits = ResourceLimits::default();
        let payloads: [&[u8]; 4] = [
            &[
                0x84, 0x3f, 0x00, 0xff, 0x7f, 0x12, 0x55, 0xa9, 0x03, 0xff, 0x00, 0xfe,
            ],
            &[
                0xff, 0x8f, 0x11, 0x22, 0x33, 0xff, 0x90, 0x44, 0x55, 0x66, 0x77, 0x88,
            ],
            &[
                0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0xff, 0x00, 0x80, 0x40, 0x20, 0x10,
            ],
            &[
                0xde, 0xad, 0xbe, 0xef, 0x5a, 0xa5, 0xc3, 0x3c, 0xff, 0x7f, 0xff, 0x80,
            ],
        ];
        let mut fast_scratch = FastLegacyScratch::new();
        let mut scratch = Vec::new();
        let orientations = [
            SubbandOrientation::Ll,
            SubbandOrientation::Lh,
            SubbandOrientation::Hl,
            SubbandOrientation::Hh,
        ];
        let shapes = [(1, 1), (3, 5), (7, 11), (16, 16), (32, 13), (64, 64)];
        for (idx, &(w, h)) in shapes.iter().enumerate() {
            let input = payloads[idx % payloads.len()];
            let orient = orientations[idx % orientations.len()];
            for causal in [false, true] {
                for &(bp, passes) in &[(1, 1), (4, 1), (4, 2), (4, 3), (4, 4), (6, 10), (8, 22)] {
                    scratch = assert_matches_wide(
                        w,
                        h,
                        bp,
                        orient,
                        causal,
                        input,
                        passes,
                        &mut fast_scratch,
                        scratch,
                        &limits,
                    );
                }
            }
        }
    }

    #[test]
    fn fast_legacy_supports_full_31_bitplane_range_and_scratch_reuse() {
        let limits = ResourceLimits::default();
        let input = [
            0xaa, 0x55, 0x13, 0x37, 0xc0, 0xde, 0xff, 0x7f, 0x01, 0x80, 0x42, 0x99, 0x7e, 0x6d,
            0x5c, 0x4b,
        ];
        let mut fast_scratch = FastLegacyScratch::new();
        let mut scratch = Vec::new();
        // Top bitplane = 30, MagRef runs on bp = 29..=0 (91 total passes).
        scratch = assert_matches_wide(
            8,
            8,
            31,
            SubbandOrientation::Hh,
            false,
            &input,
            91,
            &mut fast_scratch,
            scratch,
            &limits,
        );
        let peak_flags_cap = fast_scratch.flags.capacity();
        let peak_mag_cap = fast_scratch.mag.capacity();
        // Reuse on a smaller causal block with truncated pass count (stops after SigProp).
        scratch = assert_matches_wide(
            4,
            3,
            31,
            SubbandOrientation::Hl,
            true,
            &input,
            89,
            &mut fast_scratch,
            scratch,
            &limits,
        );
        assert_eq!(fast_scratch.flags.capacity(), peak_flags_cap);
        assert_eq!(fast_scratch.mag.capacity(), peak_mag_cap);
        let _ = scratch;
    }

    #[test]
    fn fast_legacy_declines_tight_work_budget_and_falls_back_cleanly() {
        let tight = ResourceLimits::default()
            .with_maximum_work_units(10_000)
            .unwrap();
        let style = Tier1CodingStyle::default();
        let input = [0x84_u8, 0x3f, 0x00, 0xff, 0x7f, 0x12, 0x55];
        let mut fast_scratch = FastLegacyScratch::new();
        // 16 * 16 * 10 * 34 + 64 = 87_104 > 10_000 -> upfront work budget declines fast path.
        let (fast_ok, scratch) = try_decode_fast_legacy_scratch(
            16,
            16,
            6,
            0,
            false,
            74,
            SubbandOrientation::Ll,
            style,
            &input,
            10,
            &mut fast_scratch,
            Vec::new(),
            &tight,
        );
        assert!(!fast_ok);
        // Wrapper falls back cleanly to baseline and succeeds within the tight budget.
        let (fallback_ok, words) = decode_compact_legacy_with_fast_scratch(
            16,
            16,
            6,
            0,
            false,
            74,
            SubbandOrientation::Ll,
            style,
            &input,
            10,
            &mut fast_scratch,
            scratch,
            &tight,
        );
        assert!(fallback_ok);
        let mut wide =
            Tier1CodeBlockDecoder::new(16, 16, 6, SubbandOrientation::Ll, style).unwrap();
        wide.decode_segment(&input, 10, &tight).unwrap();
        for (i, (&word, coeff)) in words
            .iter()
            .zip(wide.plane().coefficients().iter())
            .enumerate()
        {
            assert_eq!((word & WORD_SIG) != 0, coeff.significant, "cell {i}");
            if coeff.significant {
                assert_eq!(word & 0xffff_ffff, coeff.magnitude, "cell {i}");
                assert_eq!(
                    Some(((word >> 32) & 0x3f) as u16),
                    coeff.legacy_bitplane,
                    "cell {i}"
                );
            }
        }
    }

    #[test]
    fn fast_legacy_direct_i32_matches_quantize_bounded_across_5_3_and_9_7() {
        assert_eq!(
            DIRECT_MAX_5_3_INPUT,
            crate::transform::MAX_5_3_1D_INPUT as u32
        );
        assert_eq!(
            DIRECT_MAX_9_7_INPUT,
            i64::from(crate::transform::MAX_9_7_1D_INPUT)
        );
        let limits = ResourceLimits::default();
        let style = Tier1CodingStyle::default();
        let input = [
            0x84_u8, 0x3f, 0x00, 0xff, 0x7f, 0x12, 0x55, 0xa9, 0x03, 0xff, 0x00, 0xfe,
        ];
        let mut fast_scratch = FastLegacyScratch::new();
        let sentinel = 0x1234_5678_i32;

        // Warm up scratch on largest block first so we can verify zero reallocation on reuse.
        let mut warm_plane = vec![0_i32; 16 * 16];
        let mut warm_nz = false;
        assert_eq!(
            try_decode_fast_legacy_to_i32_plane(
                16,
                16,
                6,
                0,
                false,
                74,
                SubbandOrientation::Ll,
                style,
                &input,
                16,
                &mut fast_scratch,
                &mut warm_plane,
                16,
                0,
                0,
                16,
                1,
                true,
                &mut warm_nz,
                &limits,
            ),
            FastLegacyDirectStatus::Placed
        );
        let peak_flags_cap = fast_scratch.flags.capacity();
        let peak_mag_cap = fast_scratch.mag.capacity();

        for &(w, h, bp, passes) in &[(7_u16, 11_u16, 6_u16, 10_u32), (13, 9, 8, 22)] {
            let mut wide =
                Tier1CodeBlockDecoder::new(w, h, bp, SubbandOrientation::Hl, style).unwrap();
            wide.decode_segment(&input, passes as u8, &limits).unwrap();
            let stride = usize::from(w) + 5;
            let plan_h = usize::from(h) + 4;
            let dst_x = 3;
            let dst_y = 2;

            for &(reversible, step) in &[
                (true, 1_i64),
                (false, 1_i64),
                (false, 3_i64),
                (false, 65_536_i64),
                (false, 65_537_i64),
                (false, 100_001_i64),
            ] {
                let mut plane = vec![sentinel; stride * plan_h];
                for r in 0..usize::from(h) {
                    for c in 0..usize::from(w) {
                        plane[(dst_y + r) * stride + (dst_x + c)] = 0;
                    }
                }
                let mut nz = false;
                let status = try_decode_fast_legacy_to_i32_plane(
                    w,
                    h,
                    bp,
                    0,
                    false,
                    74,
                    SubbandOrientation::Hl,
                    style,
                    &input,
                    passes,
                    &mut fast_scratch,
                    &mut plane,
                    stride,
                    dst_x,
                    dst_y,
                    plan_h,
                    step,
                    reversible,
                    &mut nz,
                    &limits,
                );
                assert_eq!(status, FastLegacyDirectStatus::Placed);
                let mut expected_nz = false;
                for pr in 0..plan_h {
                    for pc in 0..stride {
                        let actual = plane[pr * stride + pc];
                        if pr >= dst_y
                            && pr < dst_y + usize::from(h)
                            && pc >= dst_x
                            && pc < dst_x + usize::from(w)
                        {
                            let r = pr - dst_y;
                            let c = pc - dst_x;
                            let coeff = wide.plane().coefficients()[r * usize::from(w) + c];
                            let expected = if !coeff.significant {
                                0_i32
                            } else {
                                let bp_last = coeff.legacy_bitplane.unwrap();
                                let midpoint = if bp_last == 0 {
                                    0
                                } else {
                                    1_u64 << (bp_last - 1)
                                };
                                let mag = coeff.magnitude + midpoint;
                                crate::transform::quantize_bounded_magnitude(
                                    mag,
                                    coeff.negative,
                                    step,
                                    reversible,
                                ) as i32
                            };
                            if expected != 0 {
                                expected_nz = true;
                            }
                            assert_eq!(
                                actual, expected,
                                "mismatch at ({r},{c}) rev={reversible} step={step}"
                            );
                        } else {
                            assert_eq!(actual, sentinel, "corrupted sentinel at ({pr},{pc})");
                        }
                    }
                }
                assert_eq!(nz, expected_nz);
            }
        }
        assert_eq!(fast_scratch.flags.capacity(), peak_flags_cap);
        assert_eq!(fast_scratch.mag.capacity(), peak_mag_cap);
    }

    #[test]
    fn fast_legacy_direct_i32_handles_overflow_declined_and_discard() {
        let limits = ResourceLimits::default();
        let style = Tier1CodingStyle::default();
        let input = [
            0xaa_u8, 0x55, 0x13, 0x37, 0xc0, 0xde, 0xff, 0x7f, 0x01, 0x80, 0x42, 0x99,
        ];
        let mut fast_scratch = FastLegacyScratch::new();

        // 1. 9/7 overflow when step > 2 * MAX_9_7_1D_INPUT (eff_max == 0) on non-zero block.
        let mut plane = vec![0_i32; 64];
        let mut nz = false;
        assert_eq!(
            try_decode_fast_legacy_to_i32_plane(
                8,
                8,
                6,
                0,
                false,
                74,
                SubbandOrientation::Ll,
                style,
                &input,
                10,
                &mut fast_scratch,
                &mut plane,
                8,
                0,
                0,
                8,
                200_000_000,
                false,
                &mut nz,
                &limits,
            ),
            FastLegacyDirectStatus::Overflow
        );

        // 2. 5/3 overflow when 31-bitplane magnitude exceeds MAX_5_3_1D_INPUT (2^27).
        let mut plane31 = vec![0_i32; 64];
        let mut nz31 = false;
        assert_eq!(
            try_decode_fast_legacy_to_i32_plane(
                8,
                8,
                31,
                0,
                false,
                74,
                SubbandOrientation::Ll,
                style,
                &input,
                91,
                &mut fast_scratch,
                &mut plane31,
                8,
                0,
                0,
                8,
                1,
                true,
                &mut nz31,
                &limits,
            ),
            FastLegacyDirectStatus::Overflow
        );

        // 3. Declined under tight work budget leaves plane and nonzero untouched.
        let tight = ResourceLimits::default()
            .with_maximum_work_units(10_000)
            .unwrap();
        let mut untouched = vec![0_i32; 256];
        let mut nz_declined = false;
        assert_eq!(
            try_decode_fast_legacy_to_i32_plane(
                16,
                16,
                6,
                0,
                false,
                74,
                SubbandOrientation::Ll,
                style,
                &input,
                10,
                &mut fast_scratch,
                &mut untouched,
                16,
                0,
                0,
                16,
                1,
                true,
                &mut nz_declined,
                &tight,
            ),
            FastLegacyDirectStatus::Declined
        );
        assert!(untouched.iter().all(|&v| v == 0));
        assert!(!nz_declined);

        // 4. Discard fast path succeeds on normal budget and declines on tight budget.
        assert!(try_decode_fast_legacy_discard(
            8,
            8,
            6,
            0,
            false,
            74,
            SubbandOrientation::Ll,
            style,
            &input,
            10,
            &mut fast_scratch,
            &limits,
        ));
        assert!(!try_decode_fast_legacy_discard(
            16,
            16,
            6,
            0,
            false,
            74,
            SubbandOrientation::Ll,
            style,
            &input,
            10,
            &mut fast_scratch,
            &tight,
        ));
    }

    #[test]
    fn fast_legacy_noncausal_unrolled_and_partial_tail_heights_match_wide() {
        let limits = ResourceLimits::default();
        let payloads: [&[u8]; 3] = [
            // Sparse/zero-heavy payload: exercises run-mode, column-skip, and fast-MPS ZC.
            &[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
            // Mixed payload: triggers run interrupts across r0 = 0..3 and MagRef first+deep paths.
            &[
                0x84, 0x3f, 0x00, 0xff, 0x7f, 0x12, 0x55, 0xa9, 0x03, 0xff, 0x00, 0xfe, 0x19, 0x71,
            ],
            // High-entropy payload: exercises dense SigProp, MagRef, and Cleanup non-run columns.
            &[
                0xde, 0xad, 0xbe, 0xef, 0x5a, 0xa5, 0xc3, 0x3c, 0xff, 0x7f, 0xff, 0x80, 0x91, 0x28,
            ],
        ];
        let orientations = [
            SubbandOrientation::Ll,
            SubbandOrientation::Lh,
            SubbandOrientation::Hl,
            SubbandOrientation::Hh,
        ];
        let mut fast_scratch = FastLegacyScratch::new();
        let mut scratch = Vec::new();
        for (i, &h) in [1_u16, 2, 3, 4, 5, 7, 8, 13, 64].iter().enumerate() {
            let w = if h == 64 { 64 } else { 9 };
            let orient = orientations[i % orientations.len()];
            for &input in &payloads {
                for causal in [false, true] {
                    for &(bp, passes) in &[(4_u16, 1_u32), (6, 10), (8, 19)] {
                        scratch = assert_matches_wide(
                            w,
                            h,
                            bp,
                            orient,
                            causal,
                            input,
                            passes,
                            &mut fast_scratch,
                            scratch,
                            &limits,
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn fast_legacy_direct_i32_column_skip_partial_tail_and_overflow() {
        let limits = ResourceLimits::default();
        let style = Tier1CodingStyle::default();
        let sparse_zero = [0x00_u8; 8];
        let mixed = [
            0xaa_u8, 0x55, 0x13, 0x37, 0xc0, 0xde, 0xff, 0x7f, 0x01, 0x80, 0x42, 0x99,
        ];
        let sentinel = 0x1357_2468_i32;
        let mut fast_scratch = FastLegacyScratch::new();

        for &h in &[1_u16, 2, 3, 4, 5, 7, 8, 13, 64] {
            let w: u16 = if h == 64 { 32 } else { 11 };
            let stride = usize::from(w) + 3;
            let plan_h = usize::from(h) + 2;
            let dst_x = 2;
            let dst_y = 1;

            for &(input, bp, passes) in &[
                (sparse_zero.as_slice(), 6_u16, 10_u32),
                (mixed.as_slice(), 6_u16, 16_u32),
            ] {
                let mut wide =
                    Tier1CodeBlockDecoder::new(w, h, bp, SubbandOrientation::Ll, style).unwrap();
                wide.decode_segment(input, passes as u8, &limits).unwrap();

                for &(reversible, step) in &[(true, 1_i64), (false, 4097_i64)] {
                    let mut plane = vec![sentinel; stride * plan_h];
                    for r in 0..usize::from(h) {
                        for c in 0..usize::from(w) {
                            plane[(dst_y + r) * stride + (dst_x + c)] = 0;
                        }
                    }
                    let mut nz = false;
                    let status = try_decode_fast_legacy_to_i32_plane(
                        w,
                        h,
                        bp,
                        0,
                        false,
                        74,
                        SubbandOrientation::Ll,
                        style,
                        input,
                        passes,
                        &mut fast_scratch,
                        &mut plane,
                        stride,
                        dst_x,
                        dst_y,
                        plan_h,
                        step,
                        reversible,
                        &mut nz,
                        &limits,
                    );
                    assert_eq!(status, FastLegacyDirectStatus::Placed);
                    let mut expected_nz = false;
                    for pr in 0..plan_h {
                        for pc in 0..stride {
                            let actual = plane[pr * stride + pc];
                            if pr >= dst_y
                                && pr < dst_y + usize::from(h)
                                && pc >= dst_x
                                && pc < dst_x + usize::from(w)
                            {
                                let r = pr - dst_y;
                                let c = pc - dst_x;
                                let coeff = wide.plane().coefficients()[r * usize::from(w) + c];
                                let expected = if !coeff.significant {
                                    0_i32
                                } else {
                                    let bp_last = coeff.legacy_bitplane.unwrap();
                                    let midpoint = if bp_last == 0 {
                                        0
                                    } else {
                                        1_u64 << (bp_last - 1)
                                    };
                                    crate::transform::quantize_bounded_magnitude(
                                        coeff.magnitude + midpoint,
                                        coeff.negative,
                                        step,
                                        reversible,
                                    ) as i32
                                };
                                if expected != 0 {
                                    expected_nz = true;
                                }
                                assert_eq!(
                                    actual, expected,
                                    "h={h} rev={reversible} step={step} cell=({r},{c})"
                                );
                            } else {
                                assert_eq!(actual, sentinel, "sentinel corrupted at ({pr},{pc})");
                            }
                        }
                    }
                    assert_eq!(nz, expected_nz, "nz mismatch for h={h} rev={reversible}");
                }
            }
        }

        // Overflow checks on both full 4-row stripes (h=8) and partial tail stripes (h=5, h=7).
        for &h in &[5_u16, 7, 8] {
            let mut plane = vec![0_i32; 8 * usize::from(h)];
            let mut nz = false;
            assert_eq!(
                try_decode_fast_legacy_to_i32_plane(
                    8,
                    h,
                    31,
                    0,
                    false,
                    74,
                    SubbandOrientation::Ll,
                    style,
                    &mixed,
                    91,
                    &mut fast_scratch,
                    &mut plane,
                    8,
                    0,
                    0,
                    usize::from(h),
                    1,
                    true,
                    &mut nz,
                    &limits,
                ),
                FastLegacyDirectStatus::Overflow
            );
            plane.fill(0);
            nz = false;
            assert_eq!(
                try_decode_fast_legacy_to_i32_plane(
                    8,
                    h,
                    6,
                    0,
                    false,
                    74,
                    SubbandOrientation::Ll,
                    style,
                    &mixed,
                    10,
                    &mut fast_scratch,
                    &mut plane,
                    8,
                    0,
                    0,
                    usize::from(h),
                    200_000_000,
                    false,
                    &mut nz,
                    &limits,
                ),
                FastLegacyDirectStatus::Overflow
            );
        }
    }

    #[test]
    fn fast_legacy_scratch_inline_zero_heap_and_heap_fallback_bit_exact() {
        assert!(std::mem::size_of::<FastLegacyScratch>() <= 32_768);
        let limits = ResourceLimits::default();
        let style = Tier1CodingStyle::default();
        let make_payload = |len: usize| -> Vec<u8> {
            let pattern = [
                0x84_u8, 0x3f, 0x00, 0xfe, 0x7f, 0x12, 0x55, 0xa9, 0x03, 0x7e, 0x19, 0x71,
            ];
            (0..len).map(|i| pattern[i % pattern.len()]).collect()
        };

        // 1. All standard <= 64x64 blocks (and exact inline padded boundary: 4094 + 2 == 4096)
        // must perform zero heap allocations across all three FastLegacyScratch Vecs.
        let mut inline_scratch = FastLegacyScratch::new();
        let mut word_scratch = Vec::new();
        let boundary_payload = make_payload(INLINE_PADDED_CAP - 2);
        for &(w, h) in &[(1_u16, 1_u16), (16, 16), (32, 32), (64, 64), (32, 128)] {
            let input = if (w, h) == (64, 64) {
                boundary_payload.as_slice()
            } else {
                &boundary_payload[..64]
            };
            word_scratch = assert_matches_wide(
                w,
                h,
                6,
                SubbandOrientation::Hl,
                false,
                input,
                10,
                &mut inline_scratch,
                word_scratch,
                &limits,
            );
            let mut plane = vec![0_i32; usize::from(w) * usize::from(h)];
            let mut nz = false;
            assert_eq!(
                try_decode_fast_legacy_to_i32_plane(
                    w,
                    h,
                    6,
                    0,
                    false,
                    74,
                    SubbandOrientation::Hl,
                    style,
                    input,
                    10,
                    &mut inline_scratch,
                    &mut plane,
                    usize::from(w),
                    0,
                    0,
                    usize::from(h),
                    1,
                    true,
                    &mut nz,
                    &limits,
                ),
                FastLegacyDirectStatus::Placed
            );
            assert!(try_decode_fast_legacy_discard(
                w,
                h,
                6,
                0,
                false,
                74,
                SubbandOrientation::Hl,
                style,
                input,
                10,
                &mut inline_scratch,
                &limits,
            ));
            assert_eq!(
                inline_scratch.flags.capacity(),
                0,
                "unexpected flags heap alloc for {w}x{h}"
            );
            assert_eq!(
                inline_scratch.mag.capacity(),
                0,
                "unexpected mag heap alloc for {w}x{h}"
            );
            assert_eq!(
                inline_scratch.padded.capacity(),
                0,
                "unexpected padded heap alloc for {w}x{h}"
            );
        }

        // 2. Wide blocks with f_len > INLINE_FLAGS_CAP (128x32: 130*10=1300, 256x16: 258*6=1548)
        // fall back cleanly to heap flags/mag while keeping padded inline, with bit-exact parity.
        let mut wide_scratch = FastLegacyScratch::new();
        for &(w, h) in &[(128_u16, 32_u16), (256, 16)] {
            word_scratch = assert_matches_wide(
                w,
                h,
                6,
                SubbandOrientation::Lh,
                false,
                &boundary_payload[..64],
                10,
                &mut wide_scratch,
                word_scratch,
                &limits,
            );
            let mut wide_ref =
                Tier1CodeBlockDecoder::new(w, h, 6, SubbandOrientation::Lh, style).unwrap();
            wide_ref
                .decode_segment(&boundary_payload[..64], 10, &limits)
                .unwrap();
            let mut plane = vec![0_i32; usize::from(w) * usize::from(h)];
            let mut nz = false;
            assert_eq!(
                try_decode_fast_legacy_to_i32_plane(
                    w,
                    h,
                    6,
                    0,
                    false,
                    74,
                    SubbandOrientation::Lh,
                    style,
                    &boundary_payload[..64],
                    10,
                    &mut wide_scratch,
                    &mut plane,
                    usize::from(w),
                    0,
                    0,
                    usize::from(h),
                    1,
                    true,
                    &mut nz,
                    &limits,
                ),
                FastLegacyDirectStatus::Placed
            );
            for (i, (&actual, coeff)) in plane
                .iter()
                .zip(wide_ref.plane().coefficients().iter())
                .enumerate()
            {
                let expected = if !coeff.significant {
                    0_i32
                } else {
                    let bp_last = coeff.legacy_bitplane.unwrap();
                    let midpoint = if bp_last == 0 {
                        0
                    } else {
                        1_u64 << (bp_last - 1)
                    };
                    crate::transform::quantize_bounded_magnitude(
                        coeff.magnitude + midpoint,
                        coeff.negative,
                        1,
                        true,
                    ) as i32
                };
                assert_eq!(actual, expected, "direct i32 mismatch for {w}x{h} cell {i}");
            }
        }
        assert!(wide_scratch.flags.capacity() >= 1548);
        assert!(wide_scratch.mag.capacity() >= 4096);
        assert_eq!(wide_scratch.padded.capacity(), 0);
        // Reusing wide_scratch back on an inline 64x64 block stays bit-exact.
        word_scratch = assert_matches_wide(
            64,
            64,
            6,
            SubbandOrientation::Hh,
            true,
            &boundary_payload[..64],
            10,
            &mut wide_scratch,
            word_scratch,
            &limits,
        );

        // 3. Oversized MQ payload (padded_len = INLINE_PADDED_CAP + 1) falls back cleanly to heap
        // padded while keeping flags and mag completely inline.
        let oversized_payload = make_payload(INLINE_PADDED_CAP - 1);
        let mut padded_fallback = FastLegacyScratch::new();
        word_scratch = assert_matches_wide(
            64,
            64,
            6,
            SubbandOrientation::Ll,
            false,
            &oversized_payload,
            10,
            &mut padded_fallback,
            word_scratch,
            &limits,
        );
        assert_eq!(padded_fallback.flags.capacity(), 0);
        assert_eq!(padded_fallback.mag.capacity(), 0);
        assert!(padded_fallback.padded.capacity() > INLINE_PADDED_CAP);
        let _ = word_scratch;
    }
}
