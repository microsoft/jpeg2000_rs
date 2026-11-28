# PR506 exact-source N2/LLVM24 PDFium qualification (`Base 142df8d` vs `PR506 3f4a957`)

## Complete Qualification Receipt

- **Sources (freshly built and executed, no historical Base substitution):**
  - `Base`: `142df8dfbb83c02f7aaf3b0e70ce275df5236801` (current merged `main` including #504)
  - `PR506`: `3f4a957e2fb52a8e8012028e0ecb7b8e6e6f655a` (draft PR #506, `perf/private-compact-legacy-469-470`, refs #469, #470, #474)
- **Immutable harness:** `90dd9f013c35739a7d67de869180b62a08bcea23` (`tools/pdfium-qualification`)
- **Functional-only checkpoint commit:** `c2f0a8cd88d4236f2a1d6291d5b3292cfa1df79e`
- **Environment:** Native Neoverse-N2 ARM64 (shared host), CPU 2, Clang `c3223914b508` / Chromium rustc `41b321963` (LLVM 24), PDFium `68f43efa` (prepared `fde5c34a`), `pdfium_tests` `2bcc4fdc`, Hayro `e7ada135`, default features, 2 GiB `RLIMIT_DATA` cap, C/C++ O3/native/ThinLTO/NDEBUG, Rust opt3/native/CGU1/linker-plugin-LTO, final `--lto-O3`. Unchanged OpenJPEG2 binary `b7a74c7901802caefe44b380bc9b3d1779d530b6b9c8462ba7fd0cba9d295b53`.

## Functional, Reference, Diagnostic, and Unit Test Gates

- **Targeted PDFium unit tests:** **46/46 PASS** (`17 Shim + 6 FFI` per source, 0 failures/errors/disabled).
- **Functional gate (`2,521` configurations / `7,563` represented outcomes per source; `12,605` actual functional processes):** `Base` PASS (`0` diffs), `PR506` PASS (`0` diffs), `compare_runs.py` PASS (`0` diffs).
- **Actual stderr diagnostic parity:** `7,563/7,563` matched (`0` differences).
- **Independent reference controls:** `20/20` (`10/source`) executed and preserved.

## Paired 3-Round Performance Summary (`390` source/case-rounds, `1,170` fresh timed processes on CPU 2)

Three-round paired ratios and fixed-cohort geometric means are descriptive, not confirmatory CIs or population-tail proof. No per-process RSS attribution was fabricated.

| Backend | All 65 Geomean | 16 Synthetic Geomean | 4 HT Geomean | 6 Embedded Geomean | 39 PDFs Geomean | Worst Median Case | Medians > 1.05 | p90 > 1.05 |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| **Shim** | **0.9987** (`-0.13%`) | 0.9988 | 0.9956 | 0.9983 | 0.9991 | `resources/pixel/bug_1012369.pdf` (`1.0190`) | **0** | 4 |
| **Direct FFI** | **1.0014** (`+0.14%`) | 1.0030 | 0.9991 | 1.0022 | 1.0008 | `embedded/8ac3ec64-256.jp2` (`1.0265`) | **0** | 4 |
| **OpenJPEG2 (unchanged control)** | 1.0006 | 0.9979 | 1.0006 | 1.0061 | 1.0009 | `embedded/8ac3ec64-255.jp2` (`1.0437`) | 0 | 4 |

### Critical Technical Finding: Why `PR506` Measured Neutral on PDFium

In `src/decode/private_legacy.rs:53`, `private_legacy::eligible()` currently rejects ANY selected decode with:
```rust
if discard.is_some()
```
Both PDFium integrations (`adapters/openjpeg-capi/src/lib.rs` Shim and `rust_jpx_ffi.rs` Direct FFI) call `decode_jp2_selected`, `decode_codestream_selected`, and `decode_pdf_compatible` with `DecodeSelection::default().with_discard_levels(0)`, which passes `discard = Some(0)` (not `None`). Consequently, `PrivateLegacyTile` was bypassed on all 65/65 PDFium workloads (unlike `private_ht::standard_eligible` in `src/decode/private_ht.rs:887`, which checks `discard.unwrap_or(0) != 0`). Enabling `discard == Some(0)` in `private_legacy::eligible()` (and matching selected-mode `maximum_resolution_counts` handling) is needed for PDFium to capture the `-34% to -38%` speedup observed on unselected `decode_jp2`/`decode_codestream`.

### Retained Adverse Rows (All > 1.05 Median/p90 Rows Preserved, Not Waived)

- **Rust medians > 1.05:** `0` (Shim max `1.0190`, FFI max `1.0265`)
- **Unchanged OpenJPEG2 medians > 1.05:** `0` (max `1.0437`)
- **Rust Shim p90 > 1.05 (4 rows):**
  - Shim `resources/pixel/jpxdecode_without_smaskindata.pdf`: p50 `0.9787`, p90 ratio `1.1397` (rounds `1.140/1.222/0.793`, `0.669 -> 0.763 ms`)
  - Shim `resources/pixel/jpxdecode_without_bitspercomponent.pdf`: p50 `0.9906`, p90 ratio `1.1179` (rounds `0.847/1.135/1.118`, `1.010 -> 1.053 ms`)
  - Shim `embedded/8ac3ec64-256.jp2`: p50 `1.0145`, p90 ratio `1.0540` (rounds `1.054/1.060/0.998`, `0.865 -> 0.917 ms`)
  - Shim `wrapped/synthetic-1024-L-smooth-lossless.pdf`: p50 `1.0105`, p90 ratio `1.0529` (rounds `1.077/1.053/0.997`, `40.999 -> 42.812 ms`)
- **Rust FFI p90 > 1.05 (4 rows):**
  - FFI `resources/pixel/jpxdecode_smask_in_data_2.pdf`: p50 `1.0044`, p90 ratio `1.5316` (rounds `1.609/1.532/1.024`, `0.403 -> 0.614 ms`)
  - FFI `embedded/8ac3ec64-256.jp2`: p50 `1.0265`, p90 ratio `1.2349` (rounds `1.235/1.274/0.863`, `0.723 -> 0.879 ms`)
  - FFI `resources/pixel/jpxdecode_indexed.pdf`: p50 `0.9838`, p90 ratio `1.1448` (rounds `1.298/0.979/1.145`, `1.004 -> 1.193 ms`)
  - FFI `resources/pixel/jpxdecode.pdf`: p50 `1.0018`, p90 ratio `1.0648` (rounds `1.087/1.065/1.045`, `0.925 -> 1.006 ms`)
- **Unchanged OpenJPEG2 p90 > 1.05 (4 rows):** `resources/pixel/jpxdecode_indexed2.pdf` (`1.5446`), `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf` (`1.0952`), `resources/bug_1396264.pdf` (`1.0905`), `synthetic/256-L-noise-lossy.jp2` (`1.0524`).

No merge, release, backport, runtime change, or #469/#470/#474 closure was performed.
