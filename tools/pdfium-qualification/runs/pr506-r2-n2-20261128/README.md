# PR506 r2 exact-source N2/LLVM24 PDFium qualification (`Base 329ba40` vs `PR506 7a5dc37`)

## Complete Qualification Receipt

- **Sources (freshly built and executed, no historical Base substitution):**
  - `Base`: `329ba40c302c6d30f683099cf849480258cd0534` (current merged `main` including #504 and #507)
  - `PR506`: `7a5dc3707b3079dfba4609535592addc08710dbb` (updated draft PR #506 with `discard = Some(0)` fix, `perf/private-compact-legacy-469-470`, refs #469, #470, #474)
- **Immutable harness:** `90dd9f013c35739a7d67de869180b62a08bcea23` (`tools/pdfium-qualification`)
- **Functional-only checkpoint commit:** `bd9982ad2621e063d9e42d91548b4b3e91badb9d`
- **Environment:** Native Neoverse-N2 ARM64 (shared host), CPU 2, Clang `c3223914b508` / Chromium rustc `41b321963` (LLVM 24), PDFium `68f43efa` (prepared `fde5c34a`), `pdfium_tests` `2bcc4fdc`, Hayro `e7ada135`, default features, 2 GiB `RLIMIT_DATA` cap, C/C++ O3/native/ThinLTO/NDEBUG, Rust opt3/native/CGU1/linker-plugin-LTO, final `--lto-O3`. Unchanged OpenJPEG2 binary `b7a74c7901802caefe44b380bc9b3d1779d530b6b9c8462ba7fd0cba9d295b53`.

## Functional, Reference, Diagnostic, and Unit Test Gates

- **Targeted PDFium unit tests:** **46/46 PASS** (`17 Shim + 6 FFI` per source, 0 failures/errors/disabled).
- **Functional gate (`2,521` configurations / `7,563` represented outcomes per source; `12,605` actual functional processes):** `Base` PASS (`0` diffs), `PR506` PASS (`0` diffs), `compare_runs.py` PASS (`0` diffs). Also confirmed `#507` fixes strict Shim on `conformance/jp2_jpx_brand_rreq.jp2` (`ok`/`exact` across all 4 strict configs).
- **Actual stderr diagnostic parity:** `7,563/7,563` matched (`0` differences).
- **Independent reference controls:** `20/20` (`10/source`) executed and preserved.

## Paired 3-Round Performance Summary (`390` source/case-rounds, `1,170` fresh timed processes on CPU 2)

Three-round paired ratios and fixed-cohort geometric means are descriptive, not confirmatory CIs or population-tail proof. No per-process RSS attribution was fabricated.

| Backend | All 65 Geomean | 16 Synthetic Geomean | 4 HT Geomean | 6 Embedded Geomean | 39 PDFs Geomean | Worst Median Case | Medians > 1.05 | p90 > 1.05 |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| **Shim** | **0.9996** (`-0.04%`) | 1.0001 | 0.9980 | 1.0031 | 0.9989 | `wrapped/synthetic-256-L-noise-lossy.pdf` (`1.0137`) | **0** | 1 |
| **Direct FFI** | **0.9853** (`-1.47%`) | 1.0027 | 0.9937 | 0.9973 | **0.9756** (`-2.44%`) | `wrapped/synthetic-1024-L-noise-lossy.pdf` (`1.0257`) | **0** | 2 |
| **OpenJPEG2 (unchanged control)** | 1.0021 | 1.0019 | 1.0007 | 1.0044 | 1.0020 | `resources/pixel/bug_1012369.pdf` (`1.0600`) | 3 | 3 |

### Critical Technical Finding: `PrivateLegacyTile` Delivers `-22% to -34%` Where Reached, but `decode_pdf_compatible` (`decode_trailer_tile`) Still Bypasses It

With `discard = Some(0)` now accepted by `private_legacy::eligible`, the **3 PDFium workloads that call `decode_codestream_selected`** (`rust_jpx_ffi.rs` indexed PDFs) immediately entered `PrivateLegacyTile` and achieved massive speedups:
- `resources/pixel/jpxdecode_indexed.pdf`: **FFI `0.6557` (`-34.43%`, `0.982 -> 0.639 ms`)** vs Shim `0.9802`
- `resources/pixel/jpxdecode_indexed2.pdf`: **FFI `0.6962` (`-30.38%`, `0.823 -> 0.582 ms`)** vs Shim `1.0035`
- `resources/pixel/bug_71.pdf`: **FFI `0.7794` (`-22.06%`, `3.434 -> 2.672 ms`)** vs Shim `0.9964`

However, **all 65/65 Shim workloads and the remaining 62/65 FFI workloads** run in PDFium lenient mode via `decode_pdf_compatible`, which routes legacy Part 1 streams (`prepared.ordinary == false`) through `decode_pdf_layout` (`src/decode/pdf_compat.rs:342`) → `decode_trailer_layout` → **`decode_trailer_tile` (`src/decode/pdf_trailers.rs:188`)** — and **`decode_trailer_tile` never invokes `private_legacy::eligible` / `private_legacy::try_decode`**. Wiring `private_legacy::try_decode` as a fast path inside `decode_trailer_tile` (falling back to trailer recovery on `Err(restored)`) will unlock the `-22% to -34%` legacy speedup across all 61 legacy workloads on both Shim and FFI in PDFium.

### Retained Adverse Rows (All > 1.05 Median/p90 Rows Preserved, Not Waived)

- **Rust medians > 1.05:** `0` (Shim max `1.0137`, FFI max `1.0257`)
- **Unchanged OpenJPEG2 medians > 1.05 (3 rows):** `resources/pixel/bug_1012369.pdf` (`1.0600`), `resources/bug_1396264.pdf` (`1.0557`), `embedded/98cfa38a-280.jp2` (`1.0551`)
- **Rust Shim p90 > 1.05 (1 row):**
  - Shim `resources/pixel/jpxdecode_smask_in_data_2.pdf`: p50 `0.9757`, p90 ratio `1.0961` (rounds `1.096/1.463/0.980`, `0.431 -> 0.480 ms`)
- **Rust FFI p90 > 1.05 (2 rows):**
  - FFI `embedded/8ac3ec64-255.jp2`: p50 `0.9941`, p90 ratio `1.1689` (rounds `1.196/1.009/1.169`, `0.696 -> 0.833 ms`)
  - FFI `resources/pixel/jpxdecode_without_colorspace.pdf`: p50 `1.0151`, p90 ratio `1.1221` (rounds `1.122/1.128/1.052`, `0.971 -> 1.090 ms`)
- **Unchanged OpenJPEG2 p90 > 1.05 (3 rows):** `embedded/98cfa38a-280.jp2` (`1.1202`), `wrapped/synthetic-256-L-smooth-lossy.pdf` (`1.0733`), `resources/pixel/jpxdecode_indexed.pdf` (`1.0698`).

No merge, release, backport, runtime change, or #469/#470/#474 closure was performed.
