# PR506 r3 exact-source N2/LLVM24 PDFium qualification (`Base 329ba40` vs `PR506 3e697c6`)

## Complete Qualification Receipt

- **Sources (freshly built and executed, no historical Base substitution):**
  - `Base`: `329ba40c302c6d30f683099cf849480258cd0534` (current merged `main` including #504 and #507)
  - `PR506`: `3e697c6eb0c34c88d58b0f30ef49c22cdafadf30` (updated draft PR #506 wiring `PrivateLegacyTile` into `decode_trailer_tile`, `perf/private-compact-legacy-469-470`, refs #469, #470, #474)
- **Immutable harness:** `90dd9f013c35739a7d67de869180b62a08bcea23` (`tools/pdfium-qualification`)
- **Functional-only checkpoint commit:** `79a198e7740a73f3f0515b45fd409d0a46ff1448`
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
| **Shim** | **0.6932** (`-30.68%`) | **0.6132** (`-38.68%`) | 0.9997 | **0.5476** (`-45.24%`) | **0.7281** (`-27.19%`) | `embedded/77e45cf2-264.jp2` (`1.0307`) | **0** | 2 |
| **Direct FFI** | **0.6896** (`-31.04%`) | **0.6146** (`-38.54%`) | 1.0022 | **0.5239** (`-47.61%`) | **0.7258** (`-27.42%`) | `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf` (`1.0302`) | **0** | 2 |
| **OpenJPEG2 (unchanged control)** | 1.0014 | 1.0023 | 1.0057 | 0.9997 | 1.0008 | `resources/pixel/jpxdecode_indexed2.pdf` (`1.0741`) | 1 | 3 |

### Selected `PrivateLegacyTile` Wins (`decode_trailer_tile` Wired)

| Workload | Shim `PR506/Base` (p50 ms) | FFI `PR506/Base` (p50 ms) | OpenJPEG2 Control |
|---|---:|---:|---:|
| `embedded/8ac3ec64-256.jp2` | **0.4307** (`0.679 -> 0.292`) | **0.4013** (`0.664 -> 0.268`) | 1.0176 |
| `synthetic/1024-L-smooth-lossless.jp2` | **0.4421** (`39.076 -> 16.908`) | **0.4336** (`38.471 -> 16.906`) | 0.9979 |
| `embedded/8ac3ec64-255.jp2` | **0.4516** (`0.689 -> 0.315`) | **0.4079** (`0.663 -> 0.270`) | 1.0031 |
| `resources/jpx_lzw.pdf` | **0.4746** (`63.134 -> 30.665`) | **0.4612** (`63.016 -> 29.979`) | 0.9803 |
| `embedded/5e4434bd-257.jp2` | **0.4762** (`53.531 -> 25.492`) | **0.4624** (`52.465 -> 24.260`) | 0.9962 |
| `resources/pixel/bug_1012369.pdf` | **0.4788** (`1.637 -> 0.790`) | **0.4822** (`1.583 -> 0.759`) | 0.9828 |
| `resources/bug_1396264.pdf` | **0.4870** (`1.627 -> 0.784`) | **0.4870** (`1.588 -> 0.773`) | 0.9881 |
| `resources/pixel/bug_304.pdf` | **0.4902** (`53.513 -> 26.233`) | **0.4832** (`53.279 -> 25.880`) | 1.0057 |
| `resources/pixel/lzw1.pdf` | **0.4917** (`59.723 -> 29.369`) | **0.4686** (`59.689 -> 28.074`) | 0.9994 |
| `synthetic/1024-L-noise-lossy.jp2` | **0.5132** (`95.798 -> 49.060`) | **0.5164** (`96.350 -> 49.620`) | 1.0009 |
| `synthetic/1024-RGB-noise-lossy.jp2` | **0.5175** (`288.539 -> 163.582`) | **0.5127** (`288.465 -> 151.674`) | 0.9957 |
| `embedded/53ccd6a1-271.jp2` | **0.5513** (`1023.809 -> 563.677`) | **0.5176** (`1008.517 -> 519.908`) | 1.0064 |
| `synthetic/1024-RGB-smooth-lossless.jp2` | **0.5546** (`142.391 -> 83.310`) | **0.5418** (`141.229 -> 77.921`) | 0.9998 |
| `synthetic/1024-RGB-noise-lossless.jp2` | **0.8839** (`729.922 -> 642.333`) | **0.8848** (`725.736 -> 640.312`) | 1.0008 |

### Retained Adverse Rows (All > 1.05 Median/p90 Rows Preserved, Not Waived)

- **Rust medians > 1.05:** `0` (Shim max `1.0307`, FFI max `1.0302`)
- **Unchanged OpenJPEG2 medians > 1.05 (1 row):** `resources/pixel/jpxdecode_indexed2.pdf` (`1.0741`)
- **Rust Shim p90 > 1.05 (2 rows, all `< 1.13 ms`):**
  - Shim `resources/pixel/jpxdecode_smask_in_data_2.pdf`: p50 `0.9825`, p90 ratio `1.7928` (rounds `1.068/1.793/1.949`, `0.439 -> 0.803 ms`)
  - Shim `resources/pixel/jpxdecode_without_colorspace.pdf`: p50 `1.0110`, p90 ratio `1.0791` (rounds `1.188/1.079/0.878`, `1.079 -> 1.125 ms`)
- **Rust FFI p90 > 1.05 (2 rows, all `< 0.98 ms`):**
  - FFI `resources/pixel/jpxdecode_without_smaskindata.pdf`: p50 `1.0277`, p90 ratio `1.5534` (rounds `0.823/1.681/1.553`, `0.627 -> 0.974 ms`)
  - FFI `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf`: p50 `1.0302`, p90 ratio `1.0744` (rounds `1.074/1.146/1.044`, `0.766 -> 0.801 ms`)
- **Unchanged OpenJPEG2 p90 > 1.05 (3 rows):** `resources/bug_1396264.pdf` (`1.3936`), `synthetic/256-RGB-smooth-lossless.jp2` (`1.1003`), `resources/pixel/jpxdecode_indexed2.pdf` (`1.0652`).

No merge, release, backport, runtime change, or #469/#470/#474 closure was performed.
