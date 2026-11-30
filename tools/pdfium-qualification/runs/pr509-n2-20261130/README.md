# PR509 exact-source N2/LLVM24 PDFium qualification (`Base 09d1b7c` vs `PR509 5bb3c5e`)

## Complete Qualification Receipt

- **Sources (freshly built and executed, no historical Base substitution):**
  - `Base`: `09d1b7c827335a96d76d73804abf766790e65312` (current merged `main` including #506, #507, and #508)
  - `PR509`: `5bb3c5e085e175f788d9b8596fdb284029b6e588` (draft PR #509 collapsing multi-layer Part 1 code-blocks in `PrivateLegacyTile`, `perf/private-legacy-multilayer-470`)
- **Immutable harness:** `90dd9f013c35739a7d67de869180b62a08bcea23` (`tools/pdfium-qualification`)
- **Functional-only checkpoint commit:** `5ec02f3095ad7a0b07c61a1f3c0f29a748cbb300`
- **Environment:** Native Neoverse-N2 ARM64 (shared host), CPU 2, Clang `c3223914b508` / Chromium rustc `41b321963` (LLVM 24), PDFium `68f43efa` (prepared `fde5c34a`), `pdfium_tests` `2bcc4fdc`, Hayro `e7ada135`, default features, 2 GiB `RLIMIT_DATA` cap, C/C++ O3/native/ThinLTO/NDEBUG, Rust opt3/native/CGU1/linker-plugin-LTO, final `--lto-O3`. Unchanged OpenJPEG2 binary `b7a74c7901802caefe44b380bc9b3d1779d530b6b9c8462ba7fd0cba9d295b53`.

## Functional, Reference, Diagnostic, and Unit Test Gates

- **Targeted PDFium unit tests:** **46/46 PASS** (`17 Shim + 6 FFI` per source, 0 failures/errors/disabled).
- **Functional gate (`2,521` configurations / `7,563` represented outcomes per source; `12,605` actual functional processes):** `Base` PASS (`0` diffs), `PR509` PASS (`0` diffs), `compare_runs.py` PASS (`0` diffs).
- **Actual stderr diagnostic parity:** `7,563/7,563` matched (`0` differences).
- **Independent reference controls:** `20/20` (`10/source`) executed and preserved.

## Paired 3-Round Performance Summary (`390` source/case-rounds, `1,170` fresh timed processes on CPU 2)

Three-round paired ratios and fixed-cohort geometric means are descriptive, not confirmatory CIs or population-tail proof. No per-process RSS attribution was fabricated.

| Backend | All 65 Geomean | 16 Synthetic Geomean | 4 HT Geomean | 6 Embedded Geomean | 39 PDFs Geomean | Worst Median Case | Medians > 1.05 | p90 > 1.05 |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| **Shim** | **0.9876** (`-1.24%`) | 1.0004 | 0.9985 | **0.9361** (`-6.39%`) | **0.9893** (`-1.07%`) | `embedded/8ac3ec64-256.jp2` (`1.0588`) | 2 | 5 |
| **Direct FFI** | **0.9885** (`-1.15%`) | 1.0027 | 1.0024 | **0.9429** (`-5.71%`) | **0.9884** (`-1.16%`) | `embedded/8ac3ec64-255.jp2` (`1.0864`) | 3 | 2 |
| **OpenJPEG2 (unchanged control)** | 1.0016 | 0.9982 | 0.9989 | 1.0134 | 1.0014 | `resources/pixel/jpxdecode_indexed2.pdf` (`1.0714`) | 2 | 6 |

### Multi-Layer Target Workloads & `reduce > 0` Control

| Workload | Shim `PR509/Base` (p50 ms) | FFI `PR509/Base` (p50 ms) | OpenJPEG2 Control | PR509 vs OpenJPEG2 (Shim / FFI) |
|---|---:|---:|---:|---:|
| `embedded/77e45cf2-264.jp2` | **0.6117** (`395.115 -> 237.624`, `-38.83%`) | **0.6154** (`379.330 -> 233.746`, `-38.46%`) | 1.0001 (`42.572`) | `5.56x` / `5.46x` |
| `corpus/fx/action/123.pdf` | **0.6314** (`397.374 -> 250.892`, `-36.86%`) | **0.6247** (`399.040 -> 249.263`, `-37.53%`) | 0.9931 (`55.223`) | `4.53x` / `4.50x` |
| `corpus/fx/FRC_8.2.4_part1/FRC_10_8.2.4_View_C.pdf` | **0.9554** (`72.157 -> 68.892`, `-4.46%`) | **0.9453** (`72.455 -> 68.365`, `-5.47%`) | 1.0036 | — |
| `resources/pixel/bug_453723.pdf` (`reduce > 0` control) | 1.0040 (`38.130 -> 38.291`) | 1.0075 (`37.188 -> 37.469`) | 1.0015 (`11.440`) | `3.35x` / `3.28x` |

### Overall Standing vs Legacy OpenJPEG2 (`PR509` `5bb3c5e0`)

| Cohort | Shim / OpenJPEG2 | FFI / OpenJPEG2 |
|---|---:|---:|
| **All 65** | **2.8388x** | **2.8019x** |
| **39 PDFs** | **2.3915x** | **2.3642x** |
| **6 Embedded** | **3.1493x** | **3.0286x** |
| **16 Synthetic** | 3.3923x | 3.3591x |
| **4 HT** | 6.3404x | 6.3219x |

### Retained Adverse Rows (All > 1.05 Median/p90 Rows Preserved, Not Waived)

- **Rust Shim medians > 1.05 (2 rows, both sub-0.31 ms):**
  - Shim `embedded/8ac3ec64-256.jp2`: p50 `1.0588` (rounds `1.059/1.031/1.123`, `0.283 -> 0.300 ms`, `+17.0 us`), p90 `1.2787` (`0.385 -> 0.492 ms`)
  - Shim `embedded/8ac3ec64-255.jp2`: p50 `1.0525` (rounds `1.053/1.071/1.050`, `0.287 -> 0.301 ms`, `+14.3 us`), p90 `1.2051` (`0.412 -> 0.497 ms`)
- **Rust FFI medians > 1.05 (3 rows, all sub-0.80 ms):**
  - FFI `embedded/8ac3ec64-255.jp2`: p50 `1.0864` (rounds `1.086/1.041/1.102`, `0.269 -> 0.281 ms`, `+12.2 us`), p90 `1.2049` (`0.389 -> 0.469 ms`)
  - FFI `resources/bug_1396264.pdf`: p50 `1.0540` (rounds `1.054/0.986/1.054`, `0.742 -> 0.781 ms`, `+38.9 us`), p90 `1.0703` (`0.802 -> 0.856 ms`)
  - FFI `embedded/8ac3ec64-256.jp2`: p50 `1.0537` (rounds `1.054/0.996/1.125`, `0.259 -> 0.289 ms`, `+30.2 us`), p90 `0.9872`
- **Unchanged OpenJPEG2 medians > 1.05 (2 rows):** `resources/pixel/jpxdecode_indexed2.pdf` (`1.0714`), `embedded/98cfa38a-280.jp2` (`1.0502`).
- **Rust Shim p90 > 1.05 (5 rows):** `embedded/8ac3ec64-256.jp2` (`1.2787`), `resources/pixel/jpxdecode_indexed.pdf` (`1.2605`), `embedded/8ac3ec64-255.jp2` (`1.2051`), `resources/pixel/jpxdecode.pdf` (`1.0688`), `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf` (`1.0580`).
- **Rust FFI p90 > 1.05 (2 rows):** `embedded/8ac3ec64-255.jp2` (`1.2049`), `resources/bug_1396264.pdf` (`1.0703`).
- **Unchanged OpenJPEG2 p90 > 1.05 (6 rows):** `resources/pixel/jpxdecode_indexed.pdf` (`1.4963`), `resources/pixel/jpxdecode_indexed2.pdf` (`1.4507`), `resources/pixel/jpxdecode_smask_in_data_2.pdf` (`1.2302`), `synthetic/256-RGB-smooth-lossless.jp2` (`1.1750`), `embedded/98cfa38a-280.jp2` (`1.1260`), `wrapped/ht-256-L-smooth-lossless.pdf` (`1.1077`).

No merge, release, backport, runtime change, or issue closure was performed.
