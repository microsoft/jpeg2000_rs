# PR508 exact-source N2/LLVM24 PDFium qualification (`Base 763886e` vs `PR508 9de743c`)

## Complete Qualification Receipt

- **Sources (freshly built and executed, no historical Base substitution):**
  - `Base`: `763886ed75a1ad21ea3feb141edddde9738840b1` (current merged `main` including #506 and #507)
  - `PR508`: `9de743c3c5d5def9f256390b5542288154099d2b` (draft PR #508 extending `PrivateLegacyTile` to `discard > 0`, `perf/private-legacy-discard-469`, refs #469)
- **Immutable harness:** `90dd9f013c35739a7d67de869180b62a08bcea23` (`tools/pdfium-qualification`)
- **Functional-only checkpoint commit:** `530c02dd69e6c4e4658a3f4df752a825c4af8f31`
- **Environment:** Native Neoverse-N2 ARM64 (shared host), CPU 2, Clang `c3223914b508` / Chromium rustc `41b321963` (LLVM 24), PDFium `68f43efa` (prepared `fde5c34a`), `pdfium_tests` `2bcc4fdc`, Hayro `e7ada135`, default features, 2 GiB `RLIMIT_DATA` cap, C/C++ O3/native/ThinLTO/NDEBUG, Rust opt3/native/CGU1/linker-plugin-LTO, final `--lto-O3`. Unchanged OpenJPEG2 binary `b7a74c7901802caefe44b380bc9b3d1779d530b6b9c8462ba7fd0cba9d295b53`.

## Functional, Reference, Diagnostic, and Unit Test Gates

- **Targeted PDFium unit tests:** **46/46 PASS** (`17 Shim + 6 FFI` per source, 0 failures/errors/disabled).
- **Functional gate (`2,521` configurations / `7,563` represented outcomes per source; `12,605` actual functional processes, including all `reduce = 1, 2` configs):** `Base` PASS (`0` diffs), `PR508` PASS (`0` diffs), `compare_runs.py` PASS (`0` diffs).
- **Actual stderr diagnostic parity:** `7,563/7,563` matched (`0` differences).
- **Independent reference controls:** `20/20` (`10/source`) executed and preserved.

## Paired 3-Round Performance Summary (`390` source/case-rounds, `1,170` fresh timed processes on CPU 2)

Three-round paired ratios and fixed-cohort geometric means are descriptive, not confirmatory CIs or population-tail proof. No per-process RSS attribution was fabricated.

| Backend | All 65 Geomean | 16 Synthetic Geomean | 4 HT Geomean | 6 Embedded Geomean | 39 PDFs Geomean | Worst Median Case | Medians > 1.05 | p90 > 1.05 |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| **Shim** | **0.9623** (`-3.77%`) | 0.9963 | 1.0009 | 0.9912 | **0.9405** (`-5.95%`) | `resources/pixel/bug_1012369.pdf` (`1.0276`) | **0** | 6 |
| **Direct FFI** | **0.9621** (`-3.79%`) | 1.0009 | 1.0051 | 1.0035 | **0.9363** (`-6.37%`) | `resources/pixel/jpxdecode.pdf` (`1.0189`) | **0** | 5 |
| **OpenJPEG2 (unchanged control)** | 0.9990 | 0.9999 | 1.0017 | 0.9965 | 0.9988 | `embedded/98cfa38a-280.jp2` (`1.0454`) | 0 | 2 |

### Target Workload Result: `resources/pixel/bug_453723.pdf`

| Backend | `PR508 / Base` p50 Ratio | Base → PR508 p50 (ms) | Base → PR508 p90 (ms) | Speedup |
|---|---:|---:|---:|---:|
| **Shim** | **0.0897** (`-91.03%`) | `455.617 -> 40.869` | `460.732 -> 41.354` | **11.15x** |
| **Direct FFI** | **0.0853** (`-91.47%`) | `453.009 -> 38.812` | `456.584 -> 39.683` | **11.72x** |
| **OpenJPEG2 (unchanged control)** | 0.9878 | `11.720 -> 11.692` | `11.722 -> 11.991` | 1.01x |

### Retained Adverse Rows (All > 1.05 Median/p90 Rows Preserved, Not Waived)

- **Rust medians > 1.05:** `0` (Shim max `1.0276`, FFI max `1.0189`)
- **Unchanged OpenJPEG2 medians > 1.05:** `0` (max `1.0454`)
- **Rust Shim p90 > 1.05 (6 rows, all tiny `< 1.11 ms` workloads):**
  - Shim `resources/pixel/jpxdecode_without_smaskindata.pdf`: p50 `1.0092`, p90 ratio `1.3137` (rounds `0.759/1.344/1.314`, `0.689 -> 0.894 ms`)
  - Shim `resources/pixel/jpxdecode_indexed.pdf`: p50 `1.0060`, p90 ratio `1.2577` (rounds `1.258/1.209/1.380`, `0.644 -> 0.789 ms`)
  - Shim `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf`: p50 `0.9942`, p90 ratio `1.1483` (rounds `1.148/1.282/1.008`, `0.961 -> 1.050 ms`)
  - Shim `resources/pixel/jpxdecode_without_colorspace.pdf`: p50 `1.0131`, p90 ratio `1.1048` (rounds `1.105/1.024/1.268`, `0.953 -> 1.036 ms`)
  - Shim `resources/pixel/jpxdecode.pdf`: p50 `0.9902`, p90 ratio `1.1025` (rounds `0.843/1.175/1.103`, `1.007 -> 1.110 ms`)
  - Shim `resources/pixel/bug_1012369.pdf`: p50 `1.0276`, p90 ratio `1.0713` (rounds `1.025/1.243/1.071`, `0.863 -> 0.937 ms`)
- **Rust FFI p90 > 1.05 (5 rows):**
  - FFI `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf`: p50 `0.9823`, p90 ratio `1.2265` (rounds `1.391/1.226/1.110`, `0.750 -> 0.919 ms`)
  - FFI `resources/pixel/jpxdecode_indexed.pdf`: p50 `1.0132`, p90 ratio `1.1954` (rounds `1.195/0.724/1.370`, `0.807 -> 0.905 ms`)
  - FFI `embedded/53ccd6a1-271.jp2`: p50 `0.9986`, p90 ratio `1.0884` (rounds `1.088/0.997/1.210`, `475.124 -> 499.521 ms`)
  - FFI `resources/pixel/jpxdecode_without_colorspace.pdf`: p50 `1.0143`, p90 ratio `1.0693` (rounds `1.136/1.069/1.007`, `0.960 -> 1.004 ms`)
  - FFI `resources/pixel/jpxdecode.pdf`: p50 `1.0189`, p90 ratio `1.0555` (rounds `1.056/1.231/1.007`, `1.007 -> 1.137 ms`)
- **Unchanged OpenJPEG2 p90 > 1.05 (2 rows):** `resources/pixel/jpxdecode_indexed2.pdf` (`1.3822`), `resources/pixel/jpxdecode_indexed.pdf` (`1.0840`).

No merge, release, backport, runtime change, or #469/#470/#474 closure was performed.
