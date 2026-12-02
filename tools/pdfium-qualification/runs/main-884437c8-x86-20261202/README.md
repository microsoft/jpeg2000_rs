# Final Combined Wave-4 + Wave-5 Checkpoint: `main` `884437c8` vs `a7478405` (original PDFium gate, native x86_64)

- Phase: **complete**.
- Exact Base (Wave-4 combined `main`): `a74784052f8d8f418b4a6d6a8a0a021fb12ae7be`.
- Exact Candidate (Wave-4 + Wave-5 combined `main`, `Main8844`): `884437c8ad276e21d5d611d04a74810fc884fbb4`.
- Immutable harness: `90dd9f013c35739a7d67de869180b62a08bcea23`; original consumer and runtime unchanged.
- Original PDFium `68f43efa71ac66ba843ba286bb76d075aa1c49df`; genuinely lenient full-page JPX (`pdf_eval_jpx_lenient=true`), PartitionAlloc malloc interposition verified on all 5 builds.
- AMD EPYC 7763, shared x86_64 host, CPU 2 pinned; matching Clang/Rust LLVM24 `e063be79`.
- This is **not** a Neoverse-N2/ARM64 result or the original N2 toolchain. Native adaptations are published.
- O3/native/ThinLTO/NDEBUG/CGU1/final `--lto-O3`, default features, 2 GiB RLIMIT_DATA.
- **46/46 targeted PDFium tests; 2,521 configurations/source; 0 candidate differences; 7,563/7,563 diagnostic parity; 20/20 independent-reference adjudications preserved.**
- OpenJPEG2 binary unchanged across sources and all Wave-5 runs; source-matched C/Rust shim halves and byte-identical Shim/FFI decoder core archives within each source.
- Reference success means unchanged adjudication, not universal C++/Rust/oracle pixel equality. Historical refusals and color/reference limitations remain visible in the outcomes.

- Base: C shim SHA-256 `ee8a7d7ad102a3b32abc143ad8858011a3c32892be19da40db156afbf414e8bc`; core archive SHA-256 `cdd8b4f6df6731b8ab88f9add6cae21d113cdc370596c8c3cc2975e33f5542b5`; OpenJPEG2 control SHA-256 `c8282b633558e96ea693dee3d19df7646a060786a88316a34b8f1b083c0398a8`.
- Main8844: C shim SHA-256 `9923c7c711311e69879c515164b9f03ab6635c393ce2517926fa07d4a8c59454`; core archive SHA-256 `61f2d8aee33c0b2a856b1a2887a06fa44bbb083069779eadd99c882aaf2255d5`; OpenJPEG2 control SHA-256 `c8282b633558e96ea693dee3d19df7646a060786a88316a34b8f1b083c0398a8`.

## Final Combined Standing vs C++ OpenJPEG2 (All 65 Frozen Workloads)

Three rotating paired rounds, all 65 frozen workloads, seven image/five PDF timed repetitions and three warmups. All 1,170 timed processes retained. Ratios are median paired p50 ratios; lower is better. Aggregates are unweighted geometric means. Shared-host evidence is descriptive, not isolated causal attribution.

- **All-65 OpenJPEG C Shim vs Base (`884437c8` / `a7478405`):** **0.9506x** (`-4.94%`)
- **All-65 Direct FFI vs Base (`884437c8` / `a7478405`):** **0.9662x** (`-3.38%`)
- **Base (`a7478405`, Wave-4 combined) Shim vs C++ OpenJPEG2:** **0.9356x** | **`44/65`** `<= 1.00x` | **`60/65`** `<= 1.05x` | worst: `synthetic/256-L-noise-lossy.jp2` at **1.1059x** (rounds 1.1286x, 1.1059x, 1.1059x)
- **Candidate (`884437c8`, Wave-4 + Wave-5 combined) Shim vs C++ OpenJPEG2:** **0.8917x** | **`54/65`** `<= 1.00x` | **`65/65`** `<= 1.05x` | worst: `synthetic/256-RGB-noise-lossy.jp2` at **1.0424x** (rounds 1.0382x, 1.0424x, 1.0453x)

| Cohort | Shim candidate/base | FFI candidate/base | Base Shim/OpenJPEG2 | Candidate Shim/OpenJPEG2 |
|---|---:|---:|---:|---:|
| All 65 (65) | 0.9506x | 0.9662x | 0.9356x | 0.8917x |
| Synthetic (16) | 0.9676x | 0.9795x | 0.9207x | 0.8965x |
| Embedded (6) | 0.8994x | 0.9551x | 0.9098x | 0.8099x |
| PDFs (39) | 0.9500x | 0.9604x | 0.9423x | 0.8971x |
| 256px synthetic (8) | 0.9494x | 0.9674x | 0.9373x | 0.8932x |
| All 8 HT workloads (8) | 0.9774x | 0.9897x | 0.9784x | 0.9636x |

### Requested Workload Callouts

| Workload | Shim base ms | Shim cand ms | Shim cand/base | FFI cand/base | Base Shim/OPJ2 | Cand Shim/OPJ2 |
|---|---:|---:|---:|---:|---:|---:|
| `corpus/fx/action/123.pdf` | 80.927 | 75.411 | 0.9337x | 0.9645x | 1.0395x | 0.9696x |
| `embedded/77e45cf2-264.jp2` | 63.606 | 57.146 | 0.8984x | 0.9489x | 1.0777x | 0.9657x |
| `embedded/98cfa38a-280.jp2` | 0.224 | 0.159 | 0.7185x | 0.8228x | 1.0048x | 0.7175x |
| `resources/pixel/bug_1469.pdf` | 1.833 | 1.779 | 0.9756x | 0.9285x | 1.0439x | 1.0245x |
| `resources/pixel/jpxdecode_indexed.pdf` | 0.563 | 0.513 | 0.9084x | 0.9361x | 1.0039x | 0.8858x |
| `resources/pixel/jpxdecode_indexed2.pdf` | 0.544 | 0.485 | 0.8919x | 0.9650x | 0.9991x | 0.8716x |
| `resources/pixel/jpxdecode_smask_in_data_2.pdf` | 0.513 | 0.428 | 0.8416x | 0.8175x | 0.7732x | 0.6723x |
| `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf` | 0.614 | 0.487 | 0.7930x | 0.8501x | 0.8776x | 0.6944x |
| `resources/pixel/jpxdecode_without_bitspercomponent.pdf` | 0.806 | 0.683 | 0.8389x | 0.8863x | 0.8210x | 0.7129x |
| `resources/pixel/jpxdecode_without_colorspace.pdf` | 0.795 | 0.665 | 0.8356x | 0.8964x | 0.8274x | 0.6949x |
| `resources/pixel/jpxdecode_without_smaskindata.pdf` | 0.594 | 0.473 | 0.7953x | 0.8353x | 1.0777x | 0.8620x |

### All 8 HT Workloads (Including `wrapped/ht-1024-L-noise-lossless.pdf` Re-verification)

| HT Workload | Shim base ms | Shim cand ms | Shim cand/base (rounds) | FFI cand/base | Base Shim/OPJ2 | Cand Shim/OPJ2 |
|---|---:|---:|---|---:|---:|---:|
| `ht/1024-L-noise-lossless.j2k` | 14.714 | 14.961 | **1.0168x** (1.0168x, 1.0389x, 1.0015x) | 0.9998x | 1.0057x | 1.0256x |
| `ht/1024-RGB-noise-lossless.j2k` | 44.417 | 44.755 | **1.0076x** (1.0035x, 1.0112x, 1.0076x) | 0.9945x | 1.0198x | 1.0253x |
| `ht/256-L-smooth-lossless.j2k` | 0.431 | 0.379 | **0.8745x** (0.8666x, 0.9037x, 0.8745x) | 0.9705x | 0.8647x | 0.7869x |
| `ht/256-RGB-noise-lossless.j2k` | 2.839 | 2.791 | **0.9835x** (0.9804x, 0.9860x, 0.9835x) | 0.9820x | 0.9991x | 0.9846x |
| `wrapped/ht-1024-L-noise-lossless.pdf` | 25.779 | 25.680 | **0.9962x** (0.9962x, 0.9950x, 1.0092x) | 1.0025x | 0.9929x | 0.9959x |
| `wrapped/ht-1024-RGB-noise-lossless.pdf` | 60.294 | 60.687 | **1.0060x** (1.0069x, 1.0004x, 1.0060x) | 0.9992x | 1.0165x | 1.0174x |
| `wrapped/ht-256-L-smooth-lossless.pdf` | 1.084 | 1.039 | **0.9582x** (0.9764x, 0.9582x, 0.9504x) | 0.9796x | 0.9224x | 0.8965x |
| `wrapped/ht-256-RGB-noise-lossless.pdf` | 3.873 | 3.808 | **0.9846x** (0.9832x, 0.9973x, 0.9846x) | 0.9903x | 1.0181x | 1.0041x |

Per-round `wrapped/ht-1024-L-noise-lossless.pdf` timings (ms):
- Base: R1: OPJ2 25.963, Shim 25.779, FFI 44.057; R2: OPJ2 25.796, Shim 25.781, FFI 44.005; R3: OPJ2 26.469, Shim 25.584, FFI 44.195
- Main8844: R1: OPJ2 25.872, Shim 25.680, FFI 44.143; R2: OPJ2 25.677, Shim 25.653, FFI 44.117; R3: OPJ2 25.925, Shim 25.819, FFI 44.505

### Workloads `> 1.05x` OpenJPEG2 on Candidate (`884437c8`): **0/65**

- None (`65/65 <= 1.05x` OpenJPEG2).

### All adverse Rust p50 rows >1.05x (Candidate / Base)

Count: **0**.

### Unchanged OpenJPEG2 p50 control rows >1.05x

Count: **0**.

### All adverse p90 rows >1.05x (including C++ controls)

Count: **2**.
- `synthetic/1024-RGB-noise-lossless.jp2` ffi: **1.0922x**; paired rounds 0.9946x, 1.0922x, 1.2192x.
- `resources/pixel/bug_1469.pdf` ffi: **1.0653x**; paired rounds 1.0669x, 1.0653x, 1.0569x.

No adverse row is waived or automatically attributed to the checkpoint. The original protocol does not measure mmap/madvise counters, per-case minor faults, or RSS; no such reductions are inferred from elapsed timing. p90 uses only seven/five samples and is not a population-tail estimate.

Separate source-matched adapter regressions pass with ASan/UBSan and process-wide LeakSanitizer (`detect_leaks=1`); 28/28 cases passed with no reported owned-plane leaks. These sanitizer binaries are not the timed PDFium consumers.

**Checkpoint qualification only; no merges or issue state changes performed.**
