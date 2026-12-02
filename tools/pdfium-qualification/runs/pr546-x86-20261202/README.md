# PR #546: original PDFium gate, native x86_64

- Phase: **complete**.
- Exact base: `3291e49f61b21984c9526de536392aa6d8f0226d`.
- Exact candidate: `1543fef99a9a06e228ca2a75a99f9e53e06e42b3`.
- Immutable harness: `90dd9f013c35739a7d67de869180b62a08bcea23`; original consumer and runtime unchanged.
- Original PDFium `68f43efa71ac66ba843ba286bb76d075aa1c49df`; genuinely lenient full-page JPX.
- AMD EPYC 7763, shared x86_64 host, CPU 2 pinned; matching Clang/Rust LLVM24 `e063be79`.
- This is **not** a Neoverse-N2 result or the original N2 toolchain. Native adaptations are published.
- O3/native/ThinLTO/NDEBUG/CGU1/final `--lto-O3`, default features, 2 GiB RLIMIT_DATA.
- **46/46 targeted PDFium tests; 2,521 configurations/source; 0 candidate differences; 7,563/7,563 diagnostic parity; 20/20 independent-reference adjudications preserved.**
- OpenJPEG2 binary unchanged across sources; source-matched C/Rust shim halves and byte-identical Shim/FFI decoder core archives within each source.
- Reference success means unchanged adjudication, not universal C++/Rust/oracle pixel equality. Historical refusals and color/reference limitations remain visible in the outcomes.

- Base: C shim SHA-256 `ee8a7d7ad102a3b32abc143ad8858011a3c32892be19da40db156afbf414e8bc`; core archive SHA-256 `fcb9a47fc5e68840892186c4a4dc5d1f25e390e9e012fe2d0f71050ca6eb3741`.
- PR546: C shim SHA-256 `ee8a7d7ad102a3b32abc143ad8858011a3c32892be19da40db156afbf414e8bc`; core archive SHA-256 `35a3fdddec9f6bdb9a39db07565f60832b73893f275b39d3ed051642c015243f`.

## Original paired timing

Three rotating paired rounds, all 65 frozen workloads, seven image/five PDF timed repetitions and three warmups. All 1,170 timed processes retained. Ratios below are median paired p50 ratios; lower is better. Aggregates are unweighted geometric means. Shared-host evidence is descriptive, not isolated causal attribution.

| Cohort | Shim candidate/base | FFI candidate/base | Base Shim/OpenJPEG2 | Candidate Shim/OpenJPEG2 |
|---|---:|---:|---:|---:|
| All 65 (65) | 0.9643x | 0.9784x | 0.9765x | 0.9396x |
| Synthetic (16) | 0.9823x | 0.9969x | 0.9848x | 0.9647x |
| Embedded (6) | 0.9364x | 0.9771x | 0.9502x | 0.8930x |
| PDFs (39) | 0.9607x | 0.9707x | 0.9745x | 0.9324x |
| 256px synthetic (8) | 0.9689x | 0.9862x | 1.0018x | 0.9673x |
| HT controls (8) | 0.9806x | 0.9885x | 1.0036x | 0.9864x |

### Requested workload callouts

| Workload | Shim base ms | Shim candidate ms | Shim candidate/base | Base Shim/OPJ2 | Candidate Shim/OPJ2 |
|---|---:|---:|---:|---:|---:|
| `corpus/fx/action/123.pdf` | 84.084 | 78.088 | 0.9350x | 1.0744x | 0.9969x |
| `embedded/53ccd6a1-271.jp2` | 131.436 | 129.660 | 0.9842x | 0.8310x | 0.8344x |
| `embedded/5e4434bd-257.jp2` | 7.113 | 7.016 | 0.9926x | 0.9609x | 0.9532x |
| `embedded/77e45cf2-264.jp2` | 66.451 | 64.779 | 0.9371x | 1.1203x | 1.0308x |
| `embedded/98cfa38a-280.jp2` | 0.232 | 0.207 | 0.8993x | 1.0529x | 0.9485x |
| `resources/pixel/bug_1469.pdf` | 2.125 | 2.044 | 0.9627x | 1.2173x | 1.1781x |
| `resources/pixel/jpxdecode_indexed.pdf` | 0.579 | 0.550 | 0.9513x | 1.0499x | 0.9962x |
| `resources/pixel/jpxdecode_indexed2.pdf` | 0.544 | 0.528 | 0.9786x | 0.9949x | 0.9635x |
| `resources/pixel/jpxdecode_smask_in_data_2.pdf` | 0.528 | 0.424 | 0.8204x | 0.8432x | 0.6613x |
| `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf` | 0.630 | 0.497 | 0.7996x | 0.8823x | 0.7064x |
| `resources/pixel/jpxdecode_without_bitspercomponent.pdf` | 0.808 | 0.693 | 0.8585x | 0.8451x | 0.7168x |
| `resources/pixel/jpxdecode_without_colorspace.pdf` | 0.792 | 0.677 | 0.8559x | 0.8334x | 0.7117x |
| `resources/pixel/jpxdecode_without_smaskindata.pdf` | 0.604 | 0.494 | 0.8057x | 1.1028x | 0.8776x |

### All adverse Rust p50 rows >1.05x

Count: **1**.
- `synthetic/1024-RGB-smooth-lossless.jp2` ffi: **1.0659x**; paired rounds 0.9916x, 1.0659x, 1.2470x.

### Unchanged OpenJPEG2 p50 control rows >1.05x

Count: **0**.

### All adverse p90 rows >1.05x (including C++ controls)

Count: **5**.
- `synthetic/1024-RGB-noise-lossy.jp2` openjpeg: **1.2382x**; paired rounds 0.9897x, 8.0657x, 1.2382x.
- `synthetic/1024-RGB-noise-lossy.jp2` ffi: **1.0960x**; paired rounds 1.0103x, 2.4039x, 1.0960x.
- `synthetic/1024-RGB-smooth-lossless.jp2` ffi: **1.0699x**; paired rounds 0.9591x, 1.4755x, 1.0699x.
- `embedded/8ac3ec64-255.jp2` shim: **1.2923x**; paired rounds 1.2923x, 1.0227x, 1.3382x.
- `resources/pixel/jpxdecode_smask_in_data_2.pdf` shim: **1.1336x**; paired rounds 0.8577x, 1.2711x, 1.1336x.

No adverse row is waived or automatically attributed to the PR. The original protocol does not measure mmap/madvise counters, per-case minor faults, or RSS; no such reductions are inferred from elapsed timing. p90 uses only seven/five samples and is not a population-tail estimate.

Separate source-matched adapter regressions pass with ASan/UBSan and process-wide LeakSanitizer (`detect_leaks=1`); no reported owned-plane leaks. These sanitizer binaries are not the timed PDFium consumers.

**No PR merged, no issue closed, and no merge authorization implied.**
