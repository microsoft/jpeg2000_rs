# PR #545: original PDFium gate, native x86_64

- Phase: **complete**.
- Exact base: `a74784052f8d8f418b4a6d6a8a0a021fb12ae7be`.
- Exact candidate: `cdaaa687b49fc3ba0895f691d2add8a1fd1da326`.
- Immutable harness: `90dd9f013c35739a7d67de869180b62a08bcea23`; original consumer and runtime unchanged.
- Original PDFium `68f43efa71ac66ba843ba286bb76d075aa1c49df`; genuinely lenient full-page JPX.
- AMD EPYC 7763, shared x86_64 host, CPU 2 pinned; matching Clang/Rust LLVM24 `e063be79`.
- This is **not** a Neoverse-N2 result or the original N2 toolchain. Native adaptations are published.
- O3/native/ThinLTO/NDEBUG/CGU1/final `--lto-O3`, default features, 2 GiB RLIMIT_DATA.
- **46/46 targeted PDFium tests; 2,521 configurations/source; 0 candidate differences; 7,563/7,563 diagnostic parity; 20/20 independent-reference adjudications preserved.**
- OpenJPEG2 binary unchanged across sources; source-matched C/Rust shim halves and byte-identical Shim/FFI decoder core archives within each source.
- Reference success means unchanged adjudication, not universal C++/Rust/oracle pixel equality. Historical refusals and color/reference limitations remain visible in the outcomes.

- Base: C shim SHA-256 `ee8a7d7ad102a3b32abc143ad8858011a3c32892be19da40db156afbf414e8bc`; core archive SHA-256 `cdd8b4f6df6731b8ab88f9add6cae21d113cdc370596c8c3cc2975e33f5542b5`.
- PR545: C shim SHA-256 `ee8a7d7ad102a3b32abc143ad8858011a3c32892be19da40db156afbf414e8bc`; core archive SHA-256 `6573f437a3d2473e88cdc82a2646c9757b4ca91124ba12b1f3e3ad3f0362f9e2`.

## Original paired timing

Three rotating paired rounds, all 65 frozen workloads, seven image/five PDF timed repetitions and three warmups. All 1,170 timed processes retained. Ratios below are median paired p50 ratios; lower is better. Aggregates are unweighted geometric means. Shared-host evidence is descriptive, not isolated causal attribution.

| Cohort | Shim candidate/base | FFI candidate/base | Base Shim/OpenJPEG2 | Candidate Shim/OpenJPEG2 |
|---|---:|---:|---:|---:|
| All 65 (65) | 0.9994x | 0.9988x | 0.9353x | 0.9311x |
| Synthetic (16) | 0.9868x | 0.9927x | 0.9173x | 0.9081x |
| Embedded (6) | 0.9732x | 0.9842x | 0.9015x | 0.8767x |
| PDFs (39) | 1.0084x | 1.0037x | 0.9443x | 0.9454x |
| 256px synthetic (8) | 0.9777x | 0.9845x | 0.9344x | 0.9208x |
| HT controls (8) | 1.0472x | 1.0464x | 0.9802x | 0.9884x |

### Requested workload callouts

| Workload | Shim base ms | Shim candidate ms | Shim candidate/base | Base Shim/OPJ2 | Candidate Shim/OPJ2 |
|---|---:|---:|---:|---:|---:|
| `corpus/fx/action/123.pdf` | 81.727 | 82.139 | 1.0050x | 1.0382x | 1.0441x |
| `embedded/53ccd6a1-271.jp2` | 122.655 | 122.150 | 0.9920x | 0.7816x | 0.7737x |
| `embedded/5e4434bd-257.jp2` | 6.573 | 6.552 | 0.9968x | 0.8939x | 0.8985x |
| `embedded/77e45cf2-264.jp2` | 64.191 | 64.786 | 1.0090x | 1.0692x | 1.0891x |
| `embedded/98cfa38a-280.jp2` | 0.223 | 0.187 | 0.8402x | 0.9964x | 0.8331x |
| `resources/pixel/bug_1469.pdf` | 1.836 | 1.888 | 1.0339x | 1.0343x | 1.0710x |
| `resources/pixel/jpxdecode_indexed.pdf` | 0.578 | 0.545 | 0.9321x | 1.0603x | 1.0013x |
| `resources/pixel/jpxdecode_indexed2.pdf` | 0.546 | 0.515 | 0.9678x | 0.9595x | 0.9202x |
| `resources/pixel/jpxdecode_smask_in_data_2.pdf` | 0.516 | 0.523 | 1.0130x | 0.8291x | 0.8368x |
| `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf` | 0.603 | 0.619 | 1.0264x | 0.8585x | 0.8964x |
| `resources/pixel/jpxdecode_without_bitspercomponent.pdf` | 0.807 | 0.802 | 0.9946x | 0.8210x | 0.8329x |
| `resources/pixel/jpxdecode_without_colorspace.pdf` | 0.791 | 0.809 | 1.0213x | 0.8431x | 0.8602x |
| `resources/pixel/jpxdecode_without_smaskindata.pdf` | 0.593 | 0.600 | 1.0108x | 1.0692x | 1.0951x |

The Base standing above is the measured combined Wave-4 `a7478405` standing against OpenJPEG2, not a compounded estimate from individual PRs.

### All adverse Rust p50 rows >1.05x

Count: **3**.
- `wrapped/synthetic-256-RGB-noise-lossy.pdf` shim: **1.0667x**; paired rounds 1.0667x, 0.9862x, 1.3188x.
- `wrapped/ht-1024-L-noise-lossless.pdf` shim: **1.4785x**; paired rounds 1.0721x, 1.8746x, 1.4785x.
- `wrapped/ht-1024-L-noise-lossless.pdf` ffi: **1.4449x**; paired rounds 1.0229x, 4.6723x, 1.4449x.

### Unchanged OpenJPEG2 p50 control rows >1.05x

Count: **0**.

### All adverse p90 rows >1.05x (including C++ controls)

Count: **7**.
- `resources/pixel/jpxdecode_indexed2.pdf` openjpeg: **1.0546x**; paired rounds 0.9877x, 1.0546x, 1.1184x.
- `resources/pixel/jpxdecode_indexed2.pdf` shim: **1.0585x**; paired rounds 0.9861x, 1.0827x, 1.0585x.
- `resources/pixel/jpxdecode_smask_in_data_2.pdf` shim: **1.0647x**; paired rounds 1.1782x, 1.0647x, 0.9990x.
- `resources/pixel/jpxdecode_without_colorspace.pdf` shim: **1.1018x**; paired rounds 1.0275x, 1.1746x, 1.1018x.
- `wrapped/synthetic-256-RGB-noise-lossy.pdf` shim: **1.1206x**; paired rounds 1.1206x, 0.9879x, 1.3598x.
- `wrapped/ht-1024-L-noise-lossless.pdf` shim: **1.5174x**; paired rounds 1.1310x, 3.1323x, 1.5174x.
- `wrapped/ht-1024-L-noise-lossless.pdf` ffi: **1.4385x**; paired rounds 1.0271x, 5.3160x, 1.4385x.

No adverse row is waived or automatically attributed to the PR. The original protocol does not measure mmap/madvise counters, per-case minor faults, or RSS; no such reductions are inferred from elapsed timing. p90 uses only seven/five samples and is not a population-tail estimate.

Separate source-matched adapter regressions pass with ASan/UBSan and process-wide LeakSanitizer (`detect_leaks=1`); no reported owned-plane leaks. These sanitizer binaries are not the timed PDFium consumers.

**No PR merged, no issue closed, and no merge authorization implied.**
