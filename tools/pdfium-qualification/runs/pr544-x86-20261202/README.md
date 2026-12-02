# PR #544: original PDFium gate, native x86_64

- Phase: **complete**.
- Exact base: `3291e49f61b21984c9526de536392aa6d8f0226d`.
- Exact candidate: `30a6f7f468a9ae5665971b7c2dada044cc26ed35`.
- Immutable harness: `90dd9f013c35739a7d67de869180b62a08bcea23`; original consumer and runtime unchanged.
- Original PDFium `68f43efa71ac66ba843ba286bb76d075aa1c49df`; genuinely lenient full-page JPX.
- AMD EPYC 7763, shared x86_64 host, CPU 2 pinned; matching Clang/Rust LLVM24 `e063be79`.
- This is **not** a Neoverse-N2 result or the original N2 toolchain. Native adaptations are published.
- O3/native/ThinLTO/NDEBUG/CGU1/final `--lto-O3`, default features, 2 GiB RLIMIT_DATA.
- **46/46 targeted PDFium tests; 2,521 configurations/source; 0 candidate differences; 7,563/7,563 diagnostic parity; 20/20 independent-reference adjudications preserved.**
- OpenJPEG2 binary unchanged across sources; source-matched C/Rust shim halves and byte-identical Shim/FFI decoder core archives within each source.
- Reference success means unchanged adjudication, not universal C++/Rust/oracle pixel equality. Historical refusals and color/reference limitations remain visible in the outcomes.

- Base: C shim SHA-256 `ee8a7d7ad102a3b32abc143ad8858011a3c32892be19da40db156afbf414e8bc`; core archive SHA-256 `fcb9a47fc5e68840892186c4a4dc5d1f25e390e9e012fe2d0f71050ca6eb3741`.
- PR544: C shim SHA-256 `ee8a7d7ad102a3b32abc143ad8858011a3c32892be19da40db156afbf414e8bc`; core archive SHA-256 `81369126ef701727946051fa8e0dcb8049b203fdcd84dffe4cdf8e84070a44cd`.

## Original paired timing

Three rotating paired rounds, all 65 frozen workloads, seven image/five PDF timed repetitions and three warmups. All 1,170 timed processes retained. Ratios below are median paired p50 ratios; lower is better. Aggregates are unweighted geometric means. Shared-host evidence is descriptive, not isolated causal attribution.

| Cohort | Shim candidate/base | FFI candidate/base | Base Shim/OpenJPEG2 | Candidate Shim/OpenJPEG2 |
|---|---:|---:|---:|---:|
| All 65 (65) | 1.0038x | 0.9984x | 0.9757x | 0.9791x |
| Synthetic (16) | 1.0080x | 0.9982x | 0.9825x | 0.9887x |
| Embedded (6) | 0.9982x | 0.9883x | 0.9509x | 0.9542x |
| PDFs (39) | 1.0027x | 1.0001x | 0.9743x | 0.9760x |
| 256px synthetic (8) | 1.0067x | 0.9985x | 1.0018x | 1.0098x |
| HT controls (8) | 1.0019x | 0.9990x | 1.0031x | 1.0061x |

### Requested workload callouts

| Workload | Shim base ms | Shim candidate ms | Shim candidate/base | Base Shim/OPJ2 | Candidate Shim/OPJ2 |
|---|---:|---:|---:|---:|---:|
| `corpus/fx/action/123.pdf` | 84.135 | 83.629 | 0.9975x | 1.0686x | 1.0707x |
| `embedded/53ccd6a1-271.jp2` | 131.368 | 131.858 | 1.0037x | 0.8331x | 0.8369x |
| `embedded/5e4434bd-257.jp2` | 7.075 | 7.153 | 1.0096x | 0.9604x | 0.9721x |
| `embedded/77e45cf2-264.jp2` | 66.227 | 65.224 | 0.9849x | 1.1175x | 1.0940x |
| `embedded/98cfa38a-280.jp2` | 0.233 | 0.239 | 1.0110x | 1.0554x | 1.0640x |
| `resources/pixel/bug_1469.pdf` | 2.131 | 2.155 | 1.0064x | 1.2262x | 1.2365x |
| `resources/pixel/jpxdecode_indexed.pdf` | 0.597 | 0.585 | 0.9662x | 1.0707x | 0.9950x |
| `resources/pixel/jpxdecode_indexed2.pdf` | 0.561 | 0.564 | 1.0037x | 0.9960x | 1.0108x |
| `resources/pixel/jpxdecode_smask_in_data_2.pdf` | 0.514 | 0.512 | 1.0010x | 0.8326x | 0.8122x |
| `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf` | 0.606 | 0.624 | 1.0204x | 0.8444x | 0.8822x |
| `resources/pixel/jpxdecode_without_bitspercomponent.pdf` | 0.811 | 0.816 | 1.0003x | 0.8380x | 0.8487x |
| `resources/pixel/jpxdecode_without_colorspace.pdf` | 0.808 | 0.812 | 1.0056x | 0.8573x | 0.8489x |
| `resources/pixel/jpxdecode_without_smaskindata.pdf` | 0.600 | 0.604 | 1.0148x | 1.0833x | 1.0795x |

### All adverse Rust p50 rows >1.05x

Count: **0**.

### Unchanged OpenJPEG2 p50 control rows >1.05x

Count: **1**.
- `resources/pixel/jpxdecode_indexed.pdf` openjpeg: **1.0516x**; paired rounds 1.0516x, 1.0688x, 1.0148x.

### All adverse p90 rows >1.05x (including C++ controls)

Count: **3**.
- `synthetic/1024-RGB-smooth-lossy.jp2` shim: **1.0991x**; paired rounds 1.0991x, 0.9900x, 1.1069x.
- `embedded/98cfa38a-280.jp2` shim: **1.0643x**; paired rounds 1.0209x, 1.0643x, 1.1368x.
- `resources/pixel/jpxdecode_indexed.pdf` shim: **1.0749x**; paired rounds 1.0749x, 0.9806x, 1.0912x.

No adverse row is waived or automatically attributed to the PR. The original protocol does not measure mmap/madvise counters, per-case minor faults, or RSS; no such reductions are inferred from elapsed timing. p90 uses only seven/five samples and is not a population-tail estimate.

Separate source-matched adapter regressions pass with ASan/UBSan and process-wide LeakSanitizer (`detect_leaks=1`); no reported owned-plane leaks. These sanitizer binaries are not the timed PDFium consumers.

**No PR merged, no issue closed, and no merge authorization implied.**
