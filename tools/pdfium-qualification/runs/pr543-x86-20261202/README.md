# PR #543: original PDFium gate, native x86_64

- Phase: **complete**.
- Exact base: `a74784052f8d8f418b4a6d6a8a0a021fb12ae7be`.
- Exact candidate: `651771fdd0fcf7815685540b005100816e665e8b`.
- Immutable harness: `90dd9f013c35739a7d67de869180b62a08bcea23`; original consumer and runtime unchanged.
- Original PDFium `68f43efa71ac66ba843ba286bb76d075aa1c49df`; genuinely lenient full-page JPX.
- AMD EPYC 7763, shared x86_64 host, CPU 2 pinned; matching Clang/Rust LLVM24 `e063be79`.
- This is **not** a Neoverse-N2 result or the original N2 toolchain. Native adaptations are published.
- O3/native/ThinLTO/NDEBUG/CGU1/final `--lto-O3`, default features, 2 GiB RLIMIT_DATA.
- **46/46 targeted PDFium tests; 2,521 configurations/source; 0 candidate differences; 7,563/7,563 diagnostic parity; 20/20 independent-reference adjudications preserved.**
- OpenJPEG2 binary unchanged across sources; source-matched C/Rust shim halves and byte-identical Shim/FFI decoder core archives within each source.
- Reference success means unchanged adjudication, not universal C++/Rust/oracle pixel equality. Historical refusals and color/reference limitations remain visible in the outcomes.

- Base: C shim SHA-256 `ee8a7d7ad102a3b32abc143ad8858011a3c32892be19da40db156afbf414e8bc`; core archive SHA-256 `cdd8b4f6df6731b8ab88f9add6cae21d113cdc370596c8c3cc2975e33f5542b5`.
- PR543: C shim SHA-256 `9923c7c711311e69879c515164b9f03ab6635c393ce2517926fa07d4a8c59454`; core archive SHA-256 `0fcbf48db3942805030c865c9d5ffdd34c975fa29bd5bafade85c3006fcd19ae`.

## Original paired timing

Three rotating paired rounds, all 65 frozen workloads, seven image/five PDF timed repetitions and three warmups. All 1,170 timed processes retained. Ratios below are median paired p50 ratios; lower is better. Aggregates are unweighted geometric means. Shared-host evidence is descriptive, not isolated causal attribution.

| Cohort | Shim candidate/base | FFI candidate/base | Base Shim/OpenJPEG2 | Candidate Shim/OpenJPEG2 |
|---|---:|---:|---:|---:|
| All 65 (65) | 1.0008x | 0.9990x | 0.9375x | 0.9369x |
| Synthetic (16) | 0.9954x | 0.9971x | 0.9216x | 0.9178x |
| Embedded (6) | 1.0143x | 0.9959x | 0.9058x | 0.9131x |
| PDFs (39) | 1.0018x | 0.9999x | 0.9454x | 0.9456x |
| 256px synthetic (8) | 0.9921x | 0.9959x | 0.9413x | 0.9349x |
| HT controls (8) | 0.9979x | 1.0024x | 0.9776x | 0.9755x |

### Requested workload callouts

| Workload | Shim base ms | Shim candidate ms | Shim candidate/base | Base Shim/OPJ2 | Candidate Shim/OPJ2 |
|---|---:|---:|---:|---:|---:|
| `corpus/fx/action/123.pdf` | 81.662 | 82.252 | 1.0039x | 1.0400x | 1.0455x |
| `embedded/53ccd6a1-271.jp2` | 121.156 | 120.919 | 0.9962x | 0.7702x | 0.7779x |
| `embedded/5e4434bd-257.jp2` | 6.559 | 6.533 | 0.9974x | 0.8938x | 0.8916x |
| `embedded/77e45cf2-264.jp2` | 63.469 | 63.879 | 1.0065x | 1.0708x | 1.0813x |
| `embedded/98cfa38a-280.jp2` | 0.221 | 0.227 | 1.0418x | 0.9948x | 1.0089x |
| `resources/pixel/bug_1469.pdf` | 1.857 | 1.905 | 1.0258x | 1.0741x | 1.0770x |
| `resources/pixel/jpxdecode_indexed.pdf` | 0.562 | 0.566 | 1.0203x | 1.0271x | 1.0219x |
| `resources/pixel/jpxdecode_indexed2.pdf` | 0.538 | 0.537 | 0.9798x | 0.9867x | 0.9737x |
| `resources/pixel/jpxdecode_smask_in_data_2.pdf` | 0.524 | 0.507 | 0.9584x | 0.8468x | 0.8268x |
| `resources/pixel/jpxdecode_with_mismatch_colorspace.pdf` | 0.602 | 0.599 | 0.9991x | 0.8497x | 0.8575x |
| `resources/pixel/jpxdecode_without_bitspercomponent.pdf` | 0.803 | 0.783 | 0.9734x | 0.8446x | 0.8103x |
| `resources/pixel/jpxdecode_without_colorspace.pdf` | 0.791 | 0.800 | 1.0159x | 0.8421x | 0.8552x |
| `resources/pixel/jpxdecode_without_smaskindata.pdf` | 0.593 | 0.593 | 1.0000x | 1.0381x | 1.0776x |

### All adverse Rust p50 rows >1.05x

Count: **0**.

### Unchanged OpenJPEG2 p50 control rows >1.05x

Count: **0**.

### All adverse p90 rows >1.05x (including C++ controls)

Count: **3**.
- `embedded/98cfa38a-280.jp2` shim: **1.0852x**; paired rounds 0.9549x, 1.0852x, 1.3226x.
- `resources/pixel/bug_1469.pdf` openjpeg: **1.0511x**; paired rounds 0.9982x, 1.3447x, 1.0511x.
- `resources/pixel/jpxdecode_indexed.pdf` shim: **1.0515x**; paired rounds 0.9632x, 1.1397x, 1.0515x.

No adverse row is waived or automatically attributed to the PR. The original protocol does not measure mmap/madvise counters, per-case minor faults, or RSS; no such reductions are inferred from elapsed timing. p90 uses only seven/five samples and is not a population-tail estimate.

Separate source-matched adapter regressions pass with ASan/UBSan and process-wide LeakSanitizer (`detect_leaks=1`); no reported owned-plane leaks. These sanitizer binaries are not the timed PDFium consumers.

**No PR merged, no issue closed, and no merge authorization implied.**
