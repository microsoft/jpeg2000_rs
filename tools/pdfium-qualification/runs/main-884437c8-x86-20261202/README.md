# Final Combined Wave-4 + Wave-5 Checkpoint: `main` `884437c8` vs `a7478405` (original PDFium gate, native x86_64)

- Phase: **functional-only**.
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

**Timing pending. This functional-only receipt makes no performance qualification claim.**

Separate source-matched adapter regressions pass with ASan/UBSan and process-wide LeakSanitizer (`detect_leaks=1`); 28/28 cases passed with no reported owned-plane leaks. These sanitizer binaries are not the timed PDFium consumers.

**Checkpoint qualification only; no merges or issue state changes performed.**
