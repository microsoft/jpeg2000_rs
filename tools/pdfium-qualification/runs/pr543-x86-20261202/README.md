# PR #543: original PDFium gate, native x86_64

- Phase: **functional-only**.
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

**Timing pending. This functional-only receipt makes no performance qualification claim.**

Separate source-matched adapter regressions pass with ASan/UBSan and process-wide LeakSanitizer (`detect_leaks=1`); no reported owned-plane leaks. These sanitizer binaries are not the timed PDFium consumers.

**No PR merged, no issue closed, and no merge authorization implied.**
