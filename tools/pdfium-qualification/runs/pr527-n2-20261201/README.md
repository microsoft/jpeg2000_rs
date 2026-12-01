# Neoverse-N2 / LLVM24 PDFium Qualification Run — PR #527 (`pr527-n2-20261201`)

- **Base (`main`):** `8451c5d291dda7873c99f5d93998265a8490bfb6`
- **Candidate (`PR527`):** `9a115a1ad39935e960a22f6f2208659fcd5ec174`
- **Immutable Harness:** `90dd9f013c35739a7d67de869180b62a08bcea23`
- **Phase:** `functional-only`
- **Note:** Each source builds against its own revision's `adapters/openjpeg-capi/shim.c` (`#518`), while unmodified PDFium Direct FFI (`rust_jpx_ffi.rs`) serves as an additional bit-exact/non-regression control.
