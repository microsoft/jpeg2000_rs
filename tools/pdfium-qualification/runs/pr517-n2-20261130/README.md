# PR517 exact-source N2 qualification (Base 0f0c5ca vs PR517 6ff9a17)

## Functional-only checkpoint

Actually completed sources: **Base, PR517**.
Full functional/reference phases still pending for: **none**.
Performance is **pending**; no timing/adoption claim is implied.

All completed sources have the original 2,521 requests (310 images x 8 plus 41
genuinely lenient PDF renders), actual native build/optimization/source-pair
audits, 17 Shim + 6 FFI real targeted tests and ten independent controls.
The Base (`0f0c5cad`) and PR517 (`6ff9a174`) checkouts are executed fresh.

Source map requested by #490 comment 7278030634:

- Base: `0f0c5ca6b0e6aae8c047d467f647fe029334617e`
- PR517: `6ff9a17f09b74c6b545237cc90512bc3153a920f`

Original immutable harness: `90dd9f013c35739a7d67de869180b62a08bcea23`.
Native Neoverse-N2, exact original matching LLVM24, O3/native/CGU1/ThinLTO/
final-link O3, default features and 2 GiB data cap are retained. Within every
completed source, C/Rust shim halves match and Shim/FFI core archives are
identical. The original OpenJPEG binary is unchanged.

No decoder, corpus, arithmetic, limits, policy, release/backport, owner
tradeoff, merge or adoption was changed.
