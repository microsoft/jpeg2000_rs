# PR525 exact-source N2 qualification (Base 4098186 vs PR525 bc67321)

## Functional-only checkpoint

Actually completed sources: **Base, PR525**.
Full functional/reference phases still pending for: **none**.
Performance is **pending**; no timing/adoption claim is implied.

All completed sources have the original 2,521 requests (310 images x 8 plus 41
genuinely lenient PDF renders), actual native build/optimization/source-pair
audits, 17 Shim + 6 FFI real targeted tests and ten independent controls.
The Base (`4098186d`) and PR525 (`bc673214`) checkouts are executed fresh.

Source map requested by #490 comment 7278030634:

- Base: `40981861842eef9df13611885e19c2651522da81`
- PR525: `bc67321ad991daa5305b4035ca35088a028341cd`

Original immutable harness: `90dd9f013c35739a7d67de869180b62a08bcea23`.
Native Neoverse-N2, exact original matching LLVM24, O3/native/CGU1/ThinLTO/
final-link O3, default features and 2 GiB data cap are retained. Within every
completed source, C/Rust shim halves match and Shim/FFI core archives are
identical. The original OpenJPEG binary is unchanged.

No decoder, corpus, arithmetic, limits, policy, release/backport, owner
tradeoff, merge or adoption was changed.
