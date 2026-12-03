# Supported decoder profiles

This document describes implementation scope, not certification. JPEG 2000 is
the ISO/IEC 15444 and corresponding ITU-T T.8xx standards family. It is not a
single RFC, and this library does not implement every part of that family.

## Build and runtime profiles

| Profile | Selection | Qualification boundary |
|---|---|---|
| Default decoder | Default features; pinned verifier adds `verus` | Existing expressed contracts with Verus lifetime analysis enabled (`workflow_flags: []`), five documented Rust-only adapters; source-function coverage remains not measured |
| Cooperative deadlines | Opt-in `cooperative-deadlines` | Real caller-selected clock/TLS scopes and named checkpoints, native/MSRV tests and finite latency observations; not included in pinned Verus qualification |
| Initial empty MQ compatibility | Opt-in `pdf-mq-recovery`, common PDF decode APIs only | Narrow real-MQ virtual-fill policy, actual recovery count, native scope/restoration/replay tests; not pinned Verus qualification or a normative legality decision |
| Buffered incremental raw/JP2 input | Opt-in `incremental-input` | Explicit EOF, bounded source/sparse assembly, typed/centered strict packet snapshots and ordinary final decode; buffered replay, not saved entropy state or pinned Verus qualification |
| Combined proof/deadline profile | `verus_keep_ghost` with `cooperative-deadlines` | Explicitly rejected, not a successful receipt with clock behavior silently omitted |
| Combined proof/MQ-recovery profile | `verus_keep_ghost` with `pdf-mq-recovery` | Explicitly rejected; native scoped policy is not silently omitted from a proof claim |
| Combined proof/incremental profile | `verus_keep_ghost` with `incremental-input` | Explicitly rejected; native framing/replay orchestration is not silently omitted from a proof claim |

`COOPERATIVE_DEADLINES_ENABLED` is available in every supported decoder build.
It reports whether cooperative checkpoints were compiled in, including via
dependency feature unification; it does not report an active deadline scope.

Enabling deadlines without installing an active scope retains ordinary decoder
results. The feature supplies no arbitrary global timeout or cross-thread token.
See [the API](src/deadline.rs) and [observations](validation/VALIDATION.md#cooperative-deadline-profile).
Uninstrumented/native/host intervals remain limitations; checkpoint counts are
not a hard wall-clock bound.

## Conformance claim and evidence matrix

The scope below freezes the implementation families being qualified; it does
not declare them conformant. The selected editions are listed at the end of
this document. Resource and numeric policies, deliberate exclusions and
unqualified combinations below remain part of the scope. A failed comparison
must not be hidden by silently narrowing the claim or changing a tolerance.

Keep four evidence levels separate:

1. **Implemented:** a real supported execution path exists.
2. **Independently qualified:** the stated finite profile passed an independent
   expected-result or decoder comparison.
3. **Normatively reviewed:** independent review established correspondence to
   an authorized exact edition and frozen requirements.
4. **Officially tested:** the applicable, rights-cleared conformance selection
   passed with independently established expected outcomes.

No family currently has completed levels 3 or 4. Successful Verus checks apply
to the expressed contracts, not to an independently frozen translation of the
standard. The [technical reference inventory](validation/normative-coverage.json)
maps named implementation/model/contract/proof/test entries; it is not an
exhaustive standards-clause or source-function-coverage measurement.

Ordinary JP2 full/selected typed and colour decoding displays the first
codestream, ignoring later codestream contents while retaining all-box framing
and resource limits. Explicit `jp2::parse_and_inspect` still inspects every
codestream. JPX selection/count and JPH singleton policies are unchanged.
The pinned Glymur 0.13.8 first-display comparison preserves its warning about
ignored later codestreams; it does not certify full container conformance.

| Qualification family | Actual entry and inventory examples | Existing independent evidence | Remaining claim boundary |
|---|---|---|---|
| Part 1 raw headers, tile state and JP2 input | [Parser](src/codestream/layout.rs), [public raw APIs](src/decode/api.rs); `part1-complete-native-codestream-reader`, `part1-complete-native-raw-coding-style` | Generated framing/error tests and selected reference-coded inputs | Whole raw header/inherited-tile-to-layout result and public composition |
| Part 1 legacy entropy and packets | [Tier-1](src/tier1.rs), [packets](src/packet.rs); `part1-complete-legacy-tier1` | Selected MQ/RAW, style, ROI, layer and selection profiles | Independent rule correspondence and unqualified combinations |
| Part 1 transforms and typed output | [Transforms](src/transform.rs), [typed output](src/image.rs); `part1-reversible-five-three`, `part1-irreversible-numerical-model` | Exact selected reversible comparisons; explicit engineering lossy budgets | Full implemented precision/component range and prescribed conformance tolerances |
| Part 2 extensions, color and JPX | [Component transforms](src/image/mct.rs), [JPX rendering](src/jpx/render.rs); `part2-jpx-general-layer-rendering`, `part2-jpx-composition-rendering` | Selected raw numeric properties, native-plane and independent rational composition expectations | Actual source-to-normalization/frame joins, native JPX oracle gaps and edition reconciliation |
| Part 9 non-network JPIP | [Messages and reconstruction](src/jpip.rs); `part9-codestream-reconstruction`, `part9-progressive-updates` | Selected framing, fragment, reconstruction and progressive relations | Exact selected-edition correspondence and applicable official cases |
| Part 15 HTJ2K and mixed routing | [HT cleanup](src/tier1/ht_cleanup.rs), [retained contributions](src/packet/contributions.rs); `part15-complete-actual-cleanup-plane`, `part15-mixed-routing` | Selected pinned scalar OpenJPH and mixed-route comparisons | Broader precision/component/profile combinations and independent normative review |

These are entry points, not substitutes for the complete per-family profiles
and limitations below. In particular, ICC execution, additional Part 2
progression orders, arbitrary native JPX semantics and every combination of
the implemented 1..38-bit range are not qualified by the current comparisons.
Encoding and network/application services are not decoder conformance claims.

The remaining work is tracked under
[#132](https://github.com/microsoft/jpeg2000_rs/issues/132):
[#186](https://github.com/microsoft/jpeg2000_rs/issues/186) for this scope/matrix,
[#187](https://github.com/microsoft/jpeg2000_rs/issues/187) for independent
model correspondence, [#188](https://github.com/microsoft/jpeg2000_rs/issues/188)
for official vectors, [#189](https://github.com/microsoft/jpeg2000_rs/issues/189)
for verification assurance and
[#190](https://github.com/microsoft/jpeg2000_rs/issues/190) for resource/fuzz
qualification. Actual proof dependencies remain
[#133](https://github.com/microsoft/jpeg2000_rs/issues/133) ->
[#134](https://github.com/microsoft/jpeg2000_rs/issues/134) ->
[#131](https://github.com/microsoft/jpeg2000_rs/issues/131) ->
[#130](https://github.com/microsoft/jpeg2000_rs/issues/130).
None of these engineering trackers clears the document-use decisions in
[#149](https://github.com/microsoft/jpeg2000_rs/issues/149).

## Inputs and outputs

| Interface | Behavior |
|---|---|
| Raw codestream | Typed component decoding, strict full centered reconstruction output, and metadata inspection |
| JP2 | Container validation, typed component output, palette/channel mapping, and explicit color conversion |
| JPH | Branding/capability inspection and legacy/HT/mixed component decoding |
| JPX | Explicit indexed codestream, layer, composition, and frame APIs; no implicit first-codestream selection |
| JPIP | Binary messages, sparse databins, range/completeness status, reconstructed decoder inputs, and progressive updates |

Output retains component precision and signedness, image origins, subsampling,
and channel association metadata. Component sample output and converted color
output are distinct interfaces.
`decode_codestream_reconstructed` additionally exposes the existing centered
`i64` planes and fraction bits before output rounding, level shift and clipping.
It shares full reconstruction with typed decoding and rejects every NLT
declaration explicitly, including identity declarations and tile overrides,
after propagating actual parser/reconstruction errors. Calling `typed` on its
accepted output reproduces ordinary typed codestream decoding with the same
limits. This strict entry supplies no container mapping, color, selection or
recovery output. Its explicit
`decode_codestream_reconstructed_recover_missing_eoc` counterpart supports only
the same bounded raw sole-tile-part EOC repair as
`decode_codestream_recover_missing_eoc`. It returns centered reconstruction
planes and fraction bits with genuine origins and the same original/effective
length, preflight and copy report. Admission requires either an open-ended
part or a positively sized, count-one final part whose declared boundary is
exactly EOF; ordinary validation still checks data.
Both use one strict decode, without retries;
NLT and genuine reconstruction errors remain errors. No additional recovery or
color policy is added; strict JP2 container and tile/region/resolution
selection counterparts (`decode_jp2_reconstructed`,
`decode_codestream_reconstructed_selected`,
`decode_jp2_reconstructed_selected`) are provided separately.
Selected color conversion preserves the full-image sampling phase at the
requested native DWT resolution, including regions starting between component
samples. It may decode bounded left/top context from neighboring tiles before
cropping the converted output; resource limits include that context. Component
selection continues to return the requested native component grids.
Tile-local nonlinear point transforms are applied on those native grids:
discarded DWT levels reduce tile-component bounds before output clipping,
including selected raw codestream, JP2 and JPX decoding. Tile and cropped
requests retain the transform of each contributing source tile.
The retained-assertion engineering profile preserves NLT header scope:
tile-specific, tile-default, main-specific, then main-default. Local defaults
do not erase local specifics or the inherited fallback descriptors.
LUT transforms normalize the complete unsigned source rank by `(2^B)-1`,
including both endpoints; signed source samples retain their half-range offset.
This retained-assertion behavior does not assert agreement with conflicting
public scalar-normalization implementations.
CRG words remain raw component-separation fractions. Color sampling applies
that physical phase, while selected decoding retains the required predecessor
on the unchanged SIZ coded grid, including at exact physical alignments.
Empty half-open resolution axes have zero code-block and precinct cells,
including nonaligned endpoints. Fully clipped empty subbands produce no
execution; empty resolutions do not introduce phantom precinct databin IDs.
JPIP VBAS fields accept value-equivalent leading-zero groups within the
existing ten-byte and unsigned 64-bit bounds. Physical header lengths and
field terminators are retained; overflow and truncated fields remain errors.
Container parsing requires one initial signature and file-type prefix.
Later top-level repetitions are malformed, including after a codestream;
unknown opaque payloads are not scanned for embedded prefix bytes.
CDEF metadata distinguishes physical channel indices from colour associations.
Raw record parsing bounds the physical index, retains colour-index metadata
independently, and preserves repeated descriptions and the whole-image and
unassociated sentinels. Colour interpretation is a separate consumer step.
Once a header colour specification is selected, later COLR boxes retain
framing, resource accounting and common-prefix validation but do not replace
the selection or trigger irrelevant colour/ICC interpretation. Associated
headers apply the same rule after their first provided colour override.

## Coding features

The implementation contains:

- Multiple tiles, components, tile parts, and quality layers.
- Signed/unsigned components with nominal precision from 1 to 38 bits.
- LRCP, RLCP, RPCL, PCRL, and CPRL progression and POC windows.
- Precincts, inclusion/zero-bitplane tag trees, coding-pass and segment lengths.
- Main/tile COD, COC, QCD, QCC, and RGN state and precedence.
  Main-header QCD may precede COD; its quantization parameters are validated
  once the coding style is available, matching tile-header handling.
  Ordinary COD/COC precinct axes must be nonzero above resolution zero.
  Resolution-zero zero exponents remain supported; explicit Part 2
  decomposition selectors retain their separate deferred admission.
- PLM/PLT packet lengths, PPM/PPT packed headers, SOP/EPH, and TLM checks.
  The retained-assertion engineering profile uses one-byte PLM group counts
  and allows groups to continue across PLM markers at complete packet-length
  codewords. An unfinished final group is rejected at its originating marker.
  PLM and PLT may coexist only when their complete packet lists agree.
  When SOP use is enabled, individual packets may omit SOP. Present markers
  retain their length and caller-specific sequence validation; inline and
  packed-header accounting follows the bytes actually present.
  Packet headers ending in FF consume the required stuffed byte before EPH
  and body accounting, with byte limits and stuffing errors checked first.
- The five Part 1 progression orders and POC sequencing, not additional Part 2
  progression-order extensions.
  Correctly framed trailing whole-packet prefixes are accepted after at least
  one complete physical packet. Remaining coordinates must still cover the
  declared grid; packet-length and packed-header metadata remain checked.
  Mid-header/body damage, missing outer framing and unclaimed trailers are
  not repaired by this admission.
- Legacy MQ and raw-bypass Tier-1 passes, coding-style routing, and Maxshift undo.
- HT cleanup, significance propagation, magnitude refinement, placeholder and
  replacement pass sets, and mixed legacy/HT routing.
  The qualified private packed-primary baseline applies only to the single-component,
  single-part, zero-DWT, one-origin-zero-precinct HT-only subset described in
  [PROOFS.md](PROOFS.md#private-one-shot-ht-primary-storage). ROI-coded inputs,
  public/JPIP coefficient owners and other layouts retain wide storage.
  Existing cooperative-deadline builds use the wide path; this does not add a
  format-support claim.
  The separate standard-DWT private-owner extension carries actual
  resolution/subband/precinct geometry through the same ownership family.
  It retains the single-part, implicit-precinct, origin-zero
  structural restrictions and the compiled cooperative fallback. It
  requires complete effective main/component coding-style equality: a
  redundant COC is equivalent to an ignored COM when their complete resolved
  inputs are equal, while genuine effective overrides retain the wide path.
  Historical zero-DWT qualification does not qualify the extension, which is
  not an adoption or performance claim; see
  [PROOFS.md](PROOFS.md#standard-dwt-private-owner-extension).
  The current multi-component continuation uses the same private coefficient
  family and existing standard RCT/ICT finalization, with real component-plan
  collection and suffix preservation. Effective mixed styles, custom transforms
  and compiled cooperative-deadline builds retain the wide path. This continuation
  has separately revision-bound source/archive/native qualification requirements;
  historical single-component results are not inherited.
  The isolated shared-fused reconstruction correction uses the existing real
  preflight for both wide and private readers, retaining actual generic staging
  when that preflight refuses. It does not change format admission or turn the
  earlier multi-component performance regressions into an adoption claim.
  Its source-prepared wide-reader correction statically selects borrowed
  coefficient rows for ordinary wide planes and private row readers for private
  HT storage. Both use the same fused arithmetic and real staging fallback.
  Fresh source/archive/native/layout and whole-cohort performance gates are
  required; neither the preceding qualification nor its unretained performance
  results qualify this correction.
- Reversible 5/3 and fixed-point irreversible 9/7 synthesis.
  Odd-origin high-only singleton operators use arithmetic half in the
  retained-assertion engineering profile. Actual encoded singleton-tile
  controls compare the compressed stream's reference decoder output, not
  the original lossy input or pre-fix native output. Raw primitive units
  are not asserted identical across independent codecs.
- Part 2 MCT/MCC/MCO transforms and segmented records; directional/general
  decomposition and kernel metadata via DFS/ADS/ATK; CRG, NLT, and CBD handling.
  Reversible decorrelation uses `N*(N+1)` integer coefficients for sequential
  single-component updates, power-of-two scales, a possibly signed final scale,
  floor-based half-biased predictions, and offsets after all stages complete.
  Irreversible decorrelation retains its `N*N` matrix path. The 2021-source
  interpretation and its limits are described in [PROOFS.md](PROOFS.md#reversible-integer-decorrelation-engineering-profile).
  ATK half-filter taps retain absolute low/high band phase on odd-origin axes.
  Its Q32 arithmetic preserves exact signed unit scaling and rounds nearest
  with ties away from zero, subject to checked range and shift limits.

Every feature is subject to resource, geometry, numeric-range, and profile
validation. A list of implemented code paths is not an independent proof that
every normative requirement of their standard editions is represented.
The independent generated legacy numerical suite covers selected signed
1/2/4/7/8/9/12/16/17/24-bit monochrome profiles and unsigned
1/2/4/7/8/12/16/20/24-bit profiles. Selected signed/unsigned 25-bit cases are
qualified only at zero DWT decomposition, including tiled, layered and JP2
variants. Its RGB cases remain unsigned 8/16-bit. This evidence does not qualify the
entire implemented 1..38-bit range. See [validation](validation/VALIDATION.md)
for exact cases, metadata checks, reference-roundtrip guards and limitations.
The legacy RGB16 cases explicitly check enabled/disabled component transforms
with exact reversible output, plus enabled-transform irreversible output with
maximum error 8 and per-component RMSE 2.0. The latter budget is applied to both
the original/reference prequalification and reference/subject comparison.
Independent fixtures also check selected component-wide Maxshift upshifts and
binary-complement NLT type 3 on finite IEEE binary32 bit patterns, including
negative zero. The latter checks exact integer bit representations, not a
floating-point image API or arbitrary 32-bit pixel/color conformance.
Selected live HT RGB16 profiles also qualify enabled/disabled component
transforms, sparse/multi-code-block images, tiled nonzero origins and JPH,
with exact lossless planes and explicit engineering budgets for irreversible
output. These do not qualify every higher-precision multicomponent profile.
Additional full-range HT monochrome profiles cover signed/unsigned
25/26/28/31-bit integers at exactly two DWT decomposition levels, with exact
original/reference and reference/subject equality. Their canonical PGX originals
are transported as little-endian native RAW samples to the pinned scalar
OpenJPH tools; source, encoder input, codestream and tool hashes are recorded.
The runner validates actual SIZ geometry, component count, precision, signedness
and sampling, and COD decomposition, wavelet and explicitly requested component
transform settings before numerical comparison.

These additions came from a finite 44-candidate precision/component
qualification matrix, including zero/two-level DWT, 25/26/28/31-bit full-range
monochrome, selected higher-precision RGB and fixed irreversible budgets.
Thirteen candidates qualified, including two existing 25-bit zero-DWT legacy
controls; eleven add regression coverage. The other 31 remain unqualified
reference paths, not subject defects, passing cases or skipped qualification
tests. In particular, legacy 25-bit DWT and higher full-range precision,
HT zero-DWT at these precisions, and selected RGB17/RGB24 paths remain outside
this independent evidence. No thresholds were relaxed to admit them.
This is not completion of broader precision/component qualification: those
reference gaps remain open, and local measurements do not replace exact-candidate
three-OS evidence or the remaining integration/publication gates.

Broader selected-profile qualification retains fourteen additional qualified
profiles from a predeclared twenty-candidate matrix: component-wide Maxshift
on 20-bit grayscale and independently coded RGB16, a fixed-budget irreversible
gray16 Maxshift case, tiled/layered RGB16 with all legacy coding-style flags,
independent native-resolution sRGB/sYCC expectations,
gray/global-alpha straight and premultiplied containers/composition, and
nonzero mixed legacy/HT tiles in raw/JPH. Full/region/tile/native-resolution
checks use independently decoded native planes, never subject full-image
output as expected pixels. Color normalization and source-over expectations
use wide rational arithmetic without calling the decoder's color/composition
implementation. Exactness and fixed engineering budgets are detailed in
[validation](validation/VALIDATION.md).

The selected 47x35 RGB16, origin (3,5), 16x16-tile, three-layer
`-r 8,3,1 -M 63 -mct 1` legacy profile now requires exact independent
original/reference/subject output and full/region/tile/native-resolution
selections. This does **not** qualify every combination of coding styles,
quality layers and tiles. Selected signed12 Maxshift/layers and RGB8
irreversible layer candidates fail original/reference
budgets, and two selected three-layer prefixes are degenerate. They are not
passing or skipped qualification tests. Independent native JPX frame rendering
and ICC execution remain unavailable/excluded; selected rational composition
fixtures do not qualify arbitrary native container semantics.

## Containers, color, and JPIP

JP2 supports component bit depths, palette mappings, channel definitions,
resolution metadata, and ICC profile retention. Color execution is pinned to
enumerated values 16 (sRGB), 17 (grayscale), and 18 (sYCC), including signed,
subsampled, and origin-aware channels and alpha handling.
Palette boxes admit 1 through 1,024 entries and retain up to 255 columns;
an out-of-domain entry count is rejected before descriptor/table interpretation.

JPH component APIs retain typed planes when `colr` is absent and IHDR declares
`UnkC=1`. `ColorMethod::Unspecified` represents that absence explicitly; it is
not an enumerated colour value or an invented `colr` box. Its precedence and
approximation placeholders are zero and its ICC profile is absent. Colour-channel
claims without specified colour are rejected. Explicit colour conversion reports
`UnsupportedColorConversion::UnspecifiedColorSpace` rather than inferring RGB or
grayscale. JP2/JPX and `UnkC=0` retain their required-colour checks.

Enumerated e-sRGB (20), registered by JPEG 2000 Part 2 through PIMA 7667:2001,
converts three unsigned, uniformly 10-, 12- or 16-bit RGB components to sRGB16
using PIMA's default RGB gamut clipping. Fractional codes are retained until
half-up 16-bit output quantization. Existing channel ordering, sampling,
registration, limits and fallible output allocation apply; e-sRGB alpha
associations are explicitly unsupported. Native component values are unchanged.
Strict JP2 color APIs require a recognized JPX declaration for this extended
enumeration, checked at the display-profile stage; JPX-only files use the JPX
color APIs. Eight-bit e-sRGB is not a PIMA encoding and remains rejected.

The additive `convert_jp2_color_compatible` and `decode_jp2_color_compatible`
APIs explicitly opt into OpenJPEG-compatible RGB passthrough for three
full-resolution, unregistered, unsigned eight-bit EnumCS20 planes. The result
contains the image and the observable
`recovery.assumed_srgb_for_8bit_esrgb` flag. This is a declared interpretation,
not PIMA conversion or a conformance claim; other inputs use strict conversion.
The decode convenience API reuses native JP2 decoding and then reparses metadata;
both passes enforce the supplied stage-local limits and propagate errors.
No global leniency setting or existing output-enum variant is changed.
See the [normative classification and exact regressions](validation/esrgb-classification.md).

JPX exposes codestream/header association, layer registration, channel
association, opacity, composition instructions, timing, and indexed frame
rendering. Rendering is bounded and deterministic; it does not provide a
wall-clock animation player or interpret arbitrary application metadata.
Single-layer output retains its straight/premultiplied color samples and the
corresponding alpha flag, consistent with color conversion. Composition/frame
output is straight alpha, with transparent composed pixels represented as
transparent black. Selected global-alpha RGBA profiles are checked against
an exact rational source-over oracle; this is not colorimetric certification.

JPIP supports checked binary message headers and VBAS fields, out-of-order
fragments, duplicate/overlap consistency, final-length/completeness queries,
metadata placeholders, precinct mapping, packet reconstruction, and
transactional progressive decode. Availability and missing-range results
distinguish incomplete data from successful reconstruction.

Semantic data-bin classes are 0, 1, 2, 4, 5, 6 and 8. Raw class IDs 3 and 7
remain parseable, including their auxiliary fields and header history, but are
reported as `Unassigned` and rejected by cache insertion. Only classes 0/1
and 4/5 share data-bin identity.
Metadata class 8 is target-wide: CSn is retained in parsed headers and getters
but does not partition metadata cache identity. Other classes remain
codestream-scoped. This engineering behavior follows the user-approved retained
Sarah assertions; independent selected-edition correspondence remains separate.

Equivalent metadata replacement retains its declared equivalent box type and
short/extended header together with its payload. When original contents are
selected first, their original header remains authoritative. This does not
change metadata-bin scope, codestream-placeholder or NCS admission policies.

An inherited Class or CSn with no previous data-message value defaults
independently to zero. Header-context getters still report `None` until a
complete data message commits history; errors and EOR do not commit it.
A persistent parser retains its history, but each response ingestion starts
fresh even when its cache already contains databins.

For retained SOT headers, a nonzero `Psot` must cover the complete retained
header. An undersized declaration returns `InvalidTilePart` at the tile-part
start; it is not an unknown-length transition. The final zero-`Psot` form and
header-only bins without an SOT retain their unknown-length representation.
Complete SOT-free tile-header bins may omit SOD. Automatic reconstruction
normalizes either form to one final SOD; absent or incomplete bins are still
unavailable, and bytes following SOD remain invalid.

Explicit `JpipPrecinctCodestreamPlan` transcodes are restricted to a single
tile-part with LRCP progression, inline packet headers, and no POC, PLT, or PPT
in the reconstructed input. Both the main and effective tile coding styles
must use LRCP, including tile COD overrides. The plans require already-reframed
headers; original packet-length declarations must not be copied into a shortened
quality prefix. Automatic reconstruction performs its own header normalization.

### Retained-assertion engineering requirements

The user-approved Sarah acceptance profile additionally requires:

- A nonempty JPX codestream-header sequence has one header per codestream.
- Association boxes contain at least two immediate children.
- Explicit compositing-layer registration is present in every layer or none.
- A nonpersistent, zero-life instruction has no rendering action; layer
  assignment and reuse scheduling remain accounted.
- Single-stream placeholders may carry an optional NCS word, consumed without
  changing their stream count of one. Multistream NCS remains required/nonzero.

These are intentional engineering behavior changes. Retained assertions,
contrary public-reference observations and independent selected-edition
correspondence remain separate; this profile does not assert standards closure.

## OpenJPEG tolerance dispositions

Issue [#456](https://github.com/microsoft/jpeg2000_rs/issues/456) tracks thirteen
specific public inputs, not an instruction to accept every damaged stream.
Controls are the immutable
[Hayro stream corpus](https://github.com/LaurenzV/hayro/tree/e7ada1354dff4041cdeed3d8ba56fe01b6186132/hayro-jpeg2000/tests/streams)
at `e7ada1354dff4041cdeed3d8ba56fe01b6186132`. The individual dispositions below
apply to ordinary decoding and the common PDF facade under the same limits.
They do not redefine all OpenJPEG-only outcomes as decoder defects.

Two controls are admitted ordinarily, without a recovery flag:

- `packets_poc_clamped_values.j2k`: COD defines four layers, three components
  and six resolutions. POC declares layer end 200, resolution end 33 and encoded
  component end zero (256). Those endpoints are within the marker syntax.
  The progression volume intersects the actual grid; it does not add imaginary
  packets. Both ordinary and PDF output match the complete independent
  `main_rgb.png` raster, 128x96 RGB. Invalid syntax, ineffective/redundant
  declarations and incomplete full-image accounting remain rejected.
- `jp2_duplicate_ihdr.jp2`: the leading `ihdr` remains authoritative. Later
  bounded instances are ignored, including their payload interpretation;
  their framing, box counts and work are still validated. The supplied duplicate
  does not change the complete 128x96 RGB output. A malformed leading header,
  missing colour metadata or truncated later box remains an error. This is
  not a JPX associated-header override change.

The other eleven controls retain intentional refusals:

| Input | Individual basis / policy | Ordinary and PDF result |
|---|---|---|
| `jp2_box_longer_than_file.jp2` | `jp2c` at 77 declares 22,870 bytes but only 22,767 remain. T.800 I.4 box framing is retained; no guessed codestream-box length. | `InvalidBoxLength` at 77 during inspection |
| `jp2_trailing_box_longer_than_file.jp2` | The trailing box at 22,844 declares 218,785,134 bytes with only 12 available. Unknown contents can be ignored, not their framing or limits. | `InvalidBoxLength` at 22,844 during inspection |
| `palette_cmap_outside_jp2h.jp2` | The palette is inside `jp2h`, but its `cmap` is outside at 859. I.5.3.4/5 require the corresponding mapping inside the header; no relocation or inferred mapping. | `MissingRequiredStructure` at 40 during inspection |
| `tile_parts_bytes_after_eoc.j2k` | One zero byte follows EOC at 7,587. It is neither codestream data nor the separately bounded PDF CR/LF embedding suffix. No arbitrary trailing-byte discard. | `TrailingData` at 7,589 during inspection |
| `tile_parts_truncated_end.j2k` | SOT at 119 declares an end at 7,687, beyond actual EOF 7,587. This is not only a missing EOC at a validated final boundary. No arbitrary `Psot` rewrite. | `InvalidTilePart` at 119 during inspection |
| `tile_parts_truncated_in_packet_body.j2k` | The fourth tile at 6,736 declares end 8,279; EOF is 8,179 inside its declared data. No invented entropy bytes or complete-image result. | `InvalidTilePart` at 6,736 during inspection |
| `tile_parts_truncated_layers.j2k` | Four layers are declared; SOT at 119 ends at 7,803 but EOF is 1,236. No arbitrary shortened-layer interpretation or complete-image result. | `InvalidTilePart` at 119 during inspection |
| `errors_too_few_exponents.j2k` | COD declares 31 decomposition levels but no-quantization QCD supplies 16 entries instead of 94. A.6.4's shape remains checked; its excess-entry/truncated-subband note does not supply missing exponents. | `InvalidMarkerLength` at 59 during inspection |
| `code_blocks_missing_bitplanes_exceed.j2k` | The second tile QCD changes the available magnitude planes, while packet tag-tree information exceeds that allowance. B.10.5 and E.2 relate missing planes to available planes. No invented negative-plane schedule or reused empty-MQ policy. | Header inspection succeeds; decode returns `InvalidPacketHeader`, relative offset 1 |
| `mct_one_component_ignored.j2k` | MCT flag 1 selects components 0, 1 and 2 (Table A.17 / G.2), but SIZ declares one component. No silent transform disablement. | Header inspection succeeds; decode returns `InvalidTransform` at 0 |
| `palette_out_of_range_indices.jp2` | The palette has 200 rows. The unchanged index codestream decodes values up to 238, including 729 values outside the table. No table-entry guessing or clamp to row 199. | Header inspection succeeds; decode returns `ContainerCodestreamMismatch` at 0 |

The palette disposition is an explicit bounded output-interpretation policy,
not a claim that I.5.3.4/5 specifies out-of-range index clamping or that its
box syntax alone is malformed. No applicable clamping requirement was located
in the acquired text. Likewise, complete packet-prefix recovery and correctly
framed missing-EOC recovery remain separate supported operations; these three
truncations do not reopen their completed scope.

None of the eleven dispositions returns pixels or pretends to reproduce a full
original image. Any future partial-quality recovery needs a defined input/
effect/report boundary, independent partial-quality controls and unchanged
resource/refusal behavior before admission. The existing input, work, storage
and error-order checks remain; no limit is renewed on an arbitrary retry.
See the [proof boundaries](PROOFS.md#poc-endpoint-intersection-and-authoritative-jp2-image-header)
and [acquired-edition disclosure](REFERENCES.md). This is not certification
against the newer selected normative editions.

## Selection

Selected APIs accept a tile index or a unique rectangular tile set, an absolute
image-reference-grid region, and a native resolution reduction. They validate
component origins/subsampling and skip unnecessary tiles or high-resolution
bodies before Tier-1. Packet framing that must be parsed is still accounted
as input/work.

## Deliberate exclusions

- Encoding.
- JPEG 2000 parts other than the selected decoder families below.
- Network transport, HTTP client/server behavior, TLS, authentication, request
  scheduling, and JPIP cache-model signaling syntax.
- An ICC color-management engine. Profiles are retained without execution.
- Implicit execution of unknown enumerated color spaces or external
  profile-number registry values.
- Arbitrary semantic interpretation of XML, UUID, and application metadata.
- Saved entropy-decoder streaming state and internal parallelism. Opt-in
  buffered/replay input is described in the [API guide](README.md#opt-in-incremental-rawjp2-input-bufferedreplay);
  partial previews require one inline tile/part without length/packed-header
  tables and representable snapshot framing. Final exact-input decoding keeps
  the ordinary selected decoder's supported profiles and restrictions.

Unsupported capabilities remain typed errors. Reserved fields, contradictory
signaling, and malformed structures are not accepted as supported extensions.

## Selected standards and traceability limits

| Part | Reference edition | Scope |
|---|---|---|
| 1 | ISO/IEC 15444-1:2024 / ITU-T T.800 (2024-07) | Core codestream and JP2 |
| 2 | ISO/IEC 15444-2:2023 / ITU-T T.801 (2023-08) | Codestream extensions and JPX |
| 4 | ISO/IEC 15444-4:2024 / ITU-T T.803 (2024-02) | Conformance validation target |
| 9 | ISO/IEC 15444-9:2026 / ITU-T T.808 (2026-06 catalog record) | Selected non-network JPIP behavior |
| 15 | ISO/IEC 15444-15:2019 / ITU-T T.814 (2019-06) | HTJ2K |

Part 2 implementation references include the separately acquired T.801
06/2021 text. That source is not a byte-for-byte record of the selected
08/2023 consolidation; reconciling edition differences remains a traceability
requirement. Confirm the final Part 9 publication record before claiming
edition-level conformance.

Official Part 4 assets are not bundled. Passing unit tests, generated fixtures,
or Verus does not establish official conformance. Fixed-point numerical models
need independently measured tolerances for lossy output.

See [references](REFERENCES.md), [proof boundaries](PROOFS.md), and
[validation instructions](validation/VALIDATION.md).
