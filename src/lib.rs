#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![doc = include_str!("../README.md")]

#[cfg(all(verus_keep_ghost, not(feature = "verus")))]
compile_error!(
    "Enable the verification feature: cargo verus verify --features verus -- --no-lifetime"
);

#[cfg(all(verus_keep_ghost, feature = "cooperative-deadlines"))]
compile_error!(
    "cooperative-deadlines is a native-only qualification profile; pinned Verus does not verify clock/TLS effects. Verify without this opt-in feature."
);

#[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
mod deadline;
#[cfg(all(feature = "cooperative-deadlines", not(verus_keep_ghost)))]
pub use deadline::with_decode_deadline;

/// Whether this build of the decoder includes native cooperative deadline checkpoints.
///
/// This reflects the decoder's resolved features, including Cargo feature
/// unification. It does not indicate whether a deadline scope is active.
pub const COOPERATIVE_DEADLINES_ENABLED: bool = cfg!(all(
    feature = "cooperative-deadlines",
    not(verus_keep_ghost)
));

#[cfg(all(verus_keep_ghost, feature = "pdf-mq-recovery"))]
compile_error!(
    "pdf-mq-recovery is a native-only qualification profile; pinned Verus does not verify its scoped TLS policy. Verify without this opt-in feature."
);

#[cfg(all(feature = "pdf-mq-recovery", not(verus_keep_ghost)))]
mod pdf_mq;

#[cfg(all(verus_keep_ghost, feature = "best-effort-packet-recovery"))]
compile_error!(
    "best-effort-packet-recovery is a native-only qualification profile; pinned Verus does not verify its scoped TLS policy. Verify without this opt-in feature."
);

#[cfg(all(feature = "best-effort-packet-recovery", not(verus_keep_ghost)))]
mod best_effort_packet;

#[cfg(all(verus_keep_ghost, feature = "incremental-input"))]
compile_error!(
    "incremental-input is a runtime-only qualification profile; buffered framing/replay orchestration is not included in pinned Verus qualification. Verify without this opt-in feature."
);

#[cfg(all(feature = "incremental-input", not(verus_keep_ghost)))]
pub mod incremental;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verifier::verify)]
mod allocation;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
mod error;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
mod limits;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
mod options;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
mod refinement;

#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod codestream;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod color;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod decode;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod image;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod jp2;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod jpip;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod jpx;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod magnitude;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod mq;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod packet;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod recovery;
pub use recovery::{
    RawRecoveredImage, RawRecoveredReconstructedImage, RawRecoveryReport,
    decode_codestream_reconstructed_recover_missing_eoc, decode_codestream_recover_missing_eoc,
};
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod tier1;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
pub mod transform;

#[cfg(verus_keep_ghost)]
#[path = "../specs/mod.rs"]
mod specs;

#[cfg(verus_keep_ghost)]
#[path = "../proofs/mod.rs"]
mod proofs;

pub use color::{
    ColorRecovery, CompatibleColorImage, ConvertedChannel, ConvertedChannelType,
    ConvertedColorSpace, ConvertedImage, convert_jp2_color, convert_jp2_color_compatible,
};
pub use decode::{
    Jp2DimensionInspection, Jp2DimensionRecoveredImage, Jp2DimensionRecoveredReconstructedImage,
    Jp2DimensionRecoveryReport, PdfDecodedImage, PdfReconstructedImage, PdfRecovery,
    PresentTileRecoveredImage, PresentTileRecoveredReconstructedImage, PresentTileRecoveryReport,
    TileTrailerRecoveredImage, TileTrailerRecoveredReconstructedImage, TileTrailerRecoveryReport,
    decode_codestream, decode_codestream_reconstructed,
    decode_codestream_reconstructed_recover_present_tile_selected,
    decode_codestream_reconstructed_recover_trailer_selected,
    decode_codestream_reconstructed_selected, decode_codestream_recover_present_tile_selected,
    decode_codestream_recover_trailer_selected, decode_codestream_selected,
    decode_codestream_selected_compact, decode_jp2, decode_jp2_color, decode_jp2_color_compatible,
    decode_jp2_color_selected, decode_jp2_reconstructed,
    decode_jp2_reconstructed_recover_dimensions,
    decode_jp2_reconstructed_recover_present_tile_selected,
    decode_jp2_reconstructed_recover_trailer_selected, decode_jp2_reconstructed_selected,
    decode_jp2_recover_dimensions, decode_jp2_recover_present_tile_selected,
    decode_jp2_recover_trailer_selected, decode_jp2_selected, decode_jp2_selected_compact,
    decode_jph, decode_jph_color, decode_jph_color_selected, decode_jph_selected,
    decode_jpx_codestream, decode_jpx_codestream_color, decode_jpx_codestream_color_selected,
    decode_jpx_codestream_selected, decode_pdf_compatible, decode_pdf_compatible_compact,
    decode_pdf_reconstructed, inspect_jp2_recover_dimensions, inspect_pdf_compatible,
};
pub use error::{
    DecodeError, IoKind, JpipMappingAmbiguity, MalformedKind, Resource, SelectionError,
    UnsupportedColorConversion,
};
pub use image::{
    ChannelAssociation, ChannelDefinition, ChannelType, CompactComponent, CompactImage,
    DecodedImageOutput, TypedComponent, TypedImage, TypedSamples,
};
pub use jp2::inspect_jph;
pub use jpip::{
    DatabinCache, DatabinClass, DatabinId, DatabinStatus, JpipAutomaticProgressiveDecoder,
    JpipAvailability, JpipAvailabilityReport, JpipByteView, JpipContainerAssembly,
    JpipDatabinRange, JpipEndOfResponse, JpipFragment, JpipHeaderContext, JpipMessage,
    JpipMessageHeader, JpipMessageParser, JpipMissingRange, JpipPacketSelection,
    JpipPrecinctCodestreamPlan, JpipPrecinctCoordinate, JpipPrecinctMap, JpipPrecinctMapping,
    JpipPrecinctPacket, JpipPrecinctPackets, JpipPrecinctTranscode, JpipProgressiveDecoder,
    JpipProgressiveStatus, JpipProgressiveUpdate, JpipResponseSummary, JpipSemanticNeed,
    JpipSemanticNeedKind, JpipTilePartTransition, JpipTilePartTransitionReport,
    ingest_jpip_response, parse_jpip_message,
};
pub use jpx::{
    JpxCompositionInfo, JpxFrameInfo, JpxInspection, JpxInstructionInfo, JpxLayerInfo,
    inspect_jpx_layers, render_jpx_composition, render_jpx_frame, render_jpx_layer,
};
pub use limits::ResourceLimits;
pub use options::{DecodeOptions, DecodeSelection, ImageRegion, TileSelection};

#[cfg_attr(verus_keep_ghost, verifier::verify)]
mod best_effort;
pub use best_effort::{
    decode_best_effort, decode_best_effort_compact, decode_best_effort_reconstructed,
    inspect_best_effort,
};
#[cfg_attr(verus_keep_ghost, verifier::verify)]
mod pdf_framing_repair;
#[cfg_attr(verus_keep_ghost, verifier::verify)]
mod pdf_tile_count;
