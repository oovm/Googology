//! Public Rust facade for the OpenGoogology notation toolbox.
//!
//! The facade only declares the public namespaces and re-exports the crates
//! that own them. Dispatch, registries, default parameters and mathematical
//! rules live in the implementation crates.

#![deny(missing_docs)]

/// Shared contracts: system identity, budgets, reasoning records and
/// diagnostics.
pub mod types {
    pub use googology_types::*;
}

/// Ordinal notations and their own parsing, normalization, order and
/// fundamental sequences.
pub mod ordinal {
    pub use googology_ordinal::*;
}

/// Rewriting systems and their derivation records.
pub mod rewrite {
    pub use googology_rewrite::*;
}

/// Explicit translations between notations with their declared domains.
pub mod bridge {
    pub use googology_bridge::*;
}

/// Bounded fast-growing and Hardy hierarchy evaluation over concrete terms.
pub mod growth {
    pub use googology_growth::*;
}

/// Projection of terms and derivations into TeX and diagrams.
pub mod presentation {
    pub use googology_presentation::*;
}

/// System dispatch, bridge selection and capability aggregation.
pub mod engine {
    pub use googology_engine::*;
}
