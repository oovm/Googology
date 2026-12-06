//! Registered notation systems and their declared capabilities.
//!
//! Each system owns its representation, normalization and fundamental-sequence
//! rules. The dispatcher only routes to these modules; there is no shared term
//! AST.

pub mod bms;
pub mod bocf;
pub mod cnf;
pub mod goodstein;
pub mod hydra;
pub mod mocf;
pub mod nat;
pub mod pss;
pub mod veblen;

use serde::Serialize;

use crate::reasoning::{RuleReference, reference};

/// Identifier of a notation system.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SystemId {
    /// Non-negative finite integers.
    Nat,
    /// Cantor normal form below epsilon-zero.
    Cnf,
    /// BM4 arrays restricted to height one.
    Bms,
    /// Binary Veblen normal form below the small Veblen ordinal.
    Veblen,
    /// Buchholz ψ_ν normal forms with ν ≤ ω.
    Bocf,
    /// Madore ψ normal forms below `ε_{Ω+1}`.
    Mocf,
    /// Kirby–Paris hydras below epsilon-zero.
    Hydra,
    /// Goodstein hereditary base representations below epsilon-zero.
    Goodstein,
    /// Reduced two-row pair sequences (PSS).
    Pss,
}

impl SystemId {
    /// Parses a canonical or documented alias.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "nat" | "nat-int" | "integer" => Some(SystemId::Nat),
            "cnf" | "cantor" | "epsilon0" => Some(SystemId::Cnf),
            "bms" | "bm4" | "bm4-h1" | "prss" => Some(SystemId::Bms),
            "veblen" | "phi" | "veblen-normal-form" | "vnf" => Some(SystemId::Veblen),
            "bocf" | "buchholz" | "buchholz-psi" | "psi" => Some(SystemId::Bocf),
            "mocf" | "madore" | "madore-psi" => Some(SystemId::Mocf),
            "hydra" | "kirby-paris" | "kp-hydra" => Some(SystemId::Hydra),
            "goodstein" | "hereditary" | "hereditary-base" => Some(SystemId::Goodstein),
            "pss" | "pair-sequence" | "pair-sequences" | "pss2" => Some(SystemId::Pss),
            _ => None,
        }
    }

    /// Canonical id.
    pub const fn as_str(self) -> &'static str {
        match self {
            SystemId::Nat => "nat",
            SystemId::Cnf => "cnf",
            SystemId::Bms => "bms",
            SystemId::Veblen => "veblen",
            SystemId::Bocf => "bocf",
            SystemId::Mocf => "mocf",
            SystemId::Hydra => "hydra",
            SystemId::Goodstein => "goodstein",
            SystemId::Pss => "pss",
        }
    }

    /// Implemented rule version of the system.
    pub const fn version(self) -> &'static str {
        "1"
    }

    /// Declared subdomain.
    pub const fn domain(self) -> &'static str {
        match self {
            SystemId::Nat => "non-negative finite integers written in decimal",
            SystemId::Cnf => "Cantor normal form below epsilon-zero",
            SystemId::Bms => {
                "BM4 height-one standard forms (Primitive Sequence subdomain: 0-prefixed, adjacent step at most +1)"
            }
            SystemId::Veblen => "binary Veblen normal form below the small Veblen ordinal",
            SystemId::Bocf => "Buchholz ψ_ν normal forms with ν ≤ ω and arguments closed under α ∈ C_ν(α)",
            SystemId::Mocf => "Madore ψ normal forms: non-increasing sums of ω^β, Ω, finite Ω^n and ψ(β) with β ∈ C(β)",
            SystemId::Hydra => "Kirby–Paris hydras: finite ordered rooted trees written with parentheses, below epsilon-zero",
            SystemId::Goodstein => {
                "Goodstein hereditary base representations g[b](E) below epsilon-zero, with every coefficient of E below b"
            }
            SystemId::Pss => {
                "reduced pair sequences (RTPS): two-row columns satisfying conditions (A) and (B) of the cited PSS formalization"
            }
        }
    }

    /// Native comparison kind of the system.
    pub const fn native_kind(self) -> ComparisonKind {
        match self {
            SystemId::Nat => ComparisonKind::FiniteSize,
            SystemId::Cnf
            | SystemId::Bms
            | SystemId::Veblen
            | SystemId::Bocf
            | SystemId::Mocf
            | SystemId::Hydra
            | SystemId::Goodstein => ComparisonKind::OrdinalOrder,
            SystemId::Pss => ComparisonKind::NotationOrder,
        }
    }

    /// Whether the system has an exact ordinal-value rule in this build.
    pub const fn ordinal_value(self) -> &'static str {
        match self {
            SystemId::Nat
            | SystemId::Cnf
            | SystemId::Veblen
            | SystemId::Bocf
            | SystemId::Mocf
            | SystemId::Hydra
            | SystemId::Goodstein => "exact",
            SystemId::Bms | SystemId::Pss => "unavailable",
        }
    }

    /// Rule ids owned by the system.
    pub fn rules(self) -> Vec<RuleReference> {
        let ids: &[&str] = match self {
            SystemId::Nat => &["nat/decimal@1", "nat/size-order@1", "nat/finite-ordinal@1", "nat/normalize@1"],
            SystemId::Cnf => {
                &["cnf/syntax@1", "cnf/order@1", "cnf/fundamental-sequence@1", "cnf/ordinal-value@1", "cnf/normalize@1"]
            }
            SystemId::Bms => &["bms/syntax@1", "bms/order@1", "bms/fundamental-sequence@1", "bms/normalize@1"],
            SystemId::Veblen => &[
                "veblen/syntax@1",
                "veblen/order@1",
                "veblen/fundamental-sequence@1",
                "veblen/ordinal-value@1",
                "veblen/normalize@1",
            ],
            SystemId::Bocf => {
                &["bocf/syntax@1", "bocf/order@1", "bocf/fundamental-sequence@2", "bocf/ordinal-value@1", "bocf/normalize@1"]
            }
            SystemId::Mocf => {
                &["mocf/syntax@1", "mocf/order@1", "mocf/fundamental-sequence@1", "mocf/ordinal-value@1", "mocf/normalize@1"]
            }
            SystemId::Hydra => &[
                "hydra/syntax@1",
                "hydra/order@1",
                "hydra/fundamental-sequence@1",
                "hydra/ordinal-value@1",
                "hydra/normalize@1",
                "hydra/step@1",
            ],
            SystemId::Goodstein => &[
                "goodstein/syntax@1",
                "goodstein/order@1",
                "goodstein/ordinal-value@1",
                "goodstein/normalize@1",
                "goodstein/step@1",
            ],
            SystemId::Pss => &["pss/syntax@1", "pss/order@1", "pss/fundamental-sequence@1", "pss/normalize@1"],
        };
        ids.iter().map(|id| reference(id)).collect()
    }
}

/// The three comparison kinds the product keeps separate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComparisonKind {
    /// Size of a finite integer.
    FiniteSize,
    /// Order of ordinal terms.
    OrdinalOrder,
    /// Strength of a function-growth assignment.
    GrowthStrength,
    /// Order of the written notation, without an ordinal interpretation.
    NotationOrder,
}

impl ComparisonKind {
    /// Parses a documented spelling.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().replace('_', "-").as_str() {
            "finite-size" | "size" => Some(ComparisonKind::FiniteSize),
            "ordinal-order" | "ordinal" => Some(ComparisonKind::OrdinalOrder),
            "growth-strength" | "growth" => Some(ComparisonKind::GrowthStrength),
            "notation-order" | "notation" | "lexicographic" => Some(ComparisonKind::NotationOrder),
            _ => None,
        }
    }

    /// Canonical spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            ComparisonKind::FiniteSize => "finite-size",
            ComparisonKind::OrdinalOrder => "ordinal-order",
            ComparisonKind::GrowthStrength => "growth-strength",
            ComparisonKind::NotationOrder => "notation-order",
        }
    }
}

/// Capability declaration of one system.
#[derive(Debug, Clone, Serialize)]
pub struct SystemInfo {
    /// Canonical id.
    pub id: &'static str,
    /// Rule version.
    pub version: &'static str,
    /// Declared domain.
    pub domain: &'static str,
    /// Comparison kinds the system can decide alone.
    pub comparison_kinds: Vec<&'static str>,
    /// Operations implemented for the system.
    pub operations: Vec<&'static str>,
    /// Whether fundamental sequences are implemented.
    pub fundamental_sequence: bool,
    /// Ordinal-value support: `exact` or `unavailable`.
    pub ordinal_value: &'static str,
    /// Rules owned by the system.
    pub rules: Vec<RuleReference>,
}

/// Capability matrix of this build.
pub fn systems() -> Vec<SystemInfo> {
    vec![
        SystemInfo {
            id: "nat",
            version: SystemId::Nat.version(),
            domain: SystemId::Nat.domain(),
            comparison_kinds: vec![ComparisonKind::FiniteSize.as_str()],
            operations: vec!["cmp", "rank", "conv"],
            fundamental_sequence: false,
            ordinal_value: SystemId::Nat.ordinal_value(),
            rules: SystemId::Nat.rules(),
        },
        SystemInfo {
            id: "cnf",
            version: SystemId::Cnf.version(),
            domain: SystemId::Cnf.domain(),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: SystemId::Cnf.ordinal_value(),
            rules: SystemId::Cnf.rules(),
        },
        SystemInfo {
            id: "bms",
            version: SystemId::Bms.version(),
            domain: SystemId::Bms.domain(),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: SystemId::Bms.ordinal_value(),
            rules: SystemId::Bms.rules(),
        },
        SystemInfo {
            id: "veblen",
            version: SystemId::Veblen.version(),
            domain: SystemId::Veblen.domain(),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: SystemId::Veblen.ordinal_value(),
            rules: SystemId::Veblen.rules(),
        },
        SystemInfo {
            id: "bocf",
            version: SystemId::Bocf.version(),
            domain: SystemId::Bocf.domain(),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs"],
            fundamental_sequence: true,
            ordinal_value: SystemId::Bocf.ordinal_value(),
            rules: SystemId::Bocf.rules(),
        },
        SystemInfo {
            id: "mocf",
            version: SystemId::Mocf.version(),
            domain: SystemId::Mocf.domain(),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs"],
            fundamental_sequence: true,
            ordinal_value: SystemId::Mocf.ordinal_value(),
            rules: SystemId::Mocf.rules(),
        },
        SystemInfo {
            id: "hydra",
            version: SystemId::Hydra.version(),
            domain: SystemId::Hydra.domain(),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "step", "conv"],
            fundamental_sequence: true,
            ordinal_value: SystemId::Hydra.ordinal_value(),
            rules: SystemId::Hydra.rules(),
        },
        SystemInfo {
            id: "goodstein",
            version: SystemId::Goodstein.version(),
            domain: SystemId::Goodstein.domain(),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "step", "conv"],
            fundamental_sequence: false,
            ordinal_value: SystemId::Goodstein.ordinal_value(),
            rules: SystemId::Goodstein.rules(),
        },
        SystemInfo {
            id: "pss",
            version: SystemId::Pss.version(),
            domain: SystemId::Pss.domain(),
            comparison_kinds: vec![ComparisonKind::NotationOrder.as_str()],
            operations: vec!["cmp", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: SystemId::Pss.ordinal_value(),
            rules: SystemId::Pss.rules(),
        },
    ]
}
