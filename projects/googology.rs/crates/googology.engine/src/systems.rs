//! Capability registration for the executable systems.

use googology_types::{
    reasoning::RuleReference,
    system::{ComparisonKind, SystemId, SystemInfo},
};

use crate::rules::reference;

/// Version of a registered ruleset.
pub const fn version(system: SystemId) -> &'static str {
    match system {
        SystemId::Nat => googology_ordinal::nat::VERSION,
        SystemId::Cnf => googology_ordinal::cnf::VERSION,
        SystemId::Bms => googology_rewrite::bms::VERSION,
        SystemId::Veblen => googology_ordinal::veblen::VERSION,
        SystemId::Bocf => googology_ordinal::bocf::VERSION,
        SystemId::Mocf => googology_ordinal::mocf::VERSION,
        SystemId::Hydra => googology_rewrite::hydra::VERSION,
        SystemId::Goodstein => googology_rewrite::goodstein::VERSION,
        SystemId::Pss => googology_rewrite::pss::VERSION,
        SystemId::ZeroY => googology_rewrite::y::VERSION,
    }
}

/// Declared subdomain.
pub(crate) const fn domain(system: SystemId) -> &'static str {
    match system {
        SystemId::Nat => "non-negative finite integers written in decimal",
        SystemId::Cnf => "Cantor normal form below epsilon-zero",
        SystemId::Bms => "BM4 height-one standard forms (Primitive Sequence subdomain: 0-prefixed, adjacent step at most +1)",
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
        SystemId::ZeroY => {
            "0-Y numeric words: a leading 1 followed by positive integers, expanded by the block-copy instruction rebuilt from the BM4 tape; the standard generated domain of the cited formalization is a subset of the accepted words"
        }
    }
}

/// Native comparison kind of the system.
pub(crate) const fn native_kind(system: SystemId) -> ComparisonKind {
    match system {
        SystemId::Nat => ComparisonKind::FiniteSize,
        SystemId::Cnf
        | SystemId::Bms
        | SystemId::Veblen
        | SystemId::Bocf
        | SystemId::Mocf
        | SystemId::Hydra
        | SystemId::Goodstein => ComparisonKind::OrdinalOrder,
        SystemId::Pss => ComparisonKind::NotationOrder,
        SystemId::ZeroY => ComparisonKind::NotationOrder,
    }
}

/// Ordinal-value support: exact, partial on a declared subfragment, or unavailable.
pub(crate) const fn ordinal_value(system: SystemId) -> &'static str {
    match system {
        SystemId::Nat
        | SystemId::Cnf
        | SystemId::Veblen
        | SystemId::Bocf
        | SystemId::Mocf
        | SystemId::Hydra
        | SystemId::Goodstein => "exact",
        SystemId::Bms => "partial",
        SystemId::Pss => "unavailable",
        SystemId::ZeroY => "unavailable",
    }
}

/// Rule ids owned by the system.
fn rules(system: SystemId) -> Vec<RuleReference> {
    let ids: &[&str] = match system {
        SystemId::Nat => &["nat/decimal@1", "nat/size-order@1", "nat/finite-ordinal@1", "nat/normalize@1"],
        SystemId::Cnf => {
            &["cnf/syntax@1", "cnf/order@1", "cnf/fundamental-sequence@1", "cnf/ordinal-value@1", "cnf/normalize@1"]
        }
        SystemId::Bms => &[
            "bms/syntax@1",
            "bms/order@1",
            "bms/ordinal-value@1",
            "bms/ordinal-value@2",
            "bms/fundamental-sequence@1",
            "bms/normalize@1",
        ],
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
        SystemId::ZeroY => &["0y/syntax@1", "0y/order@1", "0y/fundamental-sequence@1", "0y/normalize@1"],
    };
    ids.iter().map(|id| reference(id)).collect()
}

/// Capability matrix of this build.
pub fn systems() -> Vec<SystemInfo> {
    vec![
        SystemInfo {
            id: SystemId::Nat.as_str(),
            version: version(SystemId::Nat),
            domain: domain(SystemId::Nat),
            comparison_kinds: vec![ComparisonKind::FiniteSize.as_str()],
            operations: vec!["cmp", "rank", "conv"],
            fundamental_sequence: false,
            ordinal_value: ordinal_value(SystemId::Nat),
            rules: rules(SystemId::Nat),
        },
        SystemInfo {
            id: SystemId::Cnf.as_str(),
            version: version(SystemId::Cnf),
            domain: domain(SystemId::Cnf),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::Cnf),
            rules: rules(SystemId::Cnf),
        },
        SystemInfo {
            id: SystemId::Bms.as_str(),
            version: version(SystemId::Bms),
            domain: domain(SystemId::Bms),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::Bms),
            rules: rules(SystemId::Bms),
        },
        SystemInfo {
            id: SystemId::Veblen.as_str(),
            version: version(SystemId::Veblen),
            domain: domain(SystemId::Veblen),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::Veblen),
            rules: rules(SystemId::Veblen),
        },
        SystemInfo {
            id: SystemId::Bocf.as_str(),
            version: version(SystemId::Bocf),
            domain: domain(SystemId::Bocf),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::Bocf),
            rules: rules(SystemId::Bocf),
        },
        SystemInfo {
            id: SystemId::Mocf.as_str(),
            version: version(SystemId::Mocf),
            domain: domain(SystemId::Mocf),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::Mocf),
            rules: rules(SystemId::Mocf),
        },
        SystemInfo {
            id: SystemId::Hydra.as_str(),
            version: version(SystemId::Hydra),
            domain: domain(SystemId::Hydra),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "step", "conv"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::Hydra),
            rules: rules(SystemId::Hydra),
        },
        SystemInfo {
            id: SystemId::Goodstein.as_str(),
            version: version(SystemId::Goodstein),
            domain: domain(SystemId::Goodstein),
            comparison_kinds: vec![ComparisonKind::OrdinalOrder.as_str()],
            operations: vec!["cmp", "rank", "step", "conv"],
            fundamental_sequence: false,
            ordinal_value: ordinal_value(SystemId::Goodstein),
            rules: rules(SystemId::Goodstein),
        },
        SystemInfo {
            id: SystemId::Pss.as_str(),
            version: version(SystemId::Pss),
            domain: domain(SystemId::Pss),
            comparison_kinds: vec![ComparisonKind::NotationOrder.as_str()],
            operations: vec!["cmp", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::Pss),
            rules: rules(SystemId::Pss),
        },
        SystemInfo {
            id: SystemId::ZeroY.as_str(),
            version: version(SystemId::ZeroY),
            domain: domain(SystemId::ZeroY),
            comparison_kinds: vec![ComparisonKind::NotationOrder.as_str()],
            operations: vec!["cmp", "fs"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::ZeroY),
            rules: rules(SystemId::ZeroY),
        },
    ]
}
