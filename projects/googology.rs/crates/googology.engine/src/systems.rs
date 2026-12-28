//! 可执行系统的能力注册。

use googology_types::{
    reasoning::RuleReference,
    system::{ComparisonKind, SystemId, SystemInfo},
};

use crate::rules::reference;

/// 已注册规则集的版本。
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
        SystemId::Prss => googology_rewrite::prss::VERSION,
        SystemId::ZeroY => googology_rewrite::y::VERSION,
        SystemId::OneY => googology_rewrite::one_y::VERSION,
        SystemId::OmegaY => googology_rewrite::omega_y::VERSION,
    }
}

/// 声明的子域。
pub(crate) const fn domain(system: SystemId) -> &'static str {
    match system {
        SystemId::Nat => "non-negative finite integers written in decimal",
        SystemId::Cnf => "Cantor normal form below epsilon-zero",
        SystemId::Bms => {
            "BM4 standard matrices: height-one canonical primitive sequences (@1) and multi-row standard forms up to height 16 (@2, lexicographic order and expansion only)"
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
        SystemId::Prss => {
            "standard primitive sequences: a leading 1 followed by positive integers, each at most the previous entry plus one; expanded by nearest-parent verbatim block copying and tail deletion; the canonical fragment whose offset-one matrix is a canonical primitive sequence carries an ordinal value below epsilon-zero"
        }
        SystemId::ZeroY => {
            "0-Y numeric words: a leading 1 followed by positive integers, expanded by the block-copy instruction rebuilt from the BM4 tape; the standard generated domain of the cited formalization is a subset of the accepted words"
        }
        SystemId::OneY => {
            "1-Y numeric words: a leading 1 followed by positive integers, expanded by the official whYmountain mountain, diagonal bad-root and Mt.Fuji rules (numerical finite expansion only)"
        }
        SystemId::OmegaY => {
            "w-y (omega-Y) numeric words: a leading 1 followed by positive integers, expanded by the official StudyAndExpandSequence setting with default legBasedAscension=false and explicit legBasedAscension=true variant (numerical finite expansion only)"
        }
    }
}

/// 系统的原生比较类型。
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
        SystemId::Prss => ComparisonKind::NotationOrder,
        SystemId::ZeroY => ComparisonKind::NotationOrder,
        SystemId::OneY => ComparisonKind::NotationOrder,
        SystemId::OmegaY => ComparisonKind::NotationOrder,
    }
}

/// 序数值支持：精确、在声明的子片段上部分可用，或不可用。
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
        SystemId::Prss => "partial",
        SystemId::ZeroY => "unavailable",
        SystemId::OneY => "unavailable",
        SystemId::OmegaY => "unavailable",
    }
}

/// 该系统拥有的规则 id。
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
            "bms/syntax@2",
            "bms/order@2",
            "bms/fundamental-sequence@2",
            "bms/normalize@2",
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
        SystemId::Prss => {
            &["prss/syntax@1", "prss/order@1", "prss/fundamental-sequence@1", "prss/ordinal-value@1", "prss/normalize@1"]
        }
        SystemId::ZeroY => &["0-y/syntax@1", "0-y/order@1", "0-y/fundamental-sequence@1", "0-y/normalize@1"],
        SystemId::OneY => &["1-y/syntax@1", "1-y/order@1", "1-y/fundamental-sequence@1", "1-y/normalize@1"],
        SystemId::OmegaY => &[
            "w-y/syntax@1",
            "w-y/order@1",
            "w-y/fundamental-sequence@1",
            "w-y/fundamental-sequence@2",
            "w-y/normalize@1",
        ],
    };
    ids.iter().map(|id| reference(id)).collect()
}

/// 本次构建的能力矩阵。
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
            id: SystemId::Prss.as_str(),
            version: version(SystemId::Prss),
            domain: domain(SystemId::Prss),
            comparison_kinds: vec![ComparisonKind::NotationOrder.as_str()],
            operations: vec!["cmp", "rank", "fs", "conv"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::Prss),
            rules: rules(SystemId::Prss),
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
        SystemInfo {
            id: SystemId::OneY.as_str(),
            version: version(SystemId::OneY),
            domain: domain(SystemId::OneY),
            comparison_kinds: vec![ComparisonKind::NotationOrder.as_str()],
            operations: vec!["cmp", "fs"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::OneY),
            rules: rules(SystemId::OneY),
        },
        SystemInfo {
            id: SystemId::OmegaY.as_str(),
            version: version(SystemId::OmegaY),
            domain: domain(SystemId::OmegaY),
            comparison_kinds: vec![ComparisonKind::NotationOrder.as_str()],
            operations: vec!["cmp", "fs"],
            fundamental_sequence: true,
            ordinal_value: ordinal_value(SystemId::OmegaY),
            rules: rules(SystemId::OmegaY),
        },
    ]
}
