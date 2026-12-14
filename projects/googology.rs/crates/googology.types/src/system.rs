//! Notation identity and public capability descriptions.

use serde::{
    Deserialize, Serialize,
    de::value::{Error, StrDeserializer},
};

use crate::reasoning::RuleReference;

/// Identifier of a notation system.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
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
    /// 0-Y numeric words over the declared leading-one domain.
    #[serde(rename = "0y")]
    ZeroY,
}

impl SystemId {
    /// Parses only the exact canonical wire spelling.
    pub fn parse(raw: &str) -> Option<Self> {
        Self::deserialize(StrDeserializer::<Error>::new(raw)).ok()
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
            SystemId::ZeroY => "0y",
        }
    }
}

/// The comparison kinds the product keeps separate.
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
    /// Ordinal-value support: `exact`, `partial` or `unavailable`.
    pub ordinal_value: &'static str,
    /// Rules owned by the system.
    pub rules: Vec<RuleReference>,
}

#[cfg(test)]
mod tests {
    use super::SystemId;

    #[test]
    fn wire_ids_agree_with_dispatch() {
        let cases = [
            (SystemId::Nat, "nat"),
            (SystemId::Cnf, "cnf"),
            (SystemId::Bms, "bms"),
            (SystemId::Veblen, "veblen"),
            (SystemId::Bocf, "bocf"),
            (SystemId::Mocf, "mocf"),
            (SystemId::Hydra, "hydra"),
            (SystemId::Goodstein, "goodstein"),
            (SystemId::Pss, "pss"),
            (SystemId::ZeroY, "0y"),
        ];
        for (id, spelling) in cases {
            assert_eq!(id.as_str(), spelling);
            assert_eq!(SystemId::parse(spelling), Some(id));
            assert_eq!(serde_json::to_string(&id).unwrap(), format!("\"{spelling}\""));
        }
    }

    #[test]
    fn wire_ids_reject_old_aliases_and_noncanonical_spellings() {
        for old in ["bm4", "bm4-h1", "prss", "nat-int", "integer", "pair-sequence", "BMS", " bms ", "0-y", "zeroy", "y"] {
            assert_eq!(SystemId::parse(old), None);
        }
    }
}
