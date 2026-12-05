//! Cross-system bridges.
//!
//! A bridge is maintained independently from the systems it connects. It names
//! its version, declared domain and the relation it preserves. Parsing or
//! expanding a notation never registers a bridge implicitly.

use serde::Serialize;

use crate::error::{ErrorCode, GogError, Result};
use crate::systems::SystemId;
use crate::systems::cnf::Cnf;
use crate::systems::nat::NatTerm;

/// Serializable bridge reference embedded in reports.
#[derive(Debug, Clone, Serialize)]
pub struct BridgeReference {
    /// Stable bridge id.
    pub id: String,
    /// Bridge version.
    pub version: String,
    /// Source system.
    pub from: String,
    /// Target system.
    pub to: String,
    /// Declared applicability domain.
    pub domain: String,
    /// Preserved relation or value.
    pub preserves: String,
}

/// Static bridge metadata.
#[derive(Debug, Clone, Serialize)]
pub struct BridgeMeta {
    /// Stable bridge id.
    pub id: &'static str,
    /// Bridge version.
    pub version: &'static str,
    /// Source system.
    pub from: &'static str,
    /// Target system.
    pub to: &'static str,
    /// Declared applicability domain.
    pub domain: &'static str,
    /// Preserved relation or value.
    pub preserves: &'static str,
    /// One-sentence description.
    pub description: &'static str,
}

impl BridgeMeta {
    /// Converts metadata into a reference embedded in reports.
    pub fn reference(&self) -> BridgeReference {
        BridgeReference {
            id: self.id.to_string(),
            version: self.version.to_string(),
            from: self.from.to_string(),
            to: self.to.to_string(),
            domain: self.domain.to_string(),
            preserves: self.preserves.to_string(),
        }
    }
}

/// Bridges implemented by this build.
pub const BRIDGES: &[BridgeMeta] = &[
    BridgeMeta {
        id: "nat-to-cnf",
        version: "1",
        from: "nat",
        to: "cnf",
        domain: "non-negative finite integers that fit the Cantor coefficient",
        preserves: "the finite ordinal value and its order",
        description: "Embeds a finite integer into Cantor normal form as a finite ordinal.",
    },
    BridgeMeta {
        id: "cnf-to-nat",
        version: "1",
        from: "cnf",
        to: "nat",
        domain: "Cantor normal form terms with no omega power of positive exponent",
        preserves: "the finite ordinal value and its order",
        description: "Extracts a finite integer from a finite Cantor normal form term.",
    },
];

/// Finds a directed bridge.
pub fn find(from: SystemId, to: SystemId) -> Option<&'static BridgeMeta> {
    BRIDGES.iter().find(|bridge| bridge.from == from.as_str() && bridge.to == to.as_str())
}

/// Converts a finite integer to Cantor normal form.
pub fn nat_to_cnf(value: &NatTerm) -> Result<Cnf> {
    let number = value.to_u64().ok_or_else(|| {
        GogError::new(
            ErrorCode::BridgeOutOfDomain,
            format!("`{}` does not fit the finite Cantor coefficient domain", value.as_str()),
        )
    })?;
    Ok(Cnf::finite(number))
}

/// Converts a finite Cantor normal form term to a finite integer.
pub fn cnf_to_nat(value: &Cnf) -> Result<NatTerm> {
    if value.terms.iter().any(|term| !term.exp.is_zero()) {
        return Err(GogError::new(
            ErrorCode::BridgeOutOfDomain,
            "the bridge cnf-to-nat only accepts terms with no omega power of positive exponent",
        ));
    }
    let number = value.terms.first().map_or(0, |term| term.coeff);
    NatTerm::parse(&number.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nat_to_cnf_preserves_finite_values() {
        let nat = NatTerm::parse("42").unwrap();
        assert_eq!(nat_to_cnf(&nat).unwrap().display(), "42");
    }

    #[test]
    fn cnf_to_nat_rejects_omega_terms() {
        let cnf = crate::systems::cnf::parse("ω + 1").unwrap();
        assert_eq!(cnf_to_nat(&cnf).unwrap_err().code, ErrorCode::BridgeOutOfDomain);
    }
}
