//! Cross-system bridges.
//!
//! A bridge is maintained independently from the systems it connects. It names
//! its version, declared domain and the relation it preserves. Parsing or
//! expanding a notation never registers a bridge implicitly.

use serde::Serialize;

use crate::error::{ErrorCode, GogError, Result};
use crate::systems::SystemId;
use crate::systems::bocf;
use crate::systems::cnf::Cnf;
use crate::systems::nat::NatTerm;
use crate::systems::veblen;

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
    BridgeMeta {
        id: "cnf-to-veblen",
        version: "1",
        from: "cnf",
        to: "veblen",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the ordinal value and its order",
        description: "Replaces each omega power by the phi_0 principal term with the same exponent.",
    },
    BridgeMeta {
        id: "veblen-to-cnf",
        version: "1",
        from: "veblen",
        to: "cnf",
        domain: "Veblen terms whose principal indices are all zero",
        preserves: "the ordinal value and its order",
        description: "Extracts a Cantor normal form term from a phi_0-only Veblen normal form.",
    },
    BridgeMeta {
        id: "cnf-to-bocf",
        version: "1",
        from: "cnf",
        to: "bocf",
        domain: "Cantor normal form terms",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Rewrites each omega power as ψ_0(exponent) using ψ_0(α) = ω^α below epsilon-zero.",
    },
    BridgeMeta {
        id: "bocf-to-cnf",
        version: "1",
        from: "bocf",
        to: "cnf",
        domain: "Buchholz terms using only ψ_0",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Rewrites each ψ_0 principal as an omega power with the converted exponent.",
    },
];

/// Finds a directed bridge.
pub fn find(from: SystemId, to: SystemId) -> Option<&'static BridgeMeta> {
    BRIDGES.iter().find(|bridge| bridge.from == from.as_str() && bridge.to == to.as_str())
}

/// Finds simple bridge paths from `from` to `to`, shortest first.
///
/// A path is only a candidate: each edge still has to accept the value it
/// receives, so callers must handle `BridgeOutOfDomain` per attempt.
pub fn paths(from: SystemId, to: SystemId) -> Vec<Vec<&'static BridgeMeta>> {
    let mut results = Vec::new();
    if from == to {
        return results;
    }
    let mut queue: std::collections::VecDeque<(&'static str, Vec<&'static BridgeMeta>)> = std::collections::VecDeque::new();
    queue.push_back((from.as_str(), Vec::new()));
    while let Some((current, path)) = queue.pop_front() {
        for bridge in BRIDGES {
            if bridge.from != current || path.iter().any(|edge| edge.id == bridge.id) {
                continue;
            }
            let mut visited: Vec<&str> = vec![from.as_str()];
            visited.extend(path.iter().map(|edge| edge.to));
            if visited.contains(&bridge.to) {
                continue;
            }
            let mut next = path.clone();
            next.push(bridge);
            if bridge.to == to.as_str() {
                results.push(next);
            } else {
                queue.push_back((bridge.to, next));
            }
        }
    }
    results.sort_by_key(|path| path.len());
    results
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

/// Embeds a Cantor normal form term below epsilon-zero into Veblen normal form.
pub fn cnf_to_veblen(value: &Cnf) -> Result<veblen::Veblen> {
    let mut terms = Vec::new();
    for term in &value.terms {
        let exponent = cnf_to_veblen(&term.exp)?;
        let principal = veblen::phi(veblen::Veblen::zero(), exponent);
        let count = usize::try_from(term.coeff)
            .ok()
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| GogError::new(ErrorCode::VeblenTooLarge, "the Cantor coefficient is too large to embed"))?;
        for _ in 0..count {
            terms.extend(principal.terms.iter().cloned());
        }
    }
    Ok(veblen::Veblen::normalized(terms))
}

/// Extracts a Cantor normal form term from a phi_0-only Veblen normal form.
pub fn veblen_to_cnf(value: &veblen::Veblen) -> Result<Cnf> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        if !principal.index.is_zero() {
            return Err(GogError::new(
                ErrorCode::BridgeOutOfDomain,
                "the bridge veblen-to-cnf only accepts principal terms with index zero",
            ));
        }
        terms.push(crate::systems::cnf::Term { exp: Box::new(veblen_to_cnf(&principal.arg)?), coeff: 1 });
    }
    Cnf::normalized(terms)
}

/// Embeds a Cantor normal form term below epsilon-zero into Buchholz form.
pub fn cnf_to_bocf(value: &Cnf) -> Result<bocf::Bocf> {
    let mut terms = Vec::new();
    for term in &value.terms {
        let exponent = cnf_to_bocf(&term.exp)?;
        let principal = bocf::psi(bocf::Subscript::Finite(0), exponent);
        let count = usize::try_from(term.coeff)
            .ok()
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| GogError::new(ErrorCode::BocfTooLarge, "the Cantor coefficient is too large to embed"))?;
        for _ in 0..count {
            terms.extend(principal.terms.iter().cloned());
        }
    }
    Ok(bocf::Bocf::normalized(terms))
}

/// Extracts a Cantor normal form term from a `ψ_0`-only Buchholz term.
pub fn bocf_to_cnf(value: &bocf::Bocf) -> Result<Cnf> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        if principal.nu != bocf::Subscript::Finite(0) {
            return Err(GogError::new(ErrorCode::BridgeOutOfDomain, "the bridge bocf-to-cnf only accepts psi_0-only terms"));
        }
        terms.push(crate::systems::cnf::Term { exp: Box::new(bocf_to_cnf(&principal.arg)?), coeff: 1 });
    }
    Cnf::normalized(terms)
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

    #[test]
    fn cnf_and_veblen_round_trip_below_epsilon_zero() {
        let cnf = crate::systems::cnf::parse("ω^2 + ω·2 + 7").unwrap();
        let veblen = cnf_to_veblen(&cnf).unwrap();
        assert_eq!(veblen.display(), "φ_0(2) + φ_0(1) + φ_0(1) + 7");
        assert_eq!(veblen_to_cnf(&veblen).unwrap().display(), "ω^2 + ω·2 + 7");
    }

    #[test]
    fn finds_shortest_bridge_paths() {
        let found = paths(SystemId::Nat, SystemId::Bocf);
        assert!(found.iter().any(|path| path.len() == 2));
        assert!(found.iter().all(|path| path.last().is_some_and(|edge| edge.to == "bocf")));
        assert!(paths(SystemId::Bms, SystemId::Cnf).is_empty());
        assert!(paths(SystemId::Nat, SystemId::Nat).is_empty());
    }

    #[test]
    fn cnf_and_bocf_round_trip_below_epsilon_zero() {
        let cnf = crate::systems::cnf::parse("ω^2 + ω·2 + 7").unwrap();
        let buchholz = cnf_to_bocf(&cnf).unwrap();
        assert_eq!(buchholz.display(), "ψ_0(2) + ψ_0(1) + ψ_0(1) + 7");
        assert_eq!(bocf_to_cnf(&buchholz).unwrap().display(), "ω^2 + ω·2 + 7");
    }

    #[test]
    fn bocf_to_cnf_rejects_omega_terms() {
        let value = crate::systems::bocf::parse("ψ_0(ψ_1(0))").unwrap();
        assert_eq!(bocf_to_cnf(&value).unwrap_err().code, ErrorCode::BridgeOutOfDomain);
    }

    #[test]
    fn veblen_to_cnf_rejects_epsilon_terms() {
        let veblen = crate::systems::veblen::parse("φ(1,0)").unwrap();
        assert_eq!(veblen_to_cnf(&veblen).unwrap_err().code, ErrorCode::BridgeOutOfDomain);
    }
}
