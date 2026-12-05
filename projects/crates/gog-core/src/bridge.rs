//! Cross-system bridges.
//!
//! A bridge is maintained independently from the systems it connects. It names
//! its version, declared domain and the relation it preserves. Parsing or
//! expanding a notation never registers a bridge implicitly.

use serde::Serialize;

use crate::error::{ErrorCode, GogError, Result};
use crate::systems::SystemId;
use crate::systems::bms;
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
    BridgeMeta {
        id: "veblen-to-bocf",
        version: "1",
        from: "veblen",
        to: "bocf",
        domain: "Veblen principals with a finite index; indices 0 and 1 accept a φ_0-only second argument, higher indices a finite one",
        preserves: "the ordinal value and its order on that fragment",
        description: "Uses φ_0(β)=ψ_0(β), φ_1(β)=ψ_0(Ω·(1+β)) with ψ_1(γ)=Ω·ω^γ, and φ_{k+1}(β)=ψ_0(Ω^{k+1}(1+β)) for finite indices.",
    },
    BridgeMeta {
        id: "bocf-to-veblen",
        version: "1",
        from: "bocf",
        to: "veblen",
        domain: "ψ_0 principals whose argument is elementary, all-ψ_1 with elementary arguments, or a uniform finite Ω-power chain",
        preserves: "the ordinal value and its order on that fragment",
        description: "Rewrites an elementary argument as φ_0, ψ_1 principals as φ_1 with the recovered finite-or-infinite second argument, and a uniform Ω-power sum as φ_k.",
    },
    BridgeMeta {
        id: "nat-to-bms",
        version: "1",
        from: "nat",
        to: "bms",
        domain: "non-negative finite integers up to the zero-row column limit",
        preserves: "the finite ordinal value and its order",
        description: "Writes n as a BM4 height-one matrix with n empty columns.",
    },
    BridgeMeta {
        id: "bms-to-nat",
        version: "1",
        from: "bms",
        to: "nat",
        domain: "zero-row BM4 matrices, whose columns are all empty",
        preserves: "the finite ordinal value and its order",
        description: "Reads a zero-row matrix as the finite ordinal given by its column count.",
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

/// Largest zero-row matrix accepted when embedding a finite integer into BMS.
pub const MAX_BMS_FINITE_COLUMNS: u64 = 100_000;

/// Exact finite ordinal carried by a zero-row BMS matrix, if there is one.
pub fn bms_finite_value(value: &bms::Matrix) -> Option<u64> {
    if value.columns.iter().any(|column| !column.is_empty()) {
        return None;
    }
    u64::try_from(value.columns.len()).ok()
}

/// Embeds a finite integer as a zero-row BMS matrix with `n` empty columns.
pub fn nat_to_bms(value: &NatTerm) -> Result<bms::Matrix> {
    let number = value.to_u64().ok_or_else(|| {
        GogError::new(ErrorCode::BridgeOutOfDomain, format!("`{}` does not fit the finite BMS ordinal domain", value.as_str()))
    })?;
    if number > MAX_BMS_FINITE_COLUMNS {
        return Err(GogError::new(
            ErrorCode::BridgeOutOfDomain,
            format!("`{number}` exceeds the {MAX_BMS_FINITE_COLUMNS}-column limit of the zero-row BMS fragment"),
        ));
    }
    let count = usize::try_from(number)
        .map_err(|_| GogError::new(ErrorCode::BridgeOutOfDomain, "the column count does not fit the platform index size"))?;
    Ok(bms::Matrix { columns: vec![Vec::new(); count] })
}

/// Reads the finite ordinal value of a zero-row BMS matrix.
pub fn bms_to_nat(value: &bms::Matrix) -> Result<NatTerm> {
    let number = bms_finite_value(value).ok_or_else(|| {
        GogError::new(
            ErrorCode::BridgeOutOfDomain,
            "the bridge bms-to-nat only accepts zero-row matrices whose columns are all empty",
        )
    })?;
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

/// The `Ω^k` principal as a Buchholz term.
///
/// `Ω^1 = ψ_1(0)` and `Ω^{k+1} = ψ_1(Ω^k)`, the iterated collapsing form used
/// by the `φ_k(β) = ψ_0(Ω^k(1+β))` identity.
fn omega_power(index: u32) -> bocf::Bocf {
    let mut value = bocf::psi(bocf::Subscript::Finite(1), bocf::Bocf::zero());
    for _ in 1..index {
        value = bocf::psi(bocf::Subscript::Finite(1), value);
    }
    value
}

/// Decodes `ψ_1(ψ_1(...0...))` as a finite `Ω`-power index.
fn omega_power_index(principal: &bocf::Principal) -> Option<u32> {
    let mut index = 0u32;
    let mut current = principal;
    loop {
        if current.nu != bocf::Subscript::Finite(1) {
            return None;
        }
        index += 1;
        if current.arg.is_zero() {
            return Some(index);
        }
        if current.arg.terms.len() != 1 {
            return None;
        }
        current = &current.arg.terms[0];
        if index > 10_000 {
            return None;
        }
    }
}

/// Embeds a Veblen term into Buchholz form.
///
/// The bridge uses `φ_0(β) = ψ_0(β)`, and for a positive finite index `k`,
/// `φ_k(β) = ψ_0(Ω^k(1+β))`. The indices `0` and `1` accept any `φ_0`-only
/// second argument `β`, building `Ω·(1+β)` from `ψ_1(γ) = Ω·ω^γ`; indices
/// `k ≥ 2` require a finite `β`. Terms outside that fragment are rejected
/// instead of being approximated.
pub fn veblen_to_bocf(value: &veblen::Veblen) -> Result<bocf::Bocf> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        let index = principal.index.finite_value().ok_or_else(|| {
            GogError::new(ErrorCode::BridgeOutOfDomain, "the bridge veblen-to-bocf requires a finite Veblen index")
        })?;
        if index == 0 {
            let exponent = cnf_to_bocf(&veblen_to_cnf(&principal.arg)?)?;
            terms.extend(bocf::psi(bocf::Subscript::Finite(0), exponent).terms);
            continue;
        }
        if index == 1 {
            let beta = cnf_to_bocf(&veblen_to_cnf(&principal.arg)?)?;
            let argument = match beta.finite_value() {
                Some(n) => {
                    let count = n
                        .checked_add(1)
                        .and_then(|count| usize::try_from(count).ok())
                        .filter(|count| *count <= 100_000)
                        .ok_or_else(|| {
                            GogError::new(ErrorCode::BocfTooLarge, "the finite Veblen argument is too large to materialize")
                        })?;
                    let mut argument_terms = Vec::new();
                    for _ in 0..count {
                        argument_terms.extend(omega_power(1).terms.iter().cloned());
                    }
                    bocf::Bocf::normalized(argument_terms)
                }
                // 1 + β = β for infinite β, so Ω·β maps each ψ_0(γ) to ψ_1(γ).
                None => bocf::Bocf::normalized(
                    beta.terms
                        .iter()
                        .map(|principal| bocf::Principal { nu: bocf::Subscript::Finite(1), arg: principal.arg.clone() })
                        .collect(),
                ),
            };
            terms.extend(bocf::psi(bocf::Subscript::Finite(0), argument).terms);
            continue;
        }
        let argument = principal.arg.finite_value().ok_or_else(|| {
            GogError::new(ErrorCode::BridgeOutOfDomain, "indices above one require a finite Veblen second argument")
        })?;
        let index = u32::try_from(index)
            .ok()
            .filter(|index| *index <= 10_000)
            .ok_or_else(|| GogError::new(ErrorCode::BocfTooLarge, "the Veblen index is too large to materialize"))?;
        let copies = argument
            .checked_add(1)
            .and_then(|count| usize::try_from(count).ok())
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| GogError::new(ErrorCode::BocfTooLarge, "the finite Veblen argument is too large to materialize"))?;
        let power = omega_power(index);
        let mut argument_terms = Vec::new();
        for _ in 0..copies {
            argument_terms.extend(power.terms.iter().cloned());
        }
        terms.extend(bocf::psi(bocf::Subscript::Finite(0), bocf::Bocf::normalized(argument_terms)).terms);
    }
    let result = bocf::Bocf::normalized(terms);
    if !result.is_standard() {
        return Err(GogError::new(
            ErrorCode::BridgeOutOfDomain,
            "the Veblen term has no standard Buchholz image in this fragment",
        ));
    }
    Ok(result)
}

/// Embeds a `ψ_0` Buchholz term into Veblen form on the declared fragment.
///
/// An elementary argument maps through CNF as `φ_0(β)`. A non-elementary
/// argument made of `ψ_1` principals with elementary arguments denotes
/// `ψ_0(Ω·γ)` and maps to `φ_1(γ)` when `γ` is infinite and to `φ_1(γ-1)`
/// when `γ` is a finite successor. A uniform finite sum of one `Ω`-power chain
/// maps as `ψ_0(Ω^k·m) = φ_k(m-1)` for `k ≥ 2`.
pub fn bocf_to_veblen(value: &bocf::Bocf) -> Result<veblen::Veblen> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        if principal.nu != bocf::Subscript::Finite(0) {
            return Err(GogError::new(ErrorCode::BridgeOutOfDomain, "the bridge bocf-to-veblen only accepts psi_0 principals"));
        }
        let argument = &principal.arg;
        let converted = if argument.is_elementary() {
            let beta = cnf_to_veblen(&bocf_to_cnf(argument)?)?;
            veblen::phi(veblen::Veblen::zero(), beta)
        } else if argument
            .terms
            .iter()
            .all(|principal| principal.nu == bocf::Subscript::Finite(1) && principal.arg.is_elementary())
        {
            // ψ_0(Ω·γ); recover γ by replacing each ψ_1(γ) with ψ_0(γ).
            let gamma = bocf::Bocf::normalized(
                argument
                    .terms
                    .iter()
                    .map(|principal| bocf::Principal { nu: bocf::Subscript::Finite(0), arg: principal.arg.clone() })
                    .collect(),
            );
            let beta = match gamma.finite_value() {
                Some(n) => bocf::Bocf::finite(n - 1)?,
                None => gamma,
            };
            let beta = cnf_to_veblen(&bocf_to_cnf(&beta)?)?;
            veblen::phi(veblen::Veblen::one(), beta)
        } else {
            if argument.terms.is_empty() || argument.terms.windows(2).any(|pair| pair[0] != pair[1]) {
                return Err(GogError::new(
                    ErrorCode::BridgeOutOfDomain,
                    "the bridge bocf-to-veblen requires ψ_1 principals with elementary arguments or a uniform Ω-power chain",
                ));
            }
            let index = omega_power_index(&argument.terms[0]).ok_or_else(|| {
                GogError::new(
                    ErrorCode::BridgeOutOfDomain,
                    "the bridge bocf-to-veblen requires an argument built from one Ω-power chain",
                )
            })?;
            let copies = u64::try_from(argument.terms.len())
                .map_err(|_| GogError::new(ErrorCode::BocfTooLarge, "the finite Ω-power sum is too large"))?;
            let beta = veblen::Veblen::finite(copies - 1)?;
            veblen::phi(veblen::Veblen::finite(u64::from(index))?, beta)
        };
        terms.extend(converted.terms);
    }
    Ok(veblen::Veblen::normalized(terms))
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
    fn nat_and_zero_row_bms_round_trip_finite_values() {
        for number in [0u64, 1, 2, 7] {
            let nat = NatTerm::parse(&number.to_string()).unwrap();
            let matrix = nat_to_bms(&nat).unwrap();
            assert!(matrix.is_standard());
            let expected = if number == 0 { "0".to_string() } else { "()".repeat(number as usize) };
            assert_eq!(matrix.display(), expected);
            assert_eq!(bms_to_nat(&matrix).unwrap().as_str(), number.to_string());
            assert_eq!(bms_finite_value(&matrix), Some(number));
        }
    }

    #[test]
    fn bms_to_nat_rejects_non_empty_columns() {
        let matrix = crate::systems::bms::parse("(0)(1)").unwrap();
        assert_eq!(bms_to_nat(&matrix).unwrap_err().code, ErrorCode::BridgeOutOfDomain);
        assert_eq!(bms_finite_value(&matrix), None);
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
        assert!(paths(SystemId::Bms, SystemId::Cnf).iter().any(|path| path.len() == 2));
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
    fn veblen_and_bocf_round_trip_finite_indices() {
        for text in ["φ(0,2)", "φ(1,0)", "φ(1,3)", "φ(2,0)", "φ(2,1)"] {
            let veblen = veblen::parse(text).unwrap();
            let buchholz = veblen_to_bocf(&veblen).unwrap();
            assert_eq!(bocf_to_veblen(&buchholz).unwrap().display(), veblen.display(), "round trip failed for {text}");
        }
        let buchholz = veblen_to_bocf(&veblen::parse("φ(2,1)").unwrap()).unwrap();
        assert_eq!(buchholz.display(), "ψ_0(ψ_1(ψ_1(0)) + ψ_1(ψ_1(0)))");
    }

    #[test]
    fn veblen_and_bocf_round_trip_infinite_arguments() {
        for text in ["φ(0,ω)", "φ(1,ω)", "φ(1,φ(0,1)+1)", "φ(1,φ(0,φ(0,1)))"] {
            let veblen = veblen::parse(text).unwrap();
            let buchholz = veblen_to_bocf(&veblen).unwrap();
            assert_eq!(bocf_to_veblen(&buchholz).unwrap().display(), veblen.display(), "round trip failed for {text}");
        }
        assert_eq!(veblen_to_bocf(&veblen::parse("φ(1,ω)").unwrap()).unwrap().display(), "ψ_0(ψ_1(1))");
        assert_eq!(veblen_to_bocf(&veblen::parse("φ(1,φ(0,1)+1)").unwrap()).unwrap().display(), "ψ_0(ψ_1(1) + ψ_1(0))");
    }

    #[test]
    fn veblen_to_bocf_preserves_order() {
        use std::cmp::Ordering;
        let chain = ["φ(1,0)", "φ(1,1)", "φ(2,0)", "φ(2,1)"];
        let converted = chain.iter().map(|text| veblen_to_bocf(&veblen::parse(text).unwrap()).unwrap()).collect::<Vec<_>>();
        for pair in converted.windows(2) {
            assert_eq!(pair[0].compare(&pair[1]), Ordering::Less);
        }
    }

    #[test]
    fn veblen_bocf_bridges_reject_their_complement() {
        for text in ["φ(ω,0)", "φ(2,ω)"] {
            assert_eq!(
                veblen_to_bocf(&veblen::parse(text).unwrap()).unwrap_err().code,
                ErrorCode::BridgeOutOfDomain,
                "{text} should be outside the bridge"
            );
        }
        for text in ["ψ_0(ψ_1(0)+1)", "ψ_1(0)"] {
            assert_eq!(
                bocf_to_veblen(&bocf::parse(text).unwrap()).unwrap_err().code,
                ErrorCode::BridgeOutOfDomain,
                "{text} should be outside the bridge"
            );
        }
    }

    #[test]
    fn every_bridge_has_a_registered_reasoning_rule() {
        for bridge in BRIDGES {
            let id = format!("bridge/{}@{}", bridge.id, bridge.version);
            assert!(
                crate::reasoning::RULES.iter().any(|rule| rule.id == id),
                "the bridge table entry {id} has no reasoning rule"
            );
        }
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
