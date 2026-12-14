//! Cross-system bridges.
//!
//! A bridge is maintained independently from the systems it connects. It names
//! its version, declared domain and the relation it preserves. Parsing or
//! expanding a notation never registers a bridge implicitly.

#![deny(missing_docs)]

mod pss_trans;
pub mod rules;

use serde::Serialize;

use googology_ordinal::{bocf, cnf::Cnf, mocf, nat::NatTerm, veblen};
use googology_rewrite::{bms, goodstein, hydra, pss};
use googology_types::{
    Diagnostic,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError},
    system::SystemId,
};

/// Failure while applying a registered bridge.
///
/// Every variant owns its stable wire code and structured parameters; the
/// transitional [`GogError`] wrapper is produced at the boundary only.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "bridge")]
pub enum BridgeError {
    /// The input is valid for its source system but outside this bridge domain.
    #[diagnostic(code = "out-of-domain")]
    OutOfDomain {
        /// What the bridge requires from its input.
        reason: String,
        /// Canonical text of the rejected term, when the failure concerns one.
        term: Option<String>,
    },
    /// No registered bridge connects the two systems.
    #[diagnostic(code = "unregistered")]
    Unregistered {
        /// Source system.
        from: String,
        /// Target system.
        to: String,
    },
    /// An underlying capability failed while applying the bridge.
    #[diagnostic(transparent)]
    Other(GogError),
}

impl BridgeError {
    /// Creates an out-of-domain failure that does not name a term.
    pub fn out_of_domain(reason: impl Into<String>) -> Self {
        Self::OutOfDomain { reason: reason.into(), term: None }
    }

    /// Creates an out-of-domain failure about one rejected term.
    pub fn term_out_of_domain(term: impl Into<String>, reason: impl Into<String>) -> Self {
        Self::OutOfDomain { reason: reason.into(), term: Some(term.into()) }
    }

    /// Legacy code carried by the transitional [`GogError`] boundary.
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::OutOfDomain { .. } => ErrorCode::BridgeOutOfDomain,
            Self::Unregistered { .. } => ErrorCode::BridgeUnregistered,
            Self::Other(inner) => inner.code,
        }
    }
}

impl From<BridgeError> for GogError {
    fn from(error: BridgeError) -> Self {
        if let BridgeError::Other(inner) = error {
            return inner;
        }
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

impl From<GogError> for BridgeError {
    fn from(error: GogError) -> Self {
        Self::Other(error)
    }
}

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
    /// Machine-readable preservation claim.
    pub relation: String,
}

/// Machine-readable preservation claim of one bridge.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Preservation {
    /// The bridge preserves the ordinal value and its order on its domain.
    Ordinal,
    /// The bridge produces a construction image without an order claim.
    Image,
}

impl Preservation {
    /// Parses the documented wire spelling.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "ordinal" => Some(Preservation::Ordinal),
            "image" => Some(Preservation::Image),
            _ => None,
        }
    }

    /// Canonical wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Preservation::Ordinal => "ordinal",
            Preservation::Image => "image",
        }
    }
}

/// Declared preservation of one registered bridge.
///
/// A bridge without a declaration grants no ordinal claim. Every entry below
/// is an explicit decision, not a default.
pub fn preservation(id: &str) -> Option<Preservation> {
    match id {
        "nat-to-cnf" | "cnf-to-nat" | "cnf-to-veblen" | "veblen-to-cnf" | "cnf-to-bocf" | "bocf-to-cnf"
        | "cnf-to-mocf" | "mocf-to-cnf" | "hydra-to-cnf" | "cnf-to-hydra" | "goodstein-to-cnf"
        | "cnf-to-goodstein" | "veblen-to-mocf" | "mocf-to-veblen" | "veblen-to-bocf" | "bocf-to-veblen"
        | "nat-to-bms" | "bms-to-nat" | "bms-to-cnf" | "cnf-to-bms" => Some(Preservation::Ordinal),
        "pss-to-bocf" => Some(Preservation::Image),
        _ => None,
    }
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
            relation: preservation(self.id).map_or("none", Preservation::as_str).to_string(),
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
        id: "cnf-to-mocf",
        version: "1",
        from: "cnf",
        to: "mocf",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Rewrites each omega power as the Madore principal ω^β with the same exponent.",
    },
    BridgeMeta {
        id: "mocf-to-cnf",
        version: "1",
        from: "mocf",
        to: "cnf",
        domain: "Madore terms whose principals are all ω^β with no Ω, Ω^n or ψ principal",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Reads each Madore ω^β principal as a Cantor normal form omega power with the converted exponent.",
    },
    BridgeMeta {
        id: "hydra-to-cnf",
        version: "1",
        from: "hydra",
        to: "cnf",
        domain: "Kirby–Paris hydras below epsilon-zero",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Reads a node's child forest as the sum of ω raised to the ordinal of each child.",
    },
    BridgeMeta {
        id: "cnf-to-hydra",
        version: "1",
        from: "cnf",
        to: "hydra",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Turns each Cantor component ω^β·c into c canonical child subtrees of ordinal β.",
    },
    BridgeMeta {
        id: "goodstein-to-cnf",
        version: "1",
        from: "goodstein",
        to: "cnf",
        domain: "hereditary base representations below epsilon-zero",
        preserves: "the ordinal rank and its order below epsilon-zero",
        description: "Reads the base annotation as omega and keeps the hereditary digits as Cantor coefficients.",
    },
    BridgeMeta {
        id: "cnf-to-goodstein",
        version: "1",
        from: "cnf",
        to: "goodstein",
        domain: "Cantor normal form terms whose maximum coefficient is below the base limit",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Chooses the least base above every coefficient and pairs it with the term.",
    },
    BridgeMeta {
        id: "veblen-to-mocf",
        version: "1",
        from: "veblen",
        to: "mocf",
        domain: "finite Veblen indices; indices 0 and 1 accept a φ_0-only argument below ε₀, indices k≥2 a finite argument",
        preserves: "the ordinal value and its order on that fragment",
        description: "Uses φ_0(β)=ω^β, φ_1(β)=ψ(β) and φ_k(n)=ψ(Ω^{k-1}·(n+1)) for k≥2.",
    },
    BridgeMeta {
        id: "mocf-to-veblen",
        version: "1",
        from: "mocf",
        to: "veblen",
        domain: "sums of ψ(β) and ω^γ with β,γ below ε₀; ψ also accepts uniform finite Ω-power sums; bare Ω, Ω^n and mixed arguments are excluded",
        preserves: "the ordinal value and its order on that fragment",
        description: "Maps ω^γ to φ_0(γ), ψ(β) below ε₀ to φ_1(β), and ψ(Ω^{k-1}·(n+1)) to φ_k(n) for k≥2.",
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
    BridgeMeta {
        id: "bms-to-cnf",
        version: "1",
        from: "bms",
        to: "cnf",
        domain: "canonical height-one Primitive Sequence forms",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Assigns each column an omega at the nesting depth of its value, using the PrSS isomorphism of Fish's primitive-sequence analyzer.",
    },
    BridgeMeta {
        id: "cnf-to-bms",
        version: "1",
        from: "cnf",
        to: "bms",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Builds the canonical primitive sequence by reading each omega power as a block and shifting its exponent sequence up by one.",
    },
    BridgeMeta {
        id: "pss-to-bocf",
        version: "1",
        from: "pss",
        to: "bocf",
        domain: "reduced pair sequences whose recursive P components are reduced and whose Buchholz image is standard",
        preserves: "the section 7.3 Buchholz image; no ordinal-order comparison is claimed for the reduced fragment",
        description: "Translates a reduced pair sequence by Trans and Mark from section 7.3; components that need the section 6.5 reduction map are rejected.",
    },
];

/// Whether a bridge may be used for an ordinal-order comparison.
///
/// `pss-to-bocf` is registered as a translation: the source proves the image is
/// a Buchholz term and that fundamental sequences descend, but it does not
/// prove that the native lexicographic order on the wider reduced fragment is
/// reflected by the image order. The bridge is therefore available to `convert`
/// but not to `compare` or the CNF-valued derivation layer.
pub fn preserves_order(bridge: &BridgeMeta) -> bool {
    preservation(bridge.id) == Some(Preservation::Ordinal)
}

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
pub fn nat_to_cnf(value: &NatTerm) -> std::result::Result<Cnf, BridgeError> {
    let number = value.to_u64().ok_or_else(|| {
        BridgeError::term_out_of_domain(value.as_str(), "the value does not fit the finite Cantor coefficient domain")
    })?;
    Ok(Cnf::finite(number))
}

/// Converts a finite Cantor normal form term to a finite integer.
pub fn cnf_to_nat(value: &Cnf) -> std::result::Result<NatTerm, BridgeError> {
    if value.terms.iter().any(|term| !term.exp.is_zero()) {
        return Err(BridgeError::term_out_of_domain(
            value.display(),
            "the bridge cnf-to-nat only accepts terms with no omega power of positive exponent",
        ));
    }
    let number = value.terms.first().map_or(0, |term| term.coeff);
    Ok(NatTerm::parse(&number.to_string()).map_err(GogError::from)?)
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
pub fn nat_to_bms(value: &NatTerm) -> std::result::Result<bms::Matrix, BridgeError> {
    let number = value.to_u64().ok_or_else(|| {
        BridgeError::term_out_of_domain(value.as_str(), "the value does not fit the finite BMS ordinal domain")
    })?;
    if number > MAX_BMS_FINITE_COLUMNS {
        return Err(BridgeError::term_out_of_domain(
            value.as_str(),
            format!("`{number}` exceeds the {MAX_BMS_FINITE_COLUMNS}-column limit of the zero-row BMS fragment"),
        ));
    }
    let count = usize::try_from(number)
        .map_err(|_| BridgeError::out_of_domain("the column count does not fit the platform index size"))?;
    Ok(bms::Matrix { columns: vec![Vec::new(); count] })
}

/// Reads the finite ordinal value of a zero-row BMS matrix.
pub fn bms_to_nat(value: &bms::Matrix) -> std::result::Result<NatTerm, BridgeError> {
    let number = bms_finite_value(value).ok_or_else(|| {
        BridgeError::term_out_of_domain(
            value.display(),
            "the bridge bms-to-nat only accepts zero-row matrices whose columns are all empty",
        )
    })?;
    Ok(NatTerm::parse(&number.to_string()).map_err(GogError::from)?)
}

/// Extracts the height-one column values of a BMS matrix, where an empty column is 0.
fn height_one_values(value: &bms::Matrix) -> std::result::Result<Vec<i64>, BridgeError> {
    if value.columns.iter().any(|column| column.len() > 1) {
        return Err(BridgeError::term_out_of_domain(
            value.display(),
            "the bridge bms-to-cnf only accepts height-one matrices; taller columns have no registered ordinal value",
        ));
    }
    Ok(value.columns.iter().map(|column| i64::from(column.first().copied().unwrap_or(0))).collect())
}

/// Renders a primitive-sequence value list in matrix syntax for diagnostics.
fn display_prss(values: &[i64]) -> String {
    values.iter().map(|value| format!("({value})")).collect()
}

/// Ordinal text for the postfix of `sequence` starting at the split column.
///
/// Port of `primseq`/`prim` from <https://github.com/kyodaisuu/primseq>.
fn prss_ordinal_text(sequence: &[i64]) -> String {
    let standard = bms::standardize_values(sequence);
    let last = standard.len() - 1;
    let mut split = 0usize;
    let mut count = String::new();
    let mut split_found = false;
    for index in (0..=last).rev() {
        if standard[index] != standard[last] {
            split = index;
            count = (last - index).to_string();
            split_found = true;
            break;
        }
    }
    if !split_found && standard[0] == standard[last] {
        return (last + 1).to_string();
    }
    prss_prim_text(&standard[..=split], standard[split + 1], count)
}

fn prss_prim_text(sequence: &[i64], pivot: i64, mut ordinal: String) -> String {
    if sequence[sequence.len() - 1] < pivot {
        ordinal = if ordinal == "1" {
            "w".to_string()
        } else if ordinal.contains('+') || ordinal.contains('^') {
            format!("w^({ordinal})")
        } else {
            format!("w^{ordinal}")
        };
        if sequence.len() == 1 {
            return ordinal;
        }
        return prss_prim_text(&sequence[..sequence.len() - 1], sequence[sequence.len() - 1], ordinal);
    }
    let mut split = 0usize;
    for index in (0..sequence.len()).rev() {
        if sequence[index] == pivot {
            split = index;
            break;
        }
    }
    ordinal = format!("{}+{}", prss_ordinal_text(&sequence[split..]), ordinal);
    if split == 0 {
        return ordinal;
    }
    prss_prim_text(&sequence[..split], sequence[split], ordinal)
}

/// Converts the canonical height-one form of a primitive sequence to Cantor normal form.
///
/// The ordinal assignment is the PrSS isomorphism of Fish's analyzer: each column
/// is an omega at the nesting depth of its value. Non-canonical matrices are
/// rejected instead of collapsed, so the bridge stays strictly order-preserving.
pub fn bms_to_cnf(value: &bms::Matrix) -> std::result::Result<Cnf, BridgeError> {
    let values = height_one_values(value)?;
    if values.is_empty() {
        return Ok(Cnf::finite(0));
    }
    let standard = bms::standardize_values(&values);
    if standard != values {
        return Err(BridgeError::term_out_of_domain(
            value.display(),
            format!(
                "the matrix is not the canonical primitive-sequence form; its canonical form is {}",
                display_prss(&standard)
            ),
        ));
    }
    let text = prss_ordinal_text(&standard).replace('w', "ω");
    googology_ordinal::cnf::parse(&text).map_err(|error| {
        BridgeError::Other(GogError::new(
            ErrorCode::Internal,
            format!("the primitive-sequence ordinal `{text}` is not a Cantor normal form: {error}"),
        ))
    })
}

/// Longest primitive sequence produced by the inverse bridge.
pub const MAX_PRSS_COLUMNS: usize = 100_000;

/// Converts a Cantor normal form term below epsilon-zero to its canonical primitive sequence.
pub fn cnf_to_bms(value: &Cnf) -> std::result::Result<bms::Matrix, BridgeError> {
    let values = cnf_to_prss_values(value)?;
    if values.is_empty() {
        return Ok(bms::Matrix::zero());
    }
    let text = display_prss(&values);
    bms::parse(&text).map_err(|error| {
        BridgeError::Other(GogError::new(
            ErrorCode::Internal,
            format!("the inverse primitive sequence `{text}` is not a standard height-one form: {error}"),
        ))
    })
}

fn cnf_to_prss_values(value: &Cnf) -> std::result::Result<Vec<i64>, BridgeError> {
    let mut values = Vec::new();
    for term in &value.terms {
        let block = if term.exp.is_zero() {
            vec![0i64]
        } else {
            let mut block = vec![0i64];
            block.extend(cnf_to_prss_values(&term.exp)?.into_iter().map(|value| value + 1));
            block
        };
        let count = usize::try_from(term.coeff)
            .map_err(|_| BridgeError::out_of_domain("the Cantor coefficient does not fit the platform index size"))?;
        let added = block.len().saturating_mul(count);
        if values.len().saturating_add(added) > MAX_PRSS_COLUMNS {
            return Err(BridgeError::out_of_domain(format!(
                "the inverse primitive sequence exceeds the {MAX_PRSS_COLUMNS}-column limit"
            )));
        }
        for _ in 0..count {
            values.extend(block.iter().copied());
        }
    }
    Ok(values)
}

/// Embeds a Cantor normal form term below epsilon-zero into Veblen normal form.
pub fn cnf_to_veblen(value: &Cnf) -> std::result::Result<veblen::Veblen, BridgeError> {
    let mut terms = Vec::new();
    for term in &value.terms {
        let exponent = cnf_to_veblen(&term.exp)?;
        let principal = veblen::phi(veblen::Veblen::zero(), exponent);
        let count = usize::try_from(term.coeff).ok().filter(|count| *count <= 100_000).ok_or_else(|| {
            BridgeError::Other(GogError::new(ErrorCode::VeblenTooLarge, "the Cantor coefficient is too large to embed"))
        })?;
        for _ in 0..count {
            terms.extend(principal.terms.iter().cloned());
        }
    }
    Ok(veblen::Veblen::normalized(terms))
}

/// Extracts a Cantor normal form term from a phi_0-only Veblen normal form.
pub fn veblen_to_cnf(value: &veblen::Veblen) -> std::result::Result<Cnf, BridgeError> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        if !principal.index.is_zero() {
            return Err(BridgeError::term_out_of_domain(
                value.display(),
                "the bridge veblen-to-cnf only accepts principal terms with index zero",
            ));
        }
        terms.push(googology_ordinal::cnf::Term { exp: Box::new(veblen_to_cnf(&principal.arg)?), coeff: 1 });
    }
    Ok(Cnf::normalized(terms)?)
}

/// Embeds a Cantor normal form term below epsilon-zero into Buchholz form.
pub fn cnf_to_bocf(value: &Cnf) -> std::result::Result<bocf::Bocf, BridgeError> {
    let mut terms = Vec::new();
    for term in &value.terms {
        let exponent = cnf_to_bocf(&term.exp)?;
        let principal = bocf::psi(bocf::Subscript::Finite(0), exponent);
        let count = usize::try_from(term.coeff).ok().filter(|count| *count <= 100_000).ok_or_else(|| {
            BridgeError::Other(GogError::new(ErrorCode::BocfTooLarge, "the Cantor coefficient is too large to embed"))
        })?;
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
pub fn veblen_to_bocf(value: &veblen::Veblen) -> std::result::Result<bocf::Bocf, BridgeError> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        let index = principal.index.finite_value().ok_or_else(|| {
            BridgeError::term_out_of_domain(value.display(), "the bridge veblen-to-bocf requires a finite Veblen index")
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
                            BridgeError::Other(GogError::new(
                                ErrorCode::BocfTooLarge,
                                "the finite Veblen argument is too large to materialize",
                            ))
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
            BridgeError::term_out_of_domain(value.display(), "indices above one require a finite Veblen second argument")
        })?;
        let index = u32::try_from(index).ok().filter(|index| *index <= 10_000).ok_or_else(|| {
            BridgeError::Other(GogError::new(ErrorCode::BocfTooLarge, "the Veblen index is too large to materialize"))
        })?;
        let copies = argument
            .checked_add(1)
            .and_then(|count| usize::try_from(count).ok())
            .filter(|count| *count <= 100_000)
            .ok_or_else(|| {
                BridgeError::Other(GogError::new(
                    ErrorCode::BocfTooLarge,
                    "the finite Veblen argument is too large to materialize",
                ))
            })?;
        let power = omega_power(index);
        let mut argument_terms = Vec::new();
        for _ in 0..copies {
            argument_terms.extend(power.terms.iter().cloned());
        }
        terms.extend(bocf::psi(bocf::Subscript::Finite(0), bocf::Bocf::normalized(argument_terms)).terms);
    }
    let result = bocf::Bocf::normalized(terms);
    if !result.is_standard() {
        return Err(BridgeError::term_out_of_domain(
            value.display(),
            "the Veblen term has no standard Buchholz image in this fragment",
        ));
    }
    Ok(result)
}

/// Embeds finite-index Veblen principals into Madore ψ form.
pub fn veblen_to_mocf(value: &veblen::Veblen) -> std::result::Result<mocf::Mocf, BridgeError> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        let index = principal
            .index
            .finite_value()
            .ok_or_else(|| BridgeError::term_out_of_domain(value.display(), "veblen-to-mocf requires a finite Veblen index"))?;
        let psi_argument = if index == 0 {
            // φ_0(β) = ω^β, so β is the exponent of one Madore ω principal.
            let beta = cnf_to_mocf(&veblen_to_cnf(&principal.arg)?)?;
            terms.push(mocf::Principal::OmegaExp(Box::new(beta)));
            continue;
        } else if index == 1 {
            // φ_1(β) = ε_β = ψ(β) on the declared β < ε₀ fragment.
            cnf_to_mocf(&veblen_to_cnf(&principal.arg)?)?
        } else {
            let n = principal.arg.finite_value().ok_or_else(|| {
                BridgeError::term_out_of_domain(value.display(), "indices above one require a finite Veblen argument")
            })?;
            let height = u32::try_from(index - 1).map_err(|_| {
                BridgeError::Other(GogError::new(
                    ErrorCode::MocfTooLarge,
                    "the Veblen index is too large for the Madore Ω-power",
                ))
            })?;
            let copies =
                n.checked_add(1).and_then(|count| usize::try_from(count).ok()).filter(|count| *count <= 100_000).ok_or_else(
                    || {
                        BridgeError::Other(GogError::new(
                            ErrorCode::MocfTooLarge,
                            "the finite Veblen argument is too large to materialize",
                        ))
                    },
                )?;
            let power = if height == 1 {
                mocf::Mocf::principal(mocf::Principal::Omega)
            } else {
                mocf::Mocf::principal(mocf::Principal::OmegaPower(height))
            };
            let mut argument_terms = Vec::new();
            for _ in 0..copies {
                argument_terms.extend(power.terms.iter().cloned());
            }
            mocf::Mocf::normalized(argument_terms)
        };
        terms.push(mocf::Principal::Psi(Box::new(psi_argument)));
    }
    let result = mocf::Mocf::normalized(terms);
    if !result.is_standard() {
        return Err(BridgeError::term_out_of_domain(value.display(), "the Veblen term has no standard Madore image"));
    }
    Ok(result)
}

/// Embeds the supported countable Madore terms into finite-index Veblen form.
pub fn mocf_to_veblen(value: &mocf::Mocf) -> std::result::Result<veblen::Veblen, BridgeError> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        let converted = match principal {
            mocf::Principal::OmegaExp(exponent) => {
                let cnf = mocf_to_cnf(exponent)?;
                veblen::phi(veblen::Veblen::zero(), cnf_to_veblen(&cnf)?)
            }
            mocf::Principal::Psi(argument) => {
                if let Some(beta) = below_epsilon_zero(argument)? {
                    veblen::phi(veblen::Veblen::one(), beta)
                } else {
                    let (height, copies) = uniform_omega_power_sum(argument).ok_or_else(|| {
                        BridgeError::term_out_of_domain(
                            value.display(),
                            "ψ(β) needs β below epsilon-zero or a uniform finite sum of Ω powers",
                        )
                    })?;
                    if height < 1 || copies == 0 {
                        return Err(BridgeError::term_out_of_domain(value.display(), "the Ω-power sum has no Veblen index"));
                    }
                    let index = u64::from(height) + 1;
                    let n = copies - 1;
                    veblen::phi(veblen::Veblen::finite(index)?, veblen::Veblen::finite(n)?)
                }
            }
            mocf::Principal::Omega | mocf::Principal::OmegaPower(_) => {
                return Err(BridgeError::term_out_of_domain(
                    value.display(),
                    "mocf-to-veblen excludes the uncountable Ω and Ω^n principals",
                ));
            }
        };
        terms.extend(converted.terms);
    }
    Ok(veblen::Veblen::normalized(terms))
}

fn below_epsilon_zero(value: &mocf::Mocf) -> std::result::Result<Option<veblen::Veblen>, BridgeError> {
    match mocf_to_cnf(value) {
        Ok(cnf) => Ok(Some(cnf_to_veblen(&cnf)?)),
        Err(BridgeError::OutOfDomain { .. }) => Ok(None),
        Err(error) => Err(error),
    }
}

fn uniform_omega_power_sum(value: &mocf::Mocf) -> Option<(u32, u64)> {
    if value.terms.is_empty() {
        return Some((0, 0));
    }
    let mut copies = 0u64;
    let mut height = None;
    for principal in &value.terms {
        let principal_height = match principal {
            mocf::Principal::Omega => 1,
            mocf::Principal::OmegaPower(height) if *height >= 2 => *height,
            _ => return None,
        };
        if *height.get_or_insert(principal_height) != principal_height {
            return None;
        }
        copies = copies.checked_add(1)?;
    }
    Some((height.unwrap_or(0), copies))
}

/// Embeds a `ψ_0` Buchholz term into Veblen form on the declared fragment.
///
/// An elementary argument maps through CNF as `φ_0(β)`. A non-elementary
/// argument made of `ψ_1` principals with elementary arguments denotes
/// `ψ_0(Ω·γ)` and maps to `φ_1(γ)` when `γ` is infinite and to `φ_1(γ-1)`
/// when `γ` is a finite successor. A uniform finite sum of one `Ω`-power chain
/// maps as `ψ_0(Ω^k·m) = φ_k(m-1)` for `k ≥ 2`.
pub fn bocf_to_veblen(value: &bocf::Bocf) -> std::result::Result<veblen::Veblen, BridgeError> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        if principal.nu != bocf::Subscript::Finite(0) {
            return Err(BridgeError::term_out_of_domain(
                value.display(),
                "the bridge bocf-to-veblen only accepts psi_0 principals",
            ));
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
                return Err(BridgeError::term_out_of_domain(
                    value.display(),
                    "the bridge bocf-to-veblen requires ψ_1 principals with elementary arguments or a uniform Ω-power chain",
                ));
            }
            let index = omega_power_index(&argument.terms[0]).ok_or_else(|| {
                BridgeError::term_out_of_domain(
                    value.display(),
                    "the bridge bocf-to-veblen requires an argument built from one Ω-power chain",
                )
            })?;
            let copies = u64::try_from(argument.terms.len()).map_err(|_| {
                BridgeError::Other(GogError::new(ErrorCode::BocfTooLarge, "the finite Ω-power sum is too large"))
            })?;
            let beta = veblen::Veblen::finite(copies - 1)?;
            veblen::phi(veblen::Veblen::finite(u64::from(index))?, beta)
        };
        terms.extend(converted.terms);
    }
    Ok(veblen::Veblen::normalized(terms))
}

/// Extracts a Cantor normal form term from a `ψ_0`-only Buchholz term.
pub fn bocf_to_cnf(value: &bocf::Bocf) -> std::result::Result<Cnf, BridgeError> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        if principal.nu != bocf::Subscript::Finite(0) {
            return Err(BridgeError::term_out_of_domain(
                value.display(),
                "the bridge bocf-to-cnf only accepts psi_0-only terms",
            ));
        }
        terms.push(googology_ordinal::cnf::Term { exp: Box::new(bocf_to_cnf(&principal.arg)?), coeff: 1 });
    }
    Ok(Cnf::normalized(terms)?)
}

/// Embeds a Cantor normal form term below epsilon-zero into Madore form.
///
/// Every Cantor principal `ω^β` is already the Madore principal `ω^β`, so the
/// rewrite is term-by-term and preserves the ordinal.
pub fn cnf_to_mocf(value: &Cnf) -> std::result::Result<mocf::Mocf, BridgeError> {
    let mut terms = Vec::new();
    for term in &value.terms {
        let exponent = cnf_to_mocf(&term.exp)?;
        let principal = mocf::Principal::OmegaExp(Box::new(exponent));
        let count = usize::try_from(term.coeff).ok().filter(|count| *count <= 100_000).ok_or_else(|| {
            BridgeError::Other(GogError::new(ErrorCode::MocfTooLarge, "the Cantor coefficient is too large to embed"))
        })?;
        for _ in 0..count {
            terms.push(principal.clone());
        }
    }
    let result = mocf::Mocf::normalized(terms);
    if !result.is_standard() {
        return Err(BridgeError::term_out_of_domain(
            value.display(),
            "the Cantor term has no standard Madore normal form below epsilon-zero",
        ));
    }
    Ok(result)
}

/// Extracts a Cantor normal form term from the pure `ω^β` fragment of Madore form.
///
/// The bridge accepts exactly the terms below epsilon-zero: no `Ω`, no finite
/// `Ω^n` and no `ψ` principal, at any exponent depth.
pub fn mocf_to_cnf(value: &mocf::Mocf) -> std::result::Result<Cnf, BridgeError> {
    let mut terms = Vec::new();
    for principal in &value.terms {
        let exponent = match principal {
            mocf::Principal::OmegaExp(exponent) => exponent,
            mocf::Principal::Omega | mocf::Principal::OmegaPower(_) | mocf::Principal::Psi(_) => {
                return Err(BridgeError::term_out_of_domain(
                    value.display(),
                    "the bridge mocf-to-cnf only accepts ω^β principals; Ω, Ω^n and ψ have no Cantor normal form",
                ));
            }
        };
        terms.push(googology_ordinal::cnf::Term { exp: Box::new(mocf_to_cnf(exponent)?), coeff: 1 });
    }
    Ok(Cnf::normalized(terms)?)
}

/// Converts a Kirby–Paris hydra to its exact Cantor normal form ordinal.
pub fn hydra_to_cnf(value: &hydra::Hydra) -> std::result::Result<Cnf, BridgeError> {
    Ok(value.to_cnf())
}

/// Converts a Cantor normal form term below epsilon-zero to its canonical hydra.
pub fn cnf_to_hydra(value: &Cnf) -> std::result::Result<hydra::Hydra, BridgeError> {
    Ok(hydra::Hydra::from_cnf(value)?)
}

/// Converts a hereditary base representation to its ordinal rank.
pub fn goodstein_to_cnf(value: &goodstein::Goodstein) -> std::result::Result<Cnf, BridgeError> {
    Ok(value.to_cnf())
}

/// Converts a Cantor normal form term to a hereditary base representation.
///
/// The least base above every coefficient is chosen; terms whose coefficients
/// do not fit the base limit are rejected.
pub fn cnf_to_goodstein(value: &Cnf) -> std::result::Result<goodstein::Goodstein, BridgeError> {
    let base = goodstein::least_base(value).ok_or_else(|| {
        BridgeError::Other(GogError::new(
            ErrorCode::GoodsteinTooLarge,
            format!("no base below the {} limit accepts every coefficient", goodstein::MAX_BASE),
        ))
    })?;
    Ok(goodstein::Goodstein::new(base, value.clone())?)
}

/// Translates a reduced pair sequence into a Buchholz term.
///
/// This is `Trans` from section 7.3 without the section 6.5 reduction map.
/// Terms whose recursive `P` components are not reduced, or whose image is not
/// a standard Buchholz term, are rejected as out of domain.
pub fn pss_to_bocf(value: &pss::Pss) -> std::result::Result<bocf::Bocf, BridgeError> {
    pss_trans::trans(value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use googology_types::diagnostic::Diagnostic as _;

    #[test]
    fn nat_to_cnf_preserves_finite_values() {
        let nat = NatTerm::parse("42").unwrap();
        assert_eq!(nat_to_cnf(&nat).unwrap().display(), "42");
    }

    #[test]
    fn cnf_to_nat_rejects_omega_terms() {
        let cnf = googology_ordinal::cnf::parse("ω + 1").unwrap();
        assert_eq!(GogError::from(cnf_to_nat(&cnf).unwrap_err()).code, ErrorCode::BridgeOutOfDomain);
    }

    #[test]
    fn bridge_failures_carry_structured_params() {
        let cnf = googology_ordinal::cnf::parse("ω + 1").unwrap();
        let error = cnf_to_nat(&cnf).unwrap_err();
        assert_eq!(error.code(), "bridge/out-of-domain");
        let params = error.params();
        assert!(
            params["reason"].as_str().is_some_and(|reason| reason.contains("omega power")),
            "the reason is not structured: {params}"
        );
        assert_eq!(params["term"], serde_json::json!("ω + 1"));

        let converted = GogError::from(error);
        assert_eq!(converted.code, ErrorCode::BridgeOutOfDomain);
        let report = converted.diagnostic.expect("the boundary keeps the structured params");
        assert_eq!(report.params["term"], serde_json::json!("ω + 1"));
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
        let matrix = googology_rewrite::bms::parse("(0)(1)").unwrap();
        assert_eq!(GogError::from(bms_to_nat(&matrix).unwrap_err()).code, ErrorCode::BridgeOutOfDomain);
        assert_eq!(bms_finite_value(&matrix), None);
    }

    fn prss_matrix(values: &[i64]) -> bms::Matrix {
        bms::parse(&display_prss(values)).unwrap()
    }

    #[test]
    fn canonicalizes_primitive_sequences_like_the_analyzer() {
        for (input, expected) in [
            (vec![0, 0, 1], vec![0, 1]),
            (vec![0, 1, 0, 0, 1], vec![0, 1, 0, 1]),
            (vec![0, 0, 0, 1, 1, 1], vec![0, 1, 1, 1]),
            (vec![0, 1, 2, 1, 2, 3], vec![0, 1, 2, 3]),
            (vec![0, 1, 2, 3, 4, 2], vec![0, 1, 2, 3, 4, 2]),
        ] {
            assert_eq!(bms::standardize_values(&input), expected, "normalization failed for {:?}", input);
        }
    }

    #[test]
    fn assigns_the_ordinals_of_the_reference_analyzer() {
        for (values, expected) in [
            (vec![0, 0, 0, 0, 0], "5"),
            (vec![0, 1, 2], "ω^ω"),
            (vec![0, 1, 0, 1, 2], "ω^ω"),
            (vec![0, 1, 2, 1, 2, 3], "ω^ω^ω"),
            (vec![0, 0, 0, 1, 1, 1], "ω^3"),
            (vec![0, 1, 2, 3, 4], "ω^ω^ω^ω"),
            (vec![0, 1, 2, 2, 1], "ω^(ω^2 + 1)"),
            (vec![0, 1, 2, 3, 4, 2], "ω^(ω^(ω^ω + 1))"),
            (vec![0, 1, 2, 1, 2, 1, 2], "ω^(ω·3)"),
        ] {
            let text = prss_ordinal_text(&values).replace('w', "ω");
            let parsed = googology_ordinal::cnf::parse(&text).unwrap();
            assert_eq!(parsed.display(), expected, "ordinal failed for {:?}", values);
        }
    }

    #[test]
    fn rejects_non_canonical_matrices_instead_of_collapsing_them() {
        let matrix = bms::Matrix { columns: vec![vec![0], vec![0], vec![1]] };
        let error = GogError::from(bms_to_cnf(&matrix).unwrap_err());
        assert_eq!(error.code, ErrorCode::BridgeOutOfDomain);
        assert!(error.message.contains("canonical"), "{}", error.message);
        assert_eq!(bms_to_cnf(&bms::parse("(0)(1)(2)(1)").unwrap()).unwrap().display(), "ω^(ω + 1)");
    }

    fn canonical_sequences(max_length: usize) -> Vec<Vec<i64>> {
        fn extend(sequence: &mut Vec<i64>, length: usize, out: &mut Vec<Vec<i64>>) {
            if sequence.len() == length {
                out.push(sequence.clone());
                return;
            }
            let limit = sequence.last().map_or(0, |value| value + 1);
            for value in 0..=limit {
                sequence.push(value);
                extend(sequence, length, out);
                sequence.pop();
            }
        }
        let mut sequences = Vec::new();
        for length in 1..=max_length {
            let mut sequence = vec![0];
            extend(&mut sequence, length, &mut sequences);
        }
        sequences.into_iter().filter(|values| bms::standardize_values(values) == *values).collect()
    }

    #[test]
    fn primitive_sequence_ordinals_preserve_the_lexicographic_order() {
        let canonical = canonical_sequences(7);
        let matrices: Vec<bms::Matrix> = canonical.iter().map(|values| prss_matrix(values)).collect();
        let ordinals: Vec<Cnf> = matrices.iter().map(|matrix| bms_to_cnf(matrix).unwrap()).collect();

        for left in 0..canonical.len() {
            for right in 0..canonical.len() {
                assert_eq!(
                    matrices[left].compare(&matrices[right]),
                    ordinals[left].compare(&ordinals[right]),
                    "order mismatch for {:?} and {:?}",
                    canonical[left],
                    canonical[right]
                );
            }
        }
    }

    #[test]
    fn inverts_the_primitive_sequence_ordinal() {
        for (text, expected) in [
            ("0", "0"),
            ("1", "()"),
            ("3", "()()()"),
            ("ω", "(0)(1)"),
            ("ω·2", "(0)(1)(0)(1)"),
            ("ω^2", "(0)(1)(1)"),
            ("ω^ω", "(0)(1)(2)"),
            ("ω^(ω + 1)", "(0)(1)(2)(1)"),
            ("ω^(ω^2)", "(0)(1)(2)(2)"),
            ("ω^ω + 1", "(0)(1)(2)(0)"),
        ] {
            let cnf = googology_ordinal::cnf::parse(text).unwrap();
            assert_eq!(cnf_to_bms(&cnf).unwrap().display(), expected, "inverse failed for {text}");
        }
    }

    #[test]
    fn primitive_sequences_round_trip_through_cantor_normal_form() {
        for values in canonical_sequences(7) {
            let matrix = prss_matrix(&values);
            let ordinal = bms_to_cnf(&matrix).unwrap();
            let rebuilt = cnf_to_bms(&ordinal).unwrap();
            assert_eq!(rebuilt.display(), matrix.display(), "round trip failed for {:?}", values);
            assert_eq!(bms_to_cnf(&rebuilt).unwrap().display(), ordinal.display(), "ordinal changed for {:?}", values);
        }
    }

    #[test]
    fn cnf_and_veblen_round_trip_below_epsilon_zero() {
        let cnf = googology_ordinal::cnf::parse("ω^2 + ω·2 + 7").unwrap();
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
        let cnf = googology_ordinal::cnf::parse("ω^2 + ω·2 + 7").unwrap();
        let buchholz = cnf_to_bocf(&cnf).unwrap();
        assert_eq!(buchholz.display(), "ψ_0(2) + ψ_0(1) + ψ_0(1) + 7");
        assert_eq!(bocf_to_cnf(&buchholz).unwrap().display(), "ω^2 + ω·2 + 7");
    }

    #[test]
    fn cnf_and_mocf_round_trip_below_epsilon_zero() {
        let cnf = googology_ordinal::cnf::parse("ω^2 + ω·2 + 7").unwrap();
        let madore = cnf_to_mocf(&cnf).unwrap();
        assert_eq!(madore.display(), "ω^(2) + ω + ω + 7");
        assert_eq!(mocf_to_cnf(&madore).unwrap().display(), "ω^2 + ω·2 + 7");
        for text in ["0", "1", "ω^(ω^2 + 1) + ω^ω", "ω^(ω + 1)·3"] {
            let cnf = googology_ordinal::cnf::parse(text).unwrap();
            let madore = cnf_to_mocf(&cnf).unwrap();
            assert_eq!(mocf_to_cnf(&madore).unwrap().display(), cnf.display(), "round trip failed for {text}");
        }
    }

    #[test]
    fn mocf_to_cnf_rejects_principals_above_epsilon_zero() {
        for text in ["ψ(0)", "Ω", "Ω^2", "ω^(Ω + 1)"] {
            let value = mocf::parse(text).unwrap();
            assert_eq!(GogError::from(mocf_to_cnf(&value).unwrap_err()).code, ErrorCode::BridgeOutOfDomain, "accepted {text}");
        }
    }

    #[test]
    fn veblen_and_mocf_round_trip_on_the_declared_fragment() {
        for text in [
            "0",
            "3",
            "φ(0,1)",
            "φ(0,2)",
            "φ(0,ω)",
            "φ(0,φ(0,2)+1)",
            "φ(1,0)",
            "φ(1,3)",
            "φ(1,ω)",
            "φ(1,ω+1)",
            "φ(1,ω+ω)",
            "φ(2,0)",
            "φ(2,2)",
            "φ(3,0)",
            "φ(4,1)",
            "φ(2,0) + φ(1,0) + ω + 3",
        ] {
            let veblen = veblen::parse(text).unwrap();
            let mocf = veblen_to_mocf(&veblen).unwrap_or_else(|error| panic!("convert {text}: {error}"));
            assert!(mocf.is_standard(), "non-standard image for {text}: {}", mocf.display());
            let back = mocf_to_veblen(&mocf).unwrap_or_else(|error| panic!("convert back {text}: {error}"));
            assert_eq!(back.display(), veblen.display(), "round trip failed for {text} through {}", mocf.display());
        }
        assert_eq!(veblen_to_mocf(&veblen::parse("φ(0,2)").unwrap()).unwrap().display(), "ω^(2)");
        assert_eq!(veblen_to_mocf(&veblen::parse("φ(1,3)").unwrap()).unwrap().display(), "ψ(3)");
        assert_eq!(veblen_to_mocf(&veblen::parse("φ(2,2)").unwrap()).unwrap().display(), "ψ(Ω + Ω + Ω)");
        assert_eq!(veblen_to_mocf(&veblen::parse("φ(4,1)").unwrap()).unwrap().display(), "ψ(Ω^3 + Ω^3)");
    }

    #[test]
    fn mocf_and_veblen_round_trip_countable_sums() {
        for text in ["1", "ω", "ω^2 + ω + 3", "ψ(0)", "ψ(ω+1)", "ψ(Ω) + ψ(0) + ω + 2", "ψ(Ω^2+Ω^2) + ψ(1)"] {
            let mocf = mocf::parse(text).unwrap();
            let veblen = mocf_to_veblen(&mocf).unwrap_or_else(|error| panic!("convert {text}: {error}"));
            let back = veblen_to_mocf(&veblen).unwrap_or_else(|error| panic!("convert back {text}: {error}"));
            assert_eq!(back.display(), mocf.display(), "round trip failed for {text} through {}", veblen.display());
        }
    }

    #[test]
    fn veblen_mocf_bridges_preserve_order_across_kinds() {
        let chain = [
            "φ(0,0)",
            "φ(0,1)",
            "φ(0,2)",
            "φ(0,ω)",
            "φ(1,0)",
            "φ(1,1)",
            "φ(1,ω)",
            "φ(1,ω+1)",
            "φ(2,0)",
            "φ(2,1)",
            "φ(2,2)",
            "φ(3,0)",
            "φ(3,1)",
            "φ(4,0)",
            "φ(4,1)",
        ];
        let images: Vec<mocf::Mocf> = chain.iter().map(|text| veblen_to_mocf(&veblen::parse(text).unwrap()).unwrap()).collect();
        for pair in images.windows(2) {
            assert_eq!(
                pair[0].compare(&pair[1]),
                std::cmp::Ordering::Less,
                "order changed between images {} and {}",
                pair[0].display(),
                pair[1].display()
            );
        }
    }

    #[test]
    fn veblen_mocf_bridges_reject_their_complement() {
        for text in ["φ(ω,0)", "φ(2,ω)", "φ(1,φ(0,ω))"] {
            let result = veblen_to_mocf(&veblen::parse(text).unwrap());
            if text == "φ(1,φ(0,ω))" {
                // This argument is φ_0-only and therefore belongs to index 1.
                assert!(result.is_ok(), "{text} should be accepted");
            } else {
                assert_eq!(
                    GogError::from(result.unwrap_err()).code,
                    ErrorCode::BridgeOutOfDomain,
                    "{text} should be outside the bridge"
                );
            }
        }
        for text in ["Ω", "Ω^2", "ω^(Ω+1)", "ψ(Ω+1)", "ψ(Ω^2+Ω)", "ψ(Ω^2+Ω) + ω"] {
            assert_eq!(
                GogError::from(mocf_to_veblen(&mocf::parse(text).unwrap()).unwrap_err()).code,
                ErrorCode::BridgeOutOfDomain,
                "{text} should be outside the bridge"
            );
        }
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
                GogError::from(veblen_to_bocf(&veblen::parse(text).unwrap()).unwrap_err()).code,
                ErrorCode::BridgeOutOfDomain,
                "{text} should be outside the bridge"
            );
        }
        for text in ["ψ_0(ψ_1(0)+1)", "ψ_1(0)"] {
            assert_eq!(
                GogError::from(bocf_to_veblen(&bocf::parse(text).unwrap()).unwrap_err()).code,
                ErrorCode::BridgeOutOfDomain,
                "{text} should be outside the bridge"
            );
        }
    }

    #[test]
    fn cnf_and_hydra_round_trip_below_epsilon_zero() {
        for (text, expected) in [
            ("0", "()"),
            ("1", "(())"),
            ("3", "(()()())"),
            ("ω", "((()))"),
            ("ω·2", "((())(()))"),
            ("ω^2", "((()()))"),
            ("ω^ω", "(((())))"),
            ("ω^ω + ω^2·3 + 4", "(((()))(()())(()())(()())()()()())"),
        ] {
            let cnf = googology_ordinal::cnf::parse(text).unwrap();
            let hydra = cnf_to_hydra(&cnf).unwrap();
            assert_eq!(hydra.display(), expected, "inverse failed for {text}");
            assert_eq!(hydra_to_cnf(&hydra).unwrap(), cnf, "round trip failed for {text}");
        }
    }

    #[test]
    fn hydra_bridges_preserve_order() {
        use std::cmp::Ordering;
        let chain = ["(())", "((()))", "((()()))", "(((())))"];
        let converted: Vec<Cnf> = chain.iter().map(|text| hydra_to_cnf(&hydra::parse(text).unwrap()).unwrap()).collect();
        for pair in converted.windows(2) {
            assert_eq!(pair[0].compare(&pair[1]), Ordering::Less, "order changed in {chain:?}");
        }
    }

    #[test]
    fn goodstein_and_cnf_round_trip_below_epsilon_zero() {
        for text in ["0", "1", "2", "ω", "ω·2 + 1", "ω^2", "ω^ω", "ω^ω + ω^2·3 + 4"] {
            let cnf = googology_ordinal::cnf::parse(text).unwrap();
            let goodstein = cnf_to_goodstein(&cnf).unwrap();
            assert_eq!(goodstein_to_cnf(&goodstein).unwrap(), cnf, "round trip failed for {text}");
            assert_eq!(goodstein.to_cnf(), cnf);
        }
    }

    #[test]
    fn goodstein_bridges_preserve_order() {
        use std::cmp::Ordering;
        let terms = ["g[2](0)", "g[2](1)", "g[2](ω)", "g[3](ω + 1)", "g[2](ω^ω)"];
        let converted: Vec<Cnf> =
            terms.iter().map(|text| goodstein_to_cnf(&goodstein::parse(text).unwrap()).unwrap()).collect();
        for pair in converted.windows(2) {
            assert_eq!(pair[0].compare(&pair[1]), Ordering::Less, "order changed in {terms:?}");
        }
    }

    #[test]
    fn every_bridge_has_a_registered_reasoning_rule() {
        for bridge in BRIDGES {
            let id = format!("bridge/{}@{}", bridge.id, bridge.version);
            assert!(rules::RULES.iter().any(|rule| rule.id == id), "the bridge table entry {id} has no reasoning rule");
        }
    }

    #[test]
    fn bocf_to_cnf_rejects_omega_terms() {
        let value = googology_ordinal::bocf::parse("ψ_0(ψ_1(0))").unwrap();
        assert_eq!(GogError::from(bocf_to_cnf(&value).unwrap_err()).code, ErrorCode::BridgeOutOfDomain);
    }

    #[test]
    fn veblen_to_cnf_rejects_epsilon_terms() {
        let veblen = googology_ordinal::veblen::parse("φ(1,0)").unwrap();
        assert_eq!(GogError::from(veblen_to_cnf(&veblen).unwrap_err()).code, ErrorCode::BridgeOutOfDomain);
    }
}
