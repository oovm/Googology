//! Rule metadata and reasoning records.
//!
//! Every conclusion names the rules that produced it. A rule is versioned and
//! declares its domain and the relation it preserves. Parsing or expanding a
//! notation never implies that a cross-system rule exists.

use serde::Serialize;

/// A rule as exposed to callers.
#[derive(Debug, Clone, Serialize)]
pub struct RuleReference {
    /// Stable rule id, including the version suffix.
    pub id: String,
    /// Version of the rule.
    pub version: String,
    /// Declared applicability domain.
    pub domain: String,
    /// Relation or value the rule preserves.
    pub preserves: String,
}

/// One step in a derivation.
#[derive(Debug, Clone, Serialize)]
pub struct ReasoningStep {
    /// Rule id used by this step.
    pub rule: String,
    /// Short statement of what happened.
    pub statement: String,
    /// Optional detail, such as the compared exponents.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

/// Why a judgement is undecided or not applicable.
#[derive(Debug, Clone, Serialize)]
pub struct Reason {
    /// Stable reason code, usually a failure code.
    pub code: String,
    /// Technical explanation.
    pub message: String,
}

impl Reason {
    /// Creates a reason from an error code and message.
    pub fn new(code: &str, message: impl Into<String>) -> Self {
        Self { code: code.to_string(), message: message.into() }
    }
}

/// Static rule metadata.
#[derive(Debug, Clone, Serialize)]
pub struct RuleMeta {
    /// Stable rule id.
    pub id: &'static str,
    /// Notation system or bridge that owns the rule.
    pub system: &'static str,
    /// Rule version.
    pub version: &'static str,
    /// Applicability domain.
    pub domain: &'static str,
    /// Preserved relation or value.
    pub preserves: &'static str,
    /// One-sentence description.
    pub description: &'static str,
}

impl RuleMeta {
    /// Converts metadata into a reference embedded in reports.
    pub fn reference(&self) -> RuleReference {
        RuleReference {
            id: self.id.to_string(),
            version: self.version.to_string(),
            domain: self.domain.to_string(),
            preserves: self.preserves.to_string(),
        }
    }
}

/// All rules implemented by this build.
pub const RULES: &[RuleMeta] = &[
    RuleMeta {
        id: "nat/decimal@1",
        system: "nat",
        version: "1",
        domain: "non-negative finite integers written in decimal",
        preserves: "the finite integer value",
        description: "Parses and normalizes decimal integers without a magnitude limit below the representation cap.",
    },
    RuleMeta {
        id: "nat/size-order@1",
        system: "nat",
        version: "1",
        domain: "non-negative finite integers",
        preserves: "the natural-number order",
        description: "Compares finite integers by digit count and lexicographic magnitude.",
    },
    RuleMeta {
        id: "nat/finite-ordinal@1",
        system: "nat",
        version: "1",
        domain: "non-negative finite integers",
        preserves: "the finite ordinal value",
        description: "Interprets a finite integer as the corresponding finite ordinal.",
    },
    RuleMeta {
        id: "nat/normalize@1",
        system: "nat",
        version: "1",
        domain: "decimal finite integers",
        preserves: "the finite integer value",
        description: "Strips leading zeroes and prints the canonical decimal form.",
    },
    RuleMeta {
        id: "cnf/syntax@1",
        system: "cnf",
        version: "1",
        domain: "Cantor normal form expressions below epsilon-zero",
        preserves: "the denoted ordinal",
        description: "Parses sums of omega powers with finite coefficients and normalizes them into descending exponent order.",
    },
    RuleMeta {
        id: "cnf/order@1",
        system: "cnf",
        version: "1",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the ordinal order below epsilon-zero",
        description: "Compares exponents first, then coefficients, in descending Cantor normal form.",
    },
    RuleMeta {
        id: "cnf/fundamental-sequence@1",
        system: "cnf",
        version: "1",
        domain: "limit ordinals in Cantor normal form below epsilon-zero",
        preserves: "cofinality of the fundamental sequence",
        description: "Uses the standard fundamental sequences for successor and limit exponents below epsilon-zero.",
    },
    RuleMeta {
        id: "cnf/ordinal-value@1",
        system: "cnf",
        version: "1",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the denoted ordinal",
        description: "Reports the normalized term itself as the exact ordinal value.",
    },
    RuleMeta {
        id: "cnf/normalize@1",
        system: "cnf",
        version: "1",
        domain: "Cantor normal form expressions below epsilon-zero",
        preserves: "the denoted ordinal",
        description: "Drops zero terms, merges equal exponents and sorts exponents downwards.",
    },
    RuleMeta {
        id: "bms/syntax@1",
        system: "bms",
        version: "1",
        domain: "BM4 height-one standard forms",
        preserves: "the matrix term",
        description: "Parses parenthesized columns, enforces the 0-prefixed step-at-most-one standard form, removes all-zero bottom rows and rejects taller matrices.",
    },
    RuleMeta {
        id: "bms/order@1",
        system: "bms",
        version: "1",
        domain: "BM4 height-one standard forms",
        preserves: "the BM4 lexicographic notation order on the declared subdomain",
        description: "Compares matrices lexicographically with columns compared lexicographically.",
    },
    RuleMeta {
        id: "bms/ordinal-value@1",
        system: "bms",
        version: "1",
        domain: "zero-row BM4 matrices, whose columns are all empty",
        preserves: "the finite ordinal value",
        description: "Reads a zero-row matrix as the finite ordinal given by its column count.",
    },
    RuleMeta {
        id: "bms/ordinal-value@2",
        system: "bms",
        version: "2",
        domain: "canonical height-one Primitive Sequence forms",
        preserves: "the ordinal value below epsilon-zero",
        description: "Converts the canonical primitive sequence to Cantor normal form and reads that value.",
    },
    RuleMeta {
        id: "bms/fundamental-sequence@1",
        system: "bms",
        version: "1",
        domain: "BM4 height-one standard forms with a 0-parent on the last column",
        preserves: "the BM4 expansion relation A[n] <= A",
        description: "Applies Definition 1.1 of the BM4 formalization, restricted to height one.",
    },
    RuleMeta {
        id: "bms/normalize@1",
        system: "bms",
        version: "1",
        domain: "BM4 height-one standard forms",
        preserves: "the matrix term",
        description: "Removes all-zero bottom rows and prints the canonical parenthesized form.",
    },
    RuleMeta {
        id: "veblen/syntax@1",
        system: "veblen",
        version: "1",
        domain: "binary Veblen normal form below the small Veblen ordinal",
        preserves: "the Veblen term",
        description: "Parses finite sums of φ_index(arg), including the documented phi, omega and epsilon spellings.",
    },
    RuleMeta {
        id: "veblen/order@1",
        system: "veblen",
        version: "1",
        domain: "binary Veblen normal form below the small Veblen ordinal",
        preserves: "the ordinal order on the declared normal form",
        description: "Compares principal terms by the binary Veblen comparison rule and sums lexicographically.",
    },
    RuleMeta {
        id: "veblen/fundamental-sequence@1",
        system: "veblen",
        version: "1",
        domain: "limit terms in binary Veblen normal form",
        preserves: "the fundamental-sequence relation below the small Veblen ordinal",
        description: "Uses the standard fixed-point iteration for successor indices and argument expansion for limit indices.",
    },
    RuleMeta {
        id: "veblen/ordinal-value@1",
        system: "veblen",
        version: "1",
        domain: "binary Veblen normal form below the small Veblen ordinal",
        preserves: "the denoted ordinal",
        description: "Interprets the normal form directly as an ordinal below the small Veblen ordinal.",
    },
    RuleMeta {
        id: "veblen/normalize@1",
        system: "veblen",
        version: "1",
        domain: "binary Veblen normal form below the small Veblen ordinal",
        preserves: "the Veblen term",
        description: "Sorts principal terms and collapses φ_α(β) to β when β is a principal fixed point of φ_α.",
    },
    RuleMeta {
        id: "bocf/syntax@1",
        system: "bocf",
        version: "1",
        domain: "Buchholz ψ terms with ν ≤ ω, finite sums and the constants 0, 1 and Ω_ν",
        preserves: "the Buchholz term",
        description: "Parses ψ_ν(α), Ω_ν, sums and finite numerals for finite subscripts and the limit subscript ω.",
    },
    RuleMeta {
        id: "bocf/normalize@1",
        system: "bocf",
        version: "1",
        domain: "Buchholz ψ terms with ν ≤ ω",
        preserves: "the denoted ordinal",
        description: "Sorts principal terms, groups finite units and accepts only arguments that lie in their own closure C_ν(α).",
    },
    RuleMeta {
        id: "bocf/order@1",
        system: "bocf",
        version: "1",
        domain: "standard Buchholz ψ terms with ν ≤ ω",
        preserves: "the ordinal order on the standard-form fragment",
        description: "Compares principal terms by subscript and then by argument; sums compare lexicographically.",
    },
    RuleMeta {
        id: "bocf/fundamental-sequence@2",
        system: "bocf",
        version: "2",
        domain: "standard Buchholz ψ terms with ν ≤ ω and cofinality ω",
        preserves: "the fundamental-sequence relation of the six-rule Buchholz list",
        description: "Expands sums at the last principal, ψ_ω(0) to ψ_η(0), ψ_ν(β+1) to ψ_ν(β)·η, rule-5 arguments to ψ_ν(β[η]), and rule-6 cardinal arguments by iterating γ[η+1] = ψ_μ(β[γ[η]]). Terms of uncountable cofinality have no ω-indexed sequence.",
    },
    RuleMeta {
        id: "bocf/ordinal-value@1",
        system: "bocf",
        version: "1",
        domain: "standard Buchholz ψ terms with ν ≤ ω",
        preserves: "the denoted ordinal",
        description: "Interprets the normalized standard term directly as an ordinal.",
    },
    RuleMeta {
        id: "mocf/syntax@1",
        system: "mocf",
        version: "1",
        domain: "Madore ψ terms below ε_{Ω+1}",
        preserves: "the Madore term",
        description: "Parses sums of ω^β, Ω, finite Ω^n and ψ(β) in Unicode and ASCII spellings.",
    },
    RuleMeta {
        id: "mocf/normalize@1",
        system: "mocf",
        version: "1",
        domain: "Madore ψ terms below ε_{Ω+1}",
        preserves: "the denoted ordinal",
        description: "Sorts principal terms downwards and keeps only the source normal forms: β < ω^β, no positive finite Ω-multiple as an ω-exponent, and ψ(β) with β ∈ C(β).",
    },
    RuleMeta {
        id: "mocf/order@1",
        system: "mocf",
        version: "1",
        domain: "standard Madore ψ terms below ε_{Ω+1}",
        preserves: "the ordinal order on the standard-form fragment",
        description: "Compares Ω powers by height, ψ terms by the strictly increasing argument on standard forms, and ω powers by exponent; sums compare lexicographically.",
    },
    RuleMeta {
        id: "mocf/fundamental-sequence@1",
        system: "mocf",
        version: "1",
        domain: "standard Madore ψ terms below ε_{Ω+1}",
        preserves: "an increasing observation below the term",
        description: "Expands sums at the last principal, applies rules 2 and 3 to ω^β, rules 4, 5, 10 and 11 to ψ(β), and rules 7 and 8 to Ω^β at ordinal indices. Terms of cofinality Ω have no ω-indexed sequence and report not-applicable.",
    },
    RuleMeta {
        id: "mocf/ordinal-value@1",
        system: "mocf",
        version: "1",
        domain: "standard Madore ψ terms below ε_{Ω+1}",
        preserves: "the denoted ordinal",
        description: "Interprets the normalized standard term directly as a Madore ordinal.",
    },
    RuleMeta {
        id: "hydra/syntax@1",
        system: "hydra",
        version: "1",
        domain: "Kirby–Paris hydras written as parenthesized ordered trees",
        preserves: "the denoted ordinal below epsilon-zero",
        description: "Parses a root and its child forest, then canonicalizes the tree through its Cantor normal form.",
    },
    RuleMeta {
        id: "hydra/order@1",
        system: "hydra",
        version: "1",
        domain: "Kirby–Paris hydras below epsilon-zero",
        preserves: "the ordinal order below epsilon-zero",
        description: "Compares the exact Cantor normal form values of the two trees.",
    },
    RuleMeta {
        id: "hydra/step@1",
        system: "hydra",
        version: "1",
        domain: "non-zero Kirby–Paris hydras below epsilon-zero",
        preserves: "a strictly smaller ordinal value",
        description: "Chops the rightmost head and copies the parent subtree after removal the requested number of times after its parent.",
    },
    RuleMeta {
        id: "hydra/fundamental-sequence@1",
        system: "hydra",
        version: "1",
        domain: "limit hydras whose ordinal value is a limit below epsilon-zero",
        preserves: "the cofinal fundamental sequence of the ordinal value",
        description: "Expands the Cantor normal form ordinal at the index and converts the result back to the canonical hydra.",
    },
    RuleMeta {
        id: "hydra/ordinal-value@1",
        system: "hydra",
        version: "1",
        domain: "Kirby–Paris hydras below epsilon-zero",
        preserves: "the denoted ordinal",
        description: "Reports the Cantor normal form value of the canonical tree as the exact ordinal.",
    },
    RuleMeta {
        id: "hydra/normalize@1",
        system: "hydra",
        version: "1",
        domain: "Kirby–Paris hydras written as parenthesized ordered trees",
        preserves: "the denoted ordinal",
        description: "Rewrites the tree to the unique canonical tree produced by the inverse Cantor normal form map.",
    },
    RuleMeta {
        id: "goodstein/syntax@1",
        system: "goodstein",
        version: "1",
        domain: "hereditary base representations g[b](E) with b between 2 and 1000000 and every coefficient of E below b",
        preserves: "the represented natural number and the ordinal rank",
        description: "Parses the base and the hereditary exponent expression, then checks that every digit is below the base.",
    },
    RuleMeta {
        id: "goodstein/order@1",
        system: "goodstein",
        version: "1",
        domain: "hereditary base representations below epsilon-zero",
        preserves: "the ordinal order below epsilon-zero",
        description: "Compares the Cantor normal form ranks of the two hereditary representations.",
    },
    RuleMeta {
        id: "goodstein/ordinal-value@1",
        system: "goodstein",
        version: "1",
        domain: "hereditary base representations below epsilon-zero",
        preserves: "the ordinal rank",
        description: "Reports the Cantor normal form obtained by reading the base as omega.",
    },
    RuleMeta {
        id: "goodstein/normalize@1",
        system: "goodstein",
        version: "1",
        domain: "hereditary base representations g[b](E)",
        preserves: "the represented natural number and the ordinal rank",
        description: "Keeps the base annotation and the hereditary digits; the written form is already unique.",
    },
    RuleMeta {
        id: "goodstein/step@1",
        system: "goodstein",
        version: "1",
        domain: "non-zero hereditary base representations below epsilon-zero",
        preserves: "a strictly smaller ordinal rank",
        description: "Bumps the base by one, evaluates the heredity at the new base, subtracts one and rewrites the result in the new hereditary base.",
    },
    RuleMeta {
        id: "pss/syntax@1",
        system: "pss",
        version: "1",
        domain: "reduced pair sequences (RTPS): two-row columns satisfying conditions (A) and (B) of the cited PSS formalization",
        preserves: "the pair-sequence term",
        description: "Parses two-entry columns and rejects every term outside the reduced fragment instead of rewriting it.",
    },
    RuleMeta {
        id: "pss/order@1",
        system: "pss",
        version: "1",
        domain: "reduced pair sequences (RTPS)",
        preserves: "the lexicographic notation order on the declared fragment",
        description: "Compares columns lexicographically and then by length; no ordinal value is claimed for this fragment.",
    },
    RuleMeta {
        id: "pss/fundamental-sequence@1",
        system: "pss",
        version: "1",
        domain: "reduced pair sequences with a proper parent on the last column",
        preserves: "the expansion relation M[n] of section 5.3 of the source formalization",
        description: "Finds the highest positive row and its parent, then appends the shifted bad part the requested number of times; zero-like and one-column terms report not-applicable.",
    },
    RuleMeta {
        id: "pss/normalize@1",
        system: "pss",
        version: "1",
        domain: "reduced pair sequences (RTPS)",
        preserves: "the pair-sequence term",
        description: "Prints the canonical parenthesized columns; the written form is already unique.",
    },
    RuleMeta {
        id: "fgh/definition@1",
        system: "growth",
        version: "1",
        domain: "standard CNF, Buchholz, Madore or Veblen terms with a countable fundamental sequence at the finite observation index",
        preserves: "the fast-growing hierarchy value under this build's fundamental-sequence index convention",
        description: "Evaluates F_0(n)=n+1, F_{alpha+1}(n)=F_alpha^(n+1)(n) and F_lambda(n)=F_{lambda[n]}(n), using the term's own CNF, Buchholz, Madore or Veblen expansion at index n.",
    },
    RuleMeta {
        id: "hardy/definition@1",
        system: "growth",
        version: "1",
        domain: "standard CNF, Buchholz, Madore or Veblen terms with a countable fundamental sequence at the finite observation index",
        preserves: "the Hardy hierarchy value under this build's fundamental-sequence index convention",
        description: "Evaluates H_0(n)=n, H_{alpha+1}(n)=H_alpha(n+1) and H_lambda(n)=H_{lambda[n]}(n), using the term's own CNF, Buchholz, Madore or Veblen expansion at index n.",
    },
    RuleMeta {
        id: "sgh/definition@1",
        system: "growth",
        version: "1",
        domain: "standard CNF, Buchholz, Madore or Veblen terms with a countable fundamental sequence at the finite observation index",
        preserves: "the slow-growing hierarchy value under this build's fundamental-sequence index convention",
        description: "Evaluates G_0(n)=0, G_{alpha+1}(n)=G_alpha(n)+1 and G_lambda(n)=G_{lambda[n]}(n), using the term's own CNF, Buchholz, Madore or Veblen expansion at index n.",
    },
    RuleMeta {
        id: "bridge/hydra-to-cnf@1",
        system: "bridge",
        version: "1",
        domain: "Kirby–Paris hydras below epsilon-zero",
        preserves: "the ordinal value and its order",
        description: "Reads each node as the sum of ω raised to its child ordinals.",
    },
    RuleMeta {
        id: "bridge/cnf-to-hydra@1",
        system: "bridge",
        version: "1",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the ordinal value and its order",
        description: "Turns each Cantor component ω^β·c into c canonical child subtrees of ordinal β.",
    },
    RuleMeta {
        id: "bridge/goodstein-to-cnf@1",
        system: "bridge",
        version: "1",
        domain: "hereditary base representations below epsilon-zero",
        preserves: "the ordinal rank and its order",
        description: "Reads the base as omega, keeping the hereditary digits as Cantor coefficients.",
    },
    RuleMeta {
        id: "bridge/cnf-to-goodstein@1",
        system: "bridge",
        version: "1",
        domain: "Cantor normal form terms whose maximum coefficient is below 1000000",
        preserves: "the ordinal value and its order",
        description: "Chooses the least base above every coefficient and keeps the term as the hereditary rank.",
    },
    RuleMeta {
        id: "bridge/nat-to-cnf@1",
        system: "bridge",
        version: "1",
        domain: "non-negative finite integers",
        preserves: "the finite ordinal value and its order",
        description: "Embeds a finite integer into Cantor normal form as a finite ordinal.",
    },
    RuleMeta {
        id: "bridge/cnf-to-nat@1",
        system: "bridge",
        version: "1",
        domain: "Cantor normal form terms with no omega power of positive exponent",
        preserves: "the finite ordinal value and its order",
        description: "Extracts a finite integer from a finite Cantor normal form term.",
    },
    RuleMeta {
        id: "bridge/nat-to-bms@1",
        system: "bridge",
        version: "1",
        domain: "non-negative finite integers up to the zero-row column limit",
        preserves: "the finite ordinal value and its order",
        description: "Embeds a finite integer as a zero-row BM4 matrix with n empty columns.",
    },
    RuleMeta {
        id: "bridge/bms-to-nat@1",
        system: "bridge",
        version: "1",
        domain: "zero-row BM4 matrices, whose columns are all empty",
        preserves: "the finite ordinal value and its order",
        description: "Extracts the finite integer column count from a zero-row BM4 matrix.",
    },
    RuleMeta {
        id: "bridge/bms-to-cnf@1",
        system: "bridge",
        version: "1",
        domain: "canonical height-one Primitive Sequence forms, as normalized by Fish's analyzer",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Reads each column as an omega at the nesting depth of its value, following the PrSS isomorphism.",
    },
    RuleMeta {
        id: "bridge/cnf-to-bms@1",
        system: "bridge",
        version: "1",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Builds the canonical primitive sequence from the Cantor normal form by shifting each exponent sequence up one level.",
    },
    RuleMeta {
        id: "bridge/cnf-to-bocf@1",
        system: "bridge",
        version: "1",
        domain: "Cantor normal form terms",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Rewrites each omega power as ψ_0(exponent) using ψ_0(α) = ω^α below epsilon-zero.",
    },
    RuleMeta {
        id: "bridge/bocf-to-cnf@1",
        system: "bridge",
        version: "1",
        domain: "Buchholz terms using only ψ_0",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Rewrites each ψ_0 principal as an omega power with the converted exponent.",
    },
    RuleMeta {
        id: "bridge/cnf-to-mocf@1",
        system: "bridge",
        version: "1",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Rewrites each omega power as the Madore principal ω^β with the same exponent.",
    },
    RuleMeta {
        id: "bridge/mocf-to-cnf@1",
        system: "bridge",
        version: "1",
        domain: "Madore terms whose principals are all ω^β with no Ω, Ω^n or ψ principal",
        preserves: "the ordinal value and its order below epsilon-zero",
        description: "Reads each Madore ω^β principal as a Cantor normal form omega power with the converted exponent.",
    },
    RuleMeta {
        id: "bridge/cnf-to-veblen@1",
        system: "bridge",
        version: "1",
        domain: "Cantor normal form terms below epsilon-zero",
        preserves: "the ordinal value and its order",
        description: "Replaces each omega power by the φ_0 principal with the same exponent.",
    },
    RuleMeta {
        id: "bridge/veblen-to-cnf@1",
        system: "bridge",
        version: "1",
        domain: "Veblen terms whose principal indices are all zero",
        preserves: "the ordinal value and its order",
        description: "Extracts a Cantor normal form term from a φ_0-only Veblen normal form.",
    },
    RuleMeta {
        id: "bridge/veblen-to-bocf@1",
        system: "bridge",
        version: "1",
        domain: "Veblen principals with a finite index; indices 0 and 1 accept a φ_0-only second argument, higher indices a finite one",
        preserves: "the ordinal value and its order on that fragment",
        description: "Uses φ_0(β)=ψ_0(β), φ_1(β)=ψ_0(Ω·(1+β)) with ψ_1(γ)=Ω·ω^γ, and φ_{k+1}(β)=ψ_0(Ω^{k+1}(1+β)) for finite indices.",
    },
    RuleMeta {
        id: "bridge/bocf-to-veblen@1",
        system: "bridge",
        version: "1",
        domain: "ψ_0 principals whose argument is elementary, all-ψ_1 with elementary arguments, or a uniform finite Ω-power chain",
        preserves: "the ordinal value and its order on that fragment",
        description: "Rewrites an elementary argument as φ_0, ψ_1 principals as φ_1 with the recovered finite-or-infinite second argument, and a uniform Ω-power sum as φ_k.",
    },
    RuleMeta {
        id: "bridge/veblen-to-mocf@1",
        system: "bridge",
        version: "1",
        domain: "finite Veblen indices; indices 0 and 1 accept a φ_0-only argument below ε₀, indices k≥2 a finite argument",
        preserves: "the ordinal value and its order on that fragment",
        description: "Uses φ_0(β)=ω^β, φ_1(β)=ψ(β) and φ_k(n)=ψ(Ω^{k-1}·(n+1)) for k≥2.",
    },
    RuleMeta {
        id: "bridge/mocf-to-veblen@1",
        system: "bridge",
        version: "1",
        domain: "sums of ψ(β) and ω^γ with β,γ below ε₀; ψ also accepts uniform finite Ω-power sums; bare Ω, Ω^n and mixed arguments are excluded",
        preserves: "the ordinal value and its order on that fragment",
        description: "Maps ω^γ to φ_0(γ), ψ(β) below ε₀ to φ_1(β), and ψ(Ω^{k-1}·(n+1)) to φ_k(n) for k≥2.",
    },
    RuleMeta {
        id: "bridge/pss-to-bocf@1",
        system: "bridge",
        version: "1",
        domain: "reduced pair sequences whose recursive P components are reduced and whose Buchholz image is standard",
        preserves: "the section 7.3 Buchholz image; no ordinal-order comparison is claimed for the reduced fragment",
        description: "Applies Trans and Mark from section 7.3; components that need the section 6.5 reduction map are rejected.",
    },
];

/// Looks up a rule by id.
pub fn rule(id: &str) -> Option<&'static RuleMeta> {
    RULES.iter().find(|rule| rule.id == id)
}

/// Builds a reference, panicking only if the static registry is inconsistent.
pub fn reference(id: &str) -> RuleReference {
    rule(id).unwrap_or_else(|| panic!("unknown static rule id {id}")).reference()
}
