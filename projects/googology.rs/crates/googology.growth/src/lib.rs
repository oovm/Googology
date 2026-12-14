//! Fast-growing, Hardy and slow-growing hierarchies over the ordinal systems.
//!
//! The hierarchies are a derivation layer, not a notation: they consume the
//! standard CNF, Buchholz, Madore or Veblen terms and the fundamental
//! sequences that this build already implements. All use the same limit rule
//!
//! * `A_λ(n) = A_{λ[n]}(n)`
//!
//! where `λ[n]` is the observation at index `n` of the term's own system. They
//! differ on zero and successor:
//!
//! * fast-growing: `F_0(n) = n + 1`, `F_{α+1}(n) = F_α^{n+1}(n)`;
//! * Hardy: `H_0(n) = n`, `H_{α+1}(n) = H_α(n + 1)`;
//! * slow-growing: `G_0(n) = 0`, `G_{α+1}(n) = G_α(n) + 1`.
//!
//! Values are `u64`; overflow, excessive recursion depth and budget exhaustion
//! are reported instead of being truncated.

#![deny(missing_docs)]

pub mod rules;

use serde::{Deserialize, Serialize};

mod wire_u64 {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(value: &u64, serializer: S) -> std::result::Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(&value.to_string())
    }

    pub fn deserialize<'de, D>(deserializer: D) -> std::result::Result<u64, D::Error>
    where
        D: Deserializer<'de>,
    {
        let text = String::deserialize(deserializer)?;
        text.parse().map_err(serde::de::Error::custom)
    }
}

mod wire_option_u64 {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(value: &Option<u64>, serializer: S) -> std::result::Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        match value {
            Some(number) => serializer.serialize_str(&number.to_string()),
            None => serializer.serialize_none(),
        }
    }

    pub fn deserialize<'de, D>(deserializer: D) -> std::result::Result<Option<u64>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Option::<String>::deserialize(deserializer)?;
        value.map(|text| text.parse().map_err(serde::de::Error::custom)).transpose()
    }
}

use googology_ordinal::{
    bocf::{self, Bocf, FsOutcome as BocfOutcome},
    cnf::{self, Cnf, FsOutcome as CnfOutcome},
    mocf::{self, FsOutcome as MocfOutcome, Mocf},
    veblen::{self, FsOutcome as VeblenOutcome, Veblen},
};
use googology_types::{
    Diagnostic,
    budget::Budget,
    diagnostic::DiagnosticReport,
    error::{ErrorCode, GogError, Result},
    reasoning::{ReasoningStep, StepKind},
};

/// Maximum recursion depth of one evaluation.
///
/// The bound protects the native stack. Reaching it reports
/// `growth/too-deep`; it is not a claim about the hierarchy.
pub const MAX_DEPTH: u64 = 512;

/// Ordinal representation whose fundamental sequences feed one evaluation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Basis {
    /// Keep the input term's own representation.
    Native,
    /// Standard Cantor normal form.
    Cnf,
    /// Binary Veblen normal form.
    Veblen,
    /// Buchholz ψ normal form.
    Bocf,
    /// Madore ψ normal form.
    Mocf,
}

impl Basis {
    /// Stable identifier used in reports and requests.
    pub fn as_str(self) -> &'static str {
        match self {
            Basis::Native => "native",
            Basis::Cnf => "cnf",
            Basis::Veblen => "veblen",
            Basis::Bocf => "bocf",
            Basis::Mocf => "mocf",
        }
    }

    /// Parses the stable identifier.
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "native" => Some(Basis::Native),
            "cnf" => Some(Basis::Cnf),
            "veblen" => Some(Basis::Veblen),
            "bocf" => Some(Basis::Bocf),
            "mocf" => Some(Basis::Mocf),
            _ => None,
        }
    }
}

/// Hierarchy evaluated by the growth layer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hierarchy {
    /// Fast-growing hierarchy `F_α`.
    Fast,
    /// Hardy hierarchy `H_α`.
    Hardy,
    /// Slow-growing hierarchy `G_α`.
    Slow,
}

impl Hierarchy {
    /// Stable identifier used in reports and requests.
    pub fn as_str(self) -> &'static str {
        match self {
            Hierarchy::Fast => "fgh",
            Hierarchy::Hardy => "hardy",
            Hierarchy::Slow => "sgh",
        }
    }

    /// Parses the stable identifier.
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "fgh" => Some(Hierarchy::Fast),
            "hardy" => Some(Hierarchy::Hardy),
            "sgh" => Some(Hierarchy::Slow),
            _ => None,
        }
    }

    /// Rule that defines this hierarchy.
    pub fn rule_id(self) -> &'static str {
        match self {
            Hierarchy::Fast => "fgh/definition@1",
            Hierarchy::Hardy => "hardy/definition@1",
            Hierarchy::Slow => "sgh/definition@1",
        }
    }

    /// Function symbol used in reasoning details.
    fn symbol(self) -> &'static str {
        match self {
            Hierarchy::Fast => "F",
            Hierarchy::Hardy => "H",
            Hierarchy::Slow => "G",
        }
    }
}

/// Standard ordinal representation consumed by the derivation layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ordinal {
    /// Cantor normal form, used below epsilon-zero.
    Cnf(Cnf),
    /// Buchholz normal form, used beyond epsilon-zero.
    Bocf(Bocf),
    /// Madore psi normal form, used beyond epsilon-zero.
    Mocf(Mocf),
    /// Binary Veblen normal form.
    Veblen(Veblen),
}

impl Ordinal {
    /// Parses a term of the named ordinal system.
    pub fn parse(system: &str, text: &str) -> Result<Self> {
        match system {
            "cnf" => cnf::parse(text).map(Ordinal::Cnf).map_err(GogError::from),
            "veblen" => veblen::parse(text).map(Ordinal::Veblen).map_err(GogError::from),
            "bocf" => bocf::parse(text).map(Ordinal::Bocf).map_err(GogError::from),
            "mocf" => mocf::parse(text).map(Ordinal::Mocf).map_err(GogError::from),
            other => Err(GogError::new(
                ErrorCode::InputOutOfDomain,
                format!("`{other}` is not an ordinal representation accepted by the growth layer"),
            )),
        }
    }

    /// Canonical id of the representation.
    pub const fn system(&self) -> &'static str {
        match self {
            Ordinal::Cnf(_) => "cnf",
            Ordinal::Bocf(_) => "bocf",
            Ordinal::Mocf(_) => "mocf",
            Ordinal::Veblen(_) => "veblen",
        }
    }

    fn is_zero(&self) -> bool {
        match self {
            Ordinal::Cnf(term) => term.is_zero(),
            Ordinal::Bocf(term) => term.is_zero(),
            Ordinal::Mocf(term) => term.is_zero(),
            Ordinal::Veblen(term) => term.is_zero(),
        }
    }

    fn predecessor(&self) -> Option<Ordinal> {
        match self {
            Ordinal::Cnf(term) => term.predecessor().map(Ordinal::Cnf),
            Ordinal::Bocf(term) => term.predecessor().map(Ordinal::Bocf),
            Ordinal::Mocf(term) => term.predecessor().map(Ordinal::Mocf),
            Ordinal::Veblen(term) => term.predecessor().map(Ordinal::Veblen),
        }
    }

    /// Canonical text of the underlying ordinal term.
    pub fn display(&self) -> String {
        match self {
            Ordinal::Cnf(term) => term.display(),
            Ordinal::Bocf(term) => term.display(),
            Ordinal::Mocf(term) => term.display(),
            Ordinal::Veblen(term) => term.display(),
        }
    }

    fn expand(&self, index: u64, budget: &mut Budget, trace: &mut Vec<ReasoningStep>) -> Result<ExpandOutcome> {
        match self {
            Ordinal::Cnf(term) => match cnf::expand(term, index, budget, trace)? {
                CnfOutcome::Expanded(next) => Ok(ExpandOutcome::Expanded(Ordinal::Cnf(next))),
                CnfOutcome::NotApplicable(reason) => Ok(ExpandOutcome::NotApplicable(reason.message)),
            },
            Ordinal::Bocf(term) => match bocf::expand(term, index, budget, trace)? {
                BocfOutcome::Expanded(next) => Ok(ExpandOutcome::Expanded(Ordinal::Bocf(next))),
                BocfOutcome::NotApplicable(reason) => Ok(ExpandOutcome::NotApplicable(reason.message)),
            },
            Ordinal::Mocf(term) => match mocf::expand(term, index, budget, trace)? {
                MocfOutcome::Expanded(next) => Ok(ExpandOutcome::Expanded(Ordinal::Mocf(next))),
                MocfOutcome::NotApplicable(reason) => Ok(ExpandOutcome::NotApplicable(reason.message)),
            },
            Ordinal::Veblen(term) => match veblen::expand(term, index, budget, trace)? {
                VeblenOutcome::Expanded(next) => Ok(ExpandOutcome::Expanded(Ordinal::Veblen(next))),
                VeblenOutcome::NotApplicable(reason) => Ok(ExpandOutcome::NotApplicable(reason.message)),
            },
        }
    }

    /// Returns the Buchholz representation when the value uses that layer.
    pub fn as_bocf(&self) -> Option<&Bocf> {
        match self {
            Ordinal::Cnf(_) | Ordinal::Mocf(_) | Ordinal::Veblen(_) => None,
            Ordinal::Bocf(term) => Some(term),
        }
    }
}

enum ExpandOutcome {
    Expanded(Ordinal),
    NotApplicable(String),
}

/// Failure while evaluating one hierarchy.
///
/// Every variant owns its stable wire code and structured parameters; the
/// transitional [`GogError`] wrapper is produced at the boundary only.
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "growth")]
pub enum GrowthError {
    /// A hierarchy value left the `u64` range.
    #[diagnostic(code = "value-overflow")]
    ValueOverflow {
        /// Hierarchy symbol: `F`, `H` or `G`.
        hierarchy: String,
        /// Rule that overflowed: `zero` or `successor`.
        rule: String,
        /// Term being evaluated, when the rule is about a successor.
        term: Option<String>,
        /// Index passed to the hierarchy.
        index: u64,
    },
    /// The evaluation exceeded the recursion depth limit.
    #[diagnostic(code = "too-deep")]
    TooDeep {
        /// Highest accepted recursion depth.
        limit: u64,
        /// Depth reached.
        depth: u64,
    },
    /// A limit term has no fundamental sequence at this index.
    #[diagnostic(code = "no-fundamental-sequence")]
    NoFundamentalSequence {
        /// Term text.
        term: String,
        /// Index requested.
        index: u64,
        /// Detail reported by the notation.
        reason: String,
    },
    /// An underlying capability failed the evaluation.
    #[diagnostic(transparent)]
    Other(GogError),
}

impl GrowthError {
    /// Legacy code carried by the transitional [`GogError`] boundary.
    fn legacy_code(&self) -> ErrorCode {
        match self {
            Self::ValueOverflow { .. } => ErrorCode::GrowthValueOverflow,
            Self::TooDeep { .. } => ErrorCode::GrowthTooDeep,
            Self::NoFundamentalSequence { .. } => ErrorCode::GrowthNotApplicable,
            Self::Other(inner) => inner.code,
        }
    }
}

impl From<GrowthError> for GogError {
    fn from(error: GrowthError) -> Self {
        if let GrowthError::Other(inner) = error {
            return inner;
        }
        let report = DiagnosticReport::from(&error);
        let code = error.legacy_code();
        let message = error.to_string();
        GogError::new(code, message).with_diagnostic(report)
    }
}

impl From<GogError> for GrowthError {
    fn from(error: GogError) -> Self {
        Self::Other(error)
    }
}

/// Hard limit on the explicit evaluation stack.
pub const MAX_STACK: usize = 100_000;

/// One resumable evaluation frame.
#[derive(Debug, Clone)]
enum Frame {
    Eval {
        term: Ordinal,
        index: u64,
        depth: u64,
    },
    AddOne,
    Repeat {
        term: Ordinal,
        remaining: u64,
        next_depth: u64,
    },
}

/// One serialized frame of a resumable evaluation.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum FrameRecord {
    /// Evaluate a term at an index.
    Eval {
        /// Ordinal representation.
        system: String,
        /// Canonical term text.
        text: String,
        /// Index of this evaluation.
        #[serde(with = "wire_u64")]
        index: u64,
        /// Nesting depth of this evaluation.
        depth: u64,
    },
    /// Add one to the pending value.
    AddOne,
    /// Repeat one evaluation a fixed number of times.
    Repeat {
        /// Ordinal representation.
        system: String,
        /// Canonical term text.
        text: String,
        /// Evaluations still to run.
        #[serde(with = "wire_u64")]
        remaining: u64,
        /// Nesting depth of each evaluation.
        next_depth: u64,
    },
}

/// Serialized state of a growth evaluation that stopped before its value.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GrowthStateRecord {
    /// Hierarchy id.
    pub hierarchy: String,
    /// Representation of the original input.
    pub system: String,
    /// Original input text.
    pub input: String,
    /// Original observation index.
    #[serde(with = "wire_u64")]
    pub index: u64,
    /// Ordinal basis that ran.
    pub basis: String,
    /// Pending value, when a continuation waits for it.
    #[serde(default, with = "wire_option_u64", skip_serializing_if = "Option::is_none")]
    pub value: Option<u64>,
    /// Frames in stack order, bottom first.
    pub stack: Vec<FrameRecord>,
}

impl GrowthStateRecord {
    /// Whether this record still names work to do.
    pub fn is_empty(&self) -> bool {
        self.stack.is_empty() && self.value.is_none()
    }
}

/// Outcome of one bounded advance.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SessionOutcome {
    /// Work remains and the state can be advanced again.
    Running,
    /// The hierarchy value is final.
    Done(u64),
}

/// A resumable hierarchy evaluation with an explicit stack.
#[derive(Debug, Clone)]
pub struct GrowthSession {
    hierarchy: Hierarchy,
    system: String,
    input: String,
    index: u64,
    basis: String,
    stack: Vec<Frame>,
    value: Option<u64>,
}

impl GrowthSession {
    /// Starts an evaluation and records its metadata for a later resume.
    pub fn new(hierarchy: Hierarchy, term: &Ordinal, index: u64) -> Self {
        Self {
            hierarchy,
            system: term.system().to_string(),
            input: term.display(),
            index,
            basis: term.system().to_string(),
            stack: vec![Frame::Eval { term: term.clone(), index, depth: 0 }],
            value: None,
        }
    }

    /// Restores a session from its serialized state.
    pub fn from_record(record: &GrowthStateRecord) -> std::result::Result<Self, GrowthError> {
        let hierarchy = Hierarchy::parse(&record.hierarchy).ok_or_else(|| {
            GrowthError::Other(GogError::new(
                ErrorCode::InputOutOfDomain,
                format!("`{}` is not a registered hierarchy", record.hierarchy),
            ))
        })?;
        let mut stack = Vec::with_capacity(record.stack.len());
        for frame in &record.stack {
            stack.push(match frame {
                FrameRecord::Eval { system, text, index, depth } => Frame::Eval {
                    term: Ordinal::parse(system, text)?,
                    index: *index,
                    depth: *depth,
                },
                FrameRecord::AddOne => Frame::AddOne,
                FrameRecord::Repeat { system, text, remaining, next_depth } => Frame::Repeat {
                    term: Ordinal::parse(system, text)?,
                    remaining: *remaining,
                    next_depth: *next_depth,
                },
            });
        }
        Ok(Self {
            hierarchy,
            system: record.system.clone(),
            input: record.input.clone(),
            index: record.index,
            basis: record.basis.clone(),
            stack,
            value: record.value,
        })
    }

    /// Serializes the current state for another request.
    pub fn record(&self) -> GrowthStateRecord {
        GrowthStateRecord {
            hierarchy: self.hierarchy.as_str().to_string(),
            system: self.system.clone(),
            input: self.input.clone(),
            index: self.index,
            basis: self.basis.clone(),
            value: self.value,
            stack: self
                .stack
                .iter()
                .map(|frame| match frame {
                    Frame::Eval { term, index, depth } => FrameRecord::Eval {
                        system: term.system().to_string(),
                        text: term.display(),
                        index: *index,
                        depth: *depth,
                    },
                    Frame::AddOne => FrameRecord::AddOne,
                    Frame::Repeat { term, remaining, next_depth } => FrameRecord::Repeat {
                        system: term.system().to_string(),
                        text: term.display(),
                        remaining: *remaining,
                        next_depth: *next_depth,
                    },
                })
                .collect(),
        }
    }

    /// Runs at most `max_frames` frames.
    ///
    /// A budget failure leaves the current frame in place so the same state can
    /// be retried with another budget.
    pub fn advance(
        &mut self,
        budget: &mut Budget,
        trace: &mut Vec<ReasoningStep>,
        max_frames: usize,
    ) -> std::result::Result<SessionOutcome, GrowthError> {
        let mut processed = 0usize;
        while processed < max_frames {
            if let Some(value) = self.value.take() {
                match self.stack.pop() {
                    None => {
                        self.value = Some(value);
                        return Ok(SessionOutcome::Done(value));
                    }
                    Some(Frame::AddOne) => {
                        let next = value.checked_add(1).ok_or_else(|| GrowthError::ValueOverflow {
                            hierarchy: self.hierarchy.symbol().to_string(),
                            rule: "successor".to_string(),
                            term: None,
                            index: 0,
                        })?;
                        self.value = Some(next);
                    }
                    Some(Frame::Repeat { term, remaining, next_depth }) => {
                        if remaining == 0 {
                            self.value = Some(value);
                        } else {
                            if self.stack.len() + 2 > MAX_STACK {
                                return Err(GrowthError::TooDeep {
                                    limit: MAX_STACK as u64,
                                    depth: self.stack.len() as u64 + 2,
                                });
                            }
                            self.stack.push(Frame::Repeat { term: term.clone(), remaining: remaining - 1, next_depth });
                            self.stack.push(Frame::Eval { term, index: value, depth: next_depth });
                        }
                    }
                    Some(Frame::Eval { .. }) => {
                        return Err(GrowthError::Other(GogError::new(
                            ErrorCode::Internal,
                            "a pending value preceded an evaluation frame",
                        )));
                    }
                }
                processed += 1;
                continue;
            }

            let Some(frame) = self.stack.pop() else {
                return Err(GrowthError::Other(GogError::new(
                    ErrorCode::Internal,
                    "the growth stack emptied without a value",
                )));
            };
            if let Err(error) = budget.spend(1) {
                self.stack.push(frame);
                return Err(error.into());
            }
            let restore = frame.clone();
            if let Err(error) = self.step(frame, budget, trace) {
                self.stack.push(restore);
                return Err(error);
            }
            processed += 1;
        }
        Ok(SessionOutcome::Running)
    }

    fn step(
        &mut self,
        frame: Frame,
        budget: &mut Budget,
        trace: &mut Vec<ReasoningStep>,
    ) -> std::result::Result<(), GrowthError> {
        let Frame::Eval { term, index, depth } = frame else {
            return Err(GrowthError::Other(GogError::new(
                ErrorCode::Internal,
                "a continuation frame was processed as an evaluation",
            )));
        };
        if depth > MAX_DEPTH {
            return Err(GrowthError::TooDeep { limit: MAX_DEPTH, depth });
        }
        if term.is_zero() {
            let value = match self.hierarchy {
                Hierarchy::Fast => index.checked_add(1).ok_or_else(|| GrowthError::ValueOverflow {
                    hierarchy: self.hierarchy.symbol().to_string(),
                    rule: "zero".to_string(),
                    term: None,
                    index,
                })?,
                Hierarchy::Hardy => index,
                Hierarchy::Slow => 0,
            };
            trace.push(ReasoningStep::new(
                self.hierarchy.rule_id(),
                StepKind::Evaluate,
                serde_json::json!({
                    "hierarchy": self.hierarchy.symbol(),
                    "rule": "zero",
                    "index": index.to_string(),
                    "value": value.to_string(),
                }),
            ));
            self.value = Some(value);
            return Ok(());
        }
        if let Some(predecessor) = term.predecessor() {
            match self.hierarchy {
                Hierarchy::Fast => {
                    let repetitions = index.checked_add(1).ok_or_else(|| GrowthError::ValueOverflow {
                        hierarchy: self.hierarchy.symbol().to_string(),
                        rule: "successor".to_string(),
                        term: Some(term.display()),
                        index,
                    })?;
                    trace.push(ReasoningStep::new(
                        self.hierarchy.rule_id(),
                        StepKind::Evaluate,
                        serde_json::json!({
                            "hierarchy": self.hierarchy.symbol(),
                            "rule": "successor",
                            "term": term.display(),
                            "predecessor": predecessor.display(),
                            "index": index.to_string(),
                            "repetitions": repetitions.to_string(),
                        }),
                    ));
                    if self.stack.len() + 1 > MAX_STACK {
                        return Err(GrowthError::TooDeep { limit: MAX_STACK as u64, depth: self.stack.len() as u64 + 1 });
                    }
                    self.stack.push(Frame::Repeat { term: predecessor, remaining: repetitions, next_depth: depth + 1 });
                    self.value = Some(index);                }
                Hierarchy::Hardy => {
                    let next = index.checked_add(1).ok_or_else(|| GrowthError::ValueOverflow {
                        hierarchy: self.hierarchy.symbol().to_string(),
                        rule: "successor".to_string(),
                        term: Some(term.display()),
                        index,
                    })?;
                    trace.push(ReasoningStep::new(
                        self.hierarchy.rule_id(),
                        StepKind::Evaluate,
                        serde_json::json!({
                            "hierarchy": self.hierarchy.symbol(),
                            "rule": "successor",
                            "term": term.display(),
                            "predecessor": predecessor.display(),
                            "index": index.to_string(),
                            "next": next.to_string(),
                        }),
                    ));
                    if self.stack.len() + 1 > MAX_STACK {
                        return Err(GrowthError::TooDeep { limit: MAX_STACK as u64, depth: self.stack.len() as u64 + 1 });
                    }
                    self.stack.push(Frame::Eval { term: predecessor, index: next, depth: depth + 1 });
                }
                Hierarchy::Slow => {
                    trace.push(ReasoningStep::new(
                        self.hierarchy.rule_id(),
                        StepKind::Evaluate,
                        serde_json::json!({
                            "hierarchy": self.hierarchy.symbol(),
                            "rule": "successor",
                            "term": term.display(),
                            "predecessor": predecessor.display(),
                            "index": index.to_string(),
                        }),
                    ));
                    if self.stack.len() + 2 > MAX_STACK {
                        return Err(GrowthError::TooDeep {
                            limit: MAX_STACK as u64,
                            depth: self.stack.len() as u64 + 2,
                        });
                    }
                    self.stack.push(Frame::AddOne);
                    self.stack.push(Frame::Eval { term: predecessor, index, depth: depth + 1 });
                }
            }
            return Ok(());
        }
        let next = match term.expand(index, budget, trace)? {
            ExpandOutcome::Expanded(next) => next,
            ExpandOutcome::NotApplicable(detail) => {
                return Err(GrowthError::NoFundamentalSequence {
                    term: term.display(),
                    index,
                    reason: detail.to_string(),
                });
            }
        };
        trace.push(ReasoningStep::new(
            self.hierarchy.rule_id(),
            StepKind::Evaluate,
            serde_json::json!({
                "hierarchy": self.hierarchy.symbol(),
                "rule": "limit",
                "term": term.display(),
                "index": index.to_string(),
                "next": next.display(),
            }),
        ));
        if self.stack.len() + 1 > MAX_STACK {
            return Err(GrowthError::TooDeep { limit: MAX_STACK as u64, depth: self.stack.len() as u64 + 1 });
        }
        self.stack.push(Frame::Eval { term: next, index, depth: depth + 1 });
        Ok(())
    }
}

/// Evaluates `hierarchy` at a CNF `term` and `index`.
pub fn evaluate(
    hierarchy: Hierarchy,
    term: &Cnf,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> std::result::Result<u64, GrowthError> {
    evaluate_ordinal(hierarchy, &Ordinal::Cnf(term.clone()), index, budget, trace)
}

/// Evaluates `hierarchy` at a standard Buchholz `term` and `index`.
pub fn evaluate_bocf(
    hierarchy: Hierarchy,
    term: &Bocf,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> std::result::Result<u64, GrowthError> {
    evaluate_ordinal(hierarchy, &Ordinal::Bocf(term.clone()), index, budget, trace)
}

/// Evaluates `hierarchy` at a standard Madore `term` and `index`.
pub fn evaluate_mocf(
    hierarchy: Hierarchy,
    term: &Mocf,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> std::result::Result<u64, GrowthError> {
    evaluate_ordinal(hierarchy, &Ordinal::Mocf(term.clone()), index, budget, trace)
}

/// Evaluates `hierarchy` at a standard Veblen `term` and `index`.
pub fn evaluate_veblen(
    hierarchy: Hierarchy,
    term: &Veblen,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> std::result::Result<u64, GrowthError> {
    evaluate_ordinal(hierarchy, &Ordinal::Veblen(term.clone()), index, budget, trace)
}

/// Evaluates `hierarchy` at an [`Ordinal`] term and `index`.
pub fn evaluate_ordinal(
    hierarchy: Hierarchy,
    term: &Ordinal,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> std::result::Result<u64, GrowthError> {
    let mut session = GrowthSession::new(hierarchy, term, index);
    match session.advance(budget, trace, usize::MAX)? {
        SessionOutcome::Done(value) => Ok(value),
        SessionOutcome::Running => Err(GrowthError::Other(GogError::new(
            ErrorCode::Internal,
            "the growth evaluation stopped without a value",
        ))),
    }
}

#[cfg(test)]
mod tests {
    use googology_types::diagnostic::Diagnostic;

    use super::*;

    #[test]
    fn a_session_resumes_from_its_record() {
        let cases = [
            (Hierarchy::Fast, "cnf", "2", 2),
            (Hierarchy::Fast, "cnf", "ω", 0),
            (Hierarchy::Hardy, "cnf", "ω^2 + 1", 2),
            (Hierarchy::Slow, "cnf", "ω·2", 2),
            (Hierarchy::Hardy, "bocf", "ψ_0(1)", 2),
        ];
        for (hierarchy, system, text, index) in cases {
            let term = Ordinal::parse(system, text).unwrap();
            let mut full_budget = Budget::new(1_000_000);
            let mut full_trace = Vec::new();
            let expected = evaluate_ordinal(hierarchy, &term, index, &mut full_budget, &mut full_trace).unwrap();

            let mut session = GrowthSession::new(hierarchy, &term, index);
            let mut budget = Budget::new(1_000_000);
            let mut trace = Vec::new();
            let mut frames = 0usize;
            let actual = loop {
                let record = session.record();
                let mut restored = GrowthSession::from_record(&record).unwrap();
                match restored.advance(&mut budget, &mut trace, 1).unwrap() {
                    SessionOutcome::Done(value) => break value,
                    SessionOutcome::Running => session = restored,
                }
                frames += 1;
                assert!(frames < 1_000_000, "{hierarchy:?} {text} did not finish");
            };
            assert_eq!(actual, expected, "{hierarchy:?} {text}");
            assert_eq!(trace.len(), full_trace.len(), "{hierarchy:?} {text} trace length");
            assert_eq!(
                serde_json::to_value(&trace).unwrap(),
                serde_json::to_value(&full_trace).unwrap(),
                "{hierarchy:?} {text} trace"
            );
        }
    }

    #[test]
    fn evaluation_failures_own_their_codes_and_parameters() {        let term = bocf::parse("ψ_1(0)").unwrap();
        let error = evaluate_bocf(Hierarchy::Fast, &term, 5, &mut Budget::new(1_000), &mut Vec::new()).unwrap_err();
        assert_eq!(Diagnostic::code(&error), "growth/no-fundamental-sequence");
        assert_eq!(Diagnostic::params(&error)["term"], "ψ_1(0)");
        assert_eq!(Diagnostic::params(&error)["index"], 5);
        assert!(Diagnostic::params(&error)["reason"].is_string());

        let overflow = evaluate(Hierarchy::Fast, &Cnf::zero(), u64::MAX, &mut Budget::new(10), &mut Vec::new()).unwrap_err();
        assert_eq!(Diagnostic::code(&overflow), "growth/value-overflow");
        assert_eq!(Diagnostic::params(&overflow)["hierarchy"], "F");
        assert_eq!(Diagnostic::params(&overflow)["rule"], "zero");
        assert_eq!(Diagnostic::params(&overflow)["index"], u64::MAX);
        assert_eq!(Diagnostic::params(&overflow)["term"], serde_json::Value::Null);

        assert_eq!(GogError::from(error).code, ErrorCode::GrowthNotApplicable);
        assert_eq!(GogError::from(overflow).code, ErrorCode::GrowthValueOverflow);
    }

    fn value(hierarchy: Hierarchy, text: &str, index: u64) -> u64 {
        let term = cnf::parse(text).unwrap();
        evaluate(hierarchy, &term, index, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap()
    }

    fn bocf_value(hierarchy: Hierarchy, text: &str, index: u64) -> u64 {
        let term = bocf::parse(text).unwrap();
        evaluate_bocf(hierarchy, &term, index, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap()
    }

    fn mocf_value(hierarchy: Hierarchy, text: &str, index: u64) -> u64 {
        let term = mocf::parse(text).unwrap();
        evaluate_mocf(hierarchy, &term, index, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap()
    }

    fn veblen_value(hierarchy: Hierarchy, text: &str, index: u64) -> u64 {
        let term = veblen::parse(text).unwrap();
        evaluate_veblen(hierarchy, &term, index, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap()
    }

    #[test]
    fn buchholz_omega_uses_its_own_observation_convention() {
        // The Buchholz rules give omega[0] = 0 and omega[1] = 1. The engine
        // prefers a CNF image below epsilon-zero, so this direct Buchholz path
        // is only used for terms without a CNF image.
        assert_eq!(bocf_value(Hierarchy::Fast, "ψ_0(1)", 0), 1);
        assert_eq!(bocf_value(Hierarchy::Fast, "ψ_0(1)", 1), 3);
        assert_eq!(bocf_value(Hierarchy::Hardy, "ψ_0(1)", 1), 2);
        assert_eq!(bocf_value(Hierarchy::Slow, "ψ_0(1)", 1), 1);
    }

    #[test]
    fn buchholz_epsilon_zero_is_evaluated_beyond_cnf() {
        // epsilon-zero[0] = omega and omega[0] = 0 in the Buchholz rules.
        assert_eq!(bocf_value(Hierarchy::Fast, "ψ_0(ψ_1(0))", 0), 1);
        assert_eq!(bocf_value(Hierarchy::Hardy, "ψ_0(ψ_1(0))", 0), 0);
        assert_eq!(bocf_value(Hierarchy::Slow, "ψ_0(ψ_1(0))", 0), 0);
    }

    #[test]
    fn uncountable_buchholz_limits_report_no_fundamental_sequence() {
        let term = bocf::parse("ψ_1(0)").unwrap();
        let error = evaluate_bocf(Hierarchy::Fast, &term, 0, &mut Budget::new(1_000), &mut Vec::new()).unwrap_err();
        assert_eq!(GogError::from(error).code, ErrorCode::GrowthNotApplicable);
    }

    #[test]
    fn madore_epsilon_zero_and_higher_limits_are_evaluated() {
        // ψ(0) = epsilon-zero and ψ(0)[0] = 1 under rule 4.
        assert_eq!(mocf_value(Hierarchy::Fast, "ψ(0)", 0), 1);
        assert_eq!(mocf_value(Hierarchy::Hardy, "ψ(0)", 0), 1);
        assert_eq!(mocf_value(Hierarchy::Slow, "ψ(0)", 0), 1);
        // ψ(Ω)[0] = 1 under rule 11.
        assert_eq!(mocf_value(Hierarchy::Fast, "ψ(Ω)", 0), 1);
    }

    #[test]
    fn madore_uncountable_limits_report_no_fundamental_sequence() {
        let term = mocf::parse("Ω").unwrap();
        let error = evaluate_mocf(Hierarchy::Fast, &term, 3, &mut Budget::new(1_000), &mut Vec::new()).unwrap_err();
        assert_eq!(GogError::from(error).code, ErrorCode::GrowthNotApplicable);
    }

    #[test]
    fn veblen_fixed_points_are_evaluated_directly() {
        // φ(1,0) = epsilon-zero and φ(1,0)[0] = 1.
        assert_eq!(veblen_value(Hierarchy::Fast, "φ(1,0)", 0), 1);
        assert_eq!(veblen_value(Hierarchy::Hardy, "φ(1,0)", 0), 1);
        assert_eq!(veblen_value(Hierarchy::Slow, "φ(1,0)", 0), 1);
        // φ(2,0) = zeta-zero and φ(2,0)[0] = φ(1,0).
        assert_eq!(veblen_value(Hierarchy::Fast, "φ(2,0)", 0), 1);
    }

    #[test]
    fn fast_zero_rule_adds_one() {
        assert_eq!(value(Hierarchy::Fast, "0", 0), 1);
        assert_eq!(value(Hierarchy::Fast, "0", 7), 8);
    }

    #[test]
    fn fast_first_finite_levels_match_the_hand_computation() {
        // F_1(n) = F_0^{n+1}(n) = 2n + 1.
        assert_eq!(value(Hierarchy::Fast, "1", 0), 1);
        assert_eq!(value(Hierarchy::Fast, "1", 1), 3);
        assert_eq!(value(Hierarchy::Fast, "1", 2), 5);
        // F_2(2) = F_1(F_1(F_1(2))) = F_1(F_1(5)) = F_1(11) = 23.
        assert_eq!(value(Hierarchy::Fast, "2", 2), 23);
        // F_3(1) = F_2(F_2(1)) = F_2(7) = F_1^8(7) = 2047.
        assert_eq!(value(Hierarchy::Fast, "3", 1), 2047);
    }

    #[test]
    fn fast_limit_rule_uses_the_cnf_observation_index() {
        // omega[0] = 1 and omega[1] = 2 under the documented convention.
        assert_eq!(value(Hierarchy::Fast, "ω", 0), value(Hierarchy::Fast, "1", 0));
        assert_eq!(value(Hierarchy::Fast, "ω", 1), value(Hierarchy::Fast, "2", 1));
        // F_omega(0) = F_1(0) = 1 and F_omega(1) = F_2(1) = 7.
        assert_eq!(value(Hierarchy::Fast, "ω", 0), 1);
        assert_eq!(value(Hierarchy::Fast, "ω", 1), 7);
    }

    #[test]
    fn hardy_successor_adds_one_without_iteration() {
        // H_0(n) = n and H_m(n) = n + m for finite m.
        assert_eq!(value(Hierarchy::Hardy, "0", 5), 5);
        assert_eq!(value(Hierarchy::Hardy, "1", 5), 6);
        assert_eq!(value(Hierarchy::Hardy, "2", 5), 7);
        assert_eq!(value(Hierarchy::Hardy, "3", 1), 4);
    }

    #[test]
    fn hardy_limit_rule_uses_the_cnf_observation_index() {
        // H_omega(n) = H_{n+1}(n) = 2n + 1 under the documented convention.
        assert_eq!(value(Hierarchy::Hardy, "ω", 0), 1);
        assert_eq!(value(Hierarchy::Hardy, "ω", 1), 3);
        assert_eq!(value(Hierarchy::Hardy, "ω", 2), 5);
        // H_{omega+1}(0) = H_omega(1) = 3.
        assert_eq!(value(Hierarchy::Hardy, "ω+1", 0), 3);
    }

    #[test]
    fn slow_successor_adds_one_to_the_predecessor_value() {
        assert_eq!(value(Hierarchy::Slow, "0", 5), 0);
        assert_eq!(value(Hierarchy::Slow, "1", 5), 1);
        assert_eq!(value(Hierarchy::Slow, "2", 5), 2);
        assert_eq!(value(Hierarchy::Slow, "3", 1), 3);
    }

    #[test]
    fn slow_limit_rule_uses_the_cnf_observation_index() {
        // G_omega(n) = G_{n+1}(n) = n + 1 under the documented convention.
        assert_eq!(value(Hierarchy::Slow, "ω", 0), 1);
        assert_eq!(value(Hierarchy::Slow, "ω", 1), 2);
        assert_eq!(value(Hierarchy::Slow, "ω", 2), 3);
        assert_eq!(value(Hierarchy::Slow, "ω+1", 0), 2);
    }

    #[test]
    fn value_overflow_is_reported() {
        let zero = cnf::parse("0").unwrap();
        let error = evaluate(Hierarchy::Fast, &zero, u64::MAX, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap_err();
        assert_eq!(GogError::from(error).code, ErrorCode::GrowthValueOverflow);

        let one = cnf::parse("1").unwrap();
        let error = evaluate(Hierarchy::Fast, &one, u64::MAX, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap_err();
        assert_eq!(GogError::from(error).code, ErrorCode::GrowthValueOverflow);

        let error = evaluate(Hierarchy::Hardy, &one, u64::MAX, &mut Budget::new(1_000_000), &mut Vec::new()).unwrap_err();
        assert_eq!(GogError::from(error).code, ErrorCode::GrowthValueOverflow);
    }

    #[test]
    fn budget_exhaustion_is_reported() {
        let term = cnf::parse("ω").unwrap();
        let error = evaluate(Hierarchy::Fast, &term, 5, &mut Budget::new(2), &mut Vec::new()).unwrap_err();
        assert_eq!(GogError::from(error).code, ErrorCode::BudgetExhausted);
    }
}
