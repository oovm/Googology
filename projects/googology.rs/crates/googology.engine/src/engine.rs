//! Dispatcher: budgets, comparison kinds, bridges and reasoning records.
//!
//! The engine routes to systems, but it does not flatten their terms into one
//! AST. A `Value` is an enum of opaque system values, used only for dispatch.

use std::cmp::Ordering;

use serde::Serialize;

use crate::{rules, systems, vm::{self, Context, Mode, Outcome, Program}};
use googology_bridge::{self as bridge, BridgeMeta, BridgeReference};
use googology_growth as growth;
use googology_ordinal::{bocf, cnf, mocf, nat, veblen};
use googology_rewrite::{bms, goodstein, hydra, pss, y};
use googology_types::{
    budget::{Budget, BudgetReport},
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, RuleMeta, RuleReference, StepKind},
    system::{ComparisonKind, SystemId, SystemInfo},
};

/// One system-qualified term.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Operand {
    /// Notation system.
    pub system: SystemId,
    /// Surface text.
    pub term: String,
}

impl Operand {
    /// Creates an operand.
    pub fn new(system: SystemId, term: impl Into<String>) -> Self {
        Self { system, term: term.into() }
    }
}

#[derive(Clone)]
enum Value {
    Nat(nat::NatTerm),
    Cnf(cnf::Cnf),
    Bms(bms::Matrix),
    Veblen(veblen::Veblen),
    Bocf(bocf::Bocf),
    Mocf(mocf::Mocf),
    Hydra(hydra::Hydra),
    Goodstein(goodstein::Goodstein),
    Pss(pss::Pss),
    ZeroY(y::ZeroY),
}

struct Parsed {
    system: SystemId,
    input: String,
    value: Value,
}

impl Parsed {
    fn normalized(&self) -> String {
        match &self.value {
            Value::Nat(value) => value.display(),
            Value::Cnf(value) => value.display(),
            Value::Bms(value) => value.display(),
            Value::Veblen(value) => value.display(),
            Value::Bocf(value) => value.display(),
            Value::Mocf(value) => value.display(),
            Value::Hydra(value) => value.display(),
            Value::Goodstein(value) => value.display(),
            Value::Pss(value) => value.display(),
            Value::ZeroY(value) => value.display(),
        }
    }

    fn rule_id(&self) -> &'static str {
        match self.system {
            SystemId::Nat => "nat/decimal@1",
            SystemId::Cnf => "cnf/syntax@1",
            SystemId::Bms => "bms/syntax@1",
            SystemId::Veblen => "veblen/syntax@1",
            SystemId::Bocf => "bocf/syntax@1",
            SystemId::Mocf => "mocf/syntax@1",
            SystemId::Hydra => "hydra/syntax@1",
            SystemId::Goodstein => "goodstein/syntax@1",
            SystemId::Pss => "pss/syntax@1",
            SystemId::ZeroY => "0y/syntax@1",
        }
    }
}

/// One operand after parsing.
#[derive(Debug, Clone, Serialize)]
pub struct OperandReport {
    /// Notation system.
    pub system: String,
    /// Surface text as supplied.
    pub input: String,
    /// Canonical text in the same system.
    pub normalized: String,
}

/// Parse result carrying the system and its rule version.
#[derive(Debug, Clone, Serialize)]
pub struct ParseReport {
    /// Notation system.
    pub system: String,
    /// Implemented rule version of that system.
    pub version: String,
    /// Surface text as supplied.
    pub input: String,
    /// Canonical text in the same system.
    pub normalized: String,
    /// Rules used by parsing and normalization.
    pub rules: Vec<RuleReference>,
}

/// Comparison report.
#[derive(Debug, Clone, Serialize)]
pub struct CompareReport {
    /// `decided` or `undecided`.
    pub status: &'static str,
    /// Comparison kind that was requested or applied.
    pub kind: &'static str,
    /// Left operand.
    pub left: OperandReport,
    /// Right operand.
    pub right: OperandReport,
    /// `lt`, `eq` or `gt`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub relation: Option<&'static str>,
    /// System in which the decisive comparison ran.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub compared_in: Option<String>,
    /// Bridge-normalized left text, when a bridge was used.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub converted_left: Option<String>,
    /// Bridge-normalized right text, when a bridge was used.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub converted_right: Option<String>,
    /// Bridge that licensed the comparison when exactly one edge was used.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridge: Option<BridgeReference>,
    /// Full chain of bridges, shortest path first, when a multi-edge path was used.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bridges: Vec<BridgeReference>,
    /// Rules used by this conclusion.
    pub rules: Vec<RuleReference>,
    /// Ordered derivation.
    pub reasoning: Vec<ReasoningStep>,
    /// Present when the judgement is undecided.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// One justified bound.
#[derive(Debug, Clone, Serialize)]
pub struct Bound {
    /// Bound value.
    pub value: String,
    /// Rule that justifies this bound.
    pub rule: RuleReference,
}

/// Rank report.
#[derive(Debug, Clone, Serialize)]
pub struct RankReport {
    /// `exact`, `interval` or `undecided`.
    pub status: &'static str,
    /// Requested or native kind.
    pub kind: &'static str,
    /// Notation system.
    pub system: String,
    /// Surface text as supplied.
    pub input: String,
    /// Canonical text.
    pub normalized: String,
    /// Exact value when the status is `exact`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<String>,
    /// Lower bound when the status is `interval`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lower: Option<Bound>,
    /// Upper bound when the status is `interval`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub upper: Option<Bound>,
    /// Rules used by this conclusion.
    pub rules: Vec<RuleReference>,
    /// Ordered derivation.
    pub reasoning: Vec<ReasoningStep>,
    /// Present when the judgement is undecided.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// One fundamental-sequence observation.
#[derive(Debug, Clone, Serialize)]
pub struct FsReport {
    /// `expanded`, `not-applicable` or `budget-exhausted`.
    pub status: &'static str,
    /// Notation system.
    pub system: String,
    /// Surface text as supplied.
    pub input: String,
    /// Canonical text.
    pub normalized: String,
    /// Requested observation index, written as a decimal string so a full
    /// `u64` survives JSON without floating-point rounding.
    #[serde(serialize_with = "serialize_u64")]
    pub index: u64,
    /// Expanded term when the status is `expanded`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<String>,
    /// Budget snapshot.
    pub budget: BudgetReport,
    /// Rules used by this observation.
    pub rules: Vec<RuleReference>,
    /// Ordered derivation.
    pub reasoning: Vec<ReasoningStep>,
    /// Present when no expansion happened.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
    /// Structured BM4 split when the system is `bms`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bms: Option<bms::ExpansionRecord>,
}

/// One deterministic derivation step.
#[derive(Debug, Clone, Serialize)]
pub struct StepReport {
    /// `stepped`, `finished` or `not-applicable`.
    pub status: &'static str,
    /// Notation system.
    pub system: String,
    /// Surface text as supplied.
    pub input: String,
    /// Canonical text.
    pub normalized: String,
    /// Next term when the status is `stepped`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<String>,
    /// Ordinal rank before the step.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ordinal_before: Option<String>,
    /// Ordinal rank after the step.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ordinal_after: Option<String>,
    /// Rules used by this step.
    pub rules: Vec<RuleReference>,
    /// Ordered derivation.
    pub reasoning: Vec<ReasoningStep>,
    /// Present when no step happened.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// One executed bridge edge with the intermediate terms it actually saw.
#[derive(Debug, Clone, Serialize)]
pub struct ConvertEdge {
    /// Bridge that was applied.
    pub bridge: BridgeReference,
    /// Source system of the edge.
    pub from: String,
    /// Target system of the edge.
    pub to: String,
    /// Term supplied to this edge.
    pub input: String,
    /// Term produced by this edge.
    pub output: String,
}

/// Conversion report.
#[derive(Debug, Clone, Serialize)]
pub struct ConvertReport {
    /// `converted` or `undecided`.
    pub status: &'static str,
    /// Source operand.
    pub from: OperandReport,
    /// Target system.
    pub to_system: String,
    /// Converted operand when the status is `converted`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<OperandReport>,
    /// Weakest preservation claim of the executed path.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub relation: Option<&'static str>,
    /// Execution record of every bridge edge, input and output included.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<ConvertEdge>,
    /// Bridge that licensed the conversion when exactly one edge was used.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridge: Option<BridgeReference>,
    /// Full chain of bridges, shortest path first, when a multi-edge path was used.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bridges: Vec<BridgeReference>,
    /// Rules used by this conclusion.
    pub rules: Vec<RuleReference>,
    /// Ordered derivation.
    pub reasoning: Vec<ReasoningStep>,
    /// Present when no registered conversion applies.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// One fast-growing hierarchy evaluation.
#[derive(Debug, Clone, Serialize)]
pub struct GrowthReport {
    /// `evaluated`, `undecided` or `budget-exhausted`.
    pub status: &'static str,
    /// Hierarchy that was evaluated: `fgh` or `hardy`.
    pub hierarchy: String,
    /// Notation system.
    pub system: String,
    /// Surface text as supplied.
    pub input: String,
    /// Canonical text.
    pub normalized: String,
    /// Ordinal used by the hierarchy, as Cantor normal form.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ordinal: Option<String>,
    /// Ordinal representation whose rules actually ran.
    pub basis: String,
    /// Observation index, written as a decimal string so a full `u64`
    /// survives JSON without floating-point rounding.
    #[serde(serialize_with = "serialize_u64")]
    pub index: u64,
    /// Evaluated value when the status is `evaluated`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<String>,
    /// Bridge that produced the CNF ordinal when exactly one edge was used.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridge: Option<BridgeReference>,
    /// Full chain of bridges used to reach the CNF ordinal.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bridges: Vec<BridgeReference>,
    /// Execution record of every bridge edge used to reach the ordinal.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<ConvertEdge>,
    /// Budget snapshot.
    pub budget: BudgetReport,
    /// Rules used by this evaluation.
    pub rules: Vec<RuleReference>,
    /// Ordered derivation.
    pub reasoning: Vec<ReasoningStep>,
    /// Resumable control state when the evaluation stopped before its value.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub state: Option<growth::GrowthStateRecord>,
    /// Present when no value was produced.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// Action of one unified driven request.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DriveOp {
    /// Fundamental-sequence observation.
    Fs,
    /// Deterministic derivation step such as the Goodstein bump.
    Step,
    /// Hydra chop with an explicit copy count.
    Chop,
}

impl DriveOp {
    /// Parses the documented wire spelling.
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "fs" => Some(DriveOp::Fs),
            "step" => Some(DriveOp::Step),
            "chop" => Some(DriveOp::Chop),
            _ => None,
        }
    }

    /// Canonical wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            DriveOp::Fs => "fs",
            DriveOp::Step => "step",
            DriveOp::Chop => "chop",
        }
    }
}

/// Result of one unified driven request.
#[derive(Debug, Clone, Serialize)]
pub struct DriveReport {
    /// `completed`, `halted`, `not-applicable`, `budget-exhausted` or `cancelled`.
    pub status: &'static str,
    /// Action that was driven.
    pub op: &'static str,
    /// Notation system.
    pub system: String,
    /// Rule version.
    pub version: String,
    /// Source term text.
    pub source: String,
    /// Term after the last committed step.
    pub current: String,
    /// Number of committed steps.
    pub advanced: usize,
    /// Position of the first attempt that did not commit.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub offset: Option<usize>,
    /// Committed steps with their actual instructions.
    pub steps: Vec<vm::Edge>,
    /// Rules used by this request.
    pub rules: Vec<RuleReference>,
    /// Shared budget snapshot.
    pub budget: BudgetReport,
    /// Present when the request stopped before consuming every instruction.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// Stateless dispatcher.
#[derive(Debug, Default, Clone, Copy)]
pub struct Engine;

/// Hard limit on the number of committed steps of one driven request.
const MAX_DRIVE_STEPS: usize = 10_000;

impl Engine {
    /// Capability matrix.
    pub fn systems(&self) -> Vec<SystemInfo> {
        systems::systems()
    }

    /// All rules.
    pub fn rules(&self) -> Vec<&'static RuleMeta> {
        rules::all().collect()
    }

    /// All bridges.
    pub fn bridges(&self) -> &'static [BridgeMeta] {
        bridge::BRIDGES
    }

    /// Parses and normalizes one operand.
    pub fn parse(&self, operand: Operand) -> Result<ParseReport> {
        let parsed = parse_operand(&operand)?;
        let mut rules = Vec::new();
        push_rule(&mut rules, parsed.rule_id());
        Ok(ParseReport {
            system: parsed.system.as_str().to_string(),
            version: systems::version(parsed.system).to_string(),
            input: parsed.input.clone(),
            normalized: parsed.normalized(),
            rules,
        })
    }

    /// Parses a notation that keeps a literal written form.
    ///
    /// A hydra chop acts on the written tree, while comparison, ranking and
    /// fundamental sequences read the canonical tree of the same ordinal.
    pub fn parse_tree(&self, operand: Operand) -> Result<ParseReport> {
        if operand.system != SystemId::Hydra {
            return Err(GogError::new(
                ErrorCode::RuleNotApplicable,
                format!("the `{}` system has no separate literal tree form", operand.system.as_str()),
            ));
        }
        let value = hydra::parse_raw(&operand.term)?;
        let mut rules = Vec::new();
        push_rule(&mut rules, "hydra/syntax@1");
        Ok(ParseReport {
            system: "hydra".to_string(),
            version: systems::version(SystemId::Hydra).to_string(),
            input: operand.term,
            normalized: value.display(),
            rules,
        })
    }

    /// Compares two operands, optionally under an explicit comparison kind.
    pub fn compare(&self, left: Operand, right: Operand, kind: Option<ComparisonKind>) -> Result<CompareReport> {
        let left = parse_operand(&left)?;
        let right = parse_operand(&right)?;
        let mut rules = Vec::new();
        push_rule(&mut rules, left.rule_id());
        push_rule(&mut rules, right.rule_id());
        let mut reasoning = vec![parsed_step(&left), parsed_step(&right)];
        let left_report = operand_report(&left);
        let right_report = operand_report(&right);

        if left.system == right.system {
            if kind == Some(ComparisonKind::GrowthStrength) {
                return Ok(undecided_compare(
                    "growth-strength",
                    left_report,
                    right_report,
                    rules,
                    reasoning,
                    Reason::new(
                        "rule/unavailable",
                        "no function-growth rules are registered; an ordinal order or a finite size does not establish growth strength",
                    ),
                ));
            }
            let effective = kind.unwrap_or_else(|| systems::native_kind(left.system));
            if effective != systems::native_kind(left.system) {
                return Err(GogError::new(
                    ErrorCode::CompareKindNotSupported,
                    format!(
                        "`{}` is not a comparison kind of the `{}` system; use `{}`",
                        effective.as_str(),
                        left.system.as_str(),
                        systems::native_kind(left.system).as_str()
                    ),
                ));
            }
            let ordering = compare_values(&left.value, &right.value)?;
            let rule = comparison_rule(left.system);
            push_rule(&mut rules, rule);
            reasoning.push(ReasoningStep::new(
                rule,
                StepKind::Compare,
                serde_json::json!({
                    "system": left.system.as_str(),
                    "left": left.normalized(),
                    "right": right.normalized(),
                    "relation": relation(ordering),
                }),
            ));
            return Ok(CompareReport {
                status: "decided",
                kind: effective.as_str(),
                left: left_report,
                right: right_report,
                relation: Some(relation(ordering)),
                compared_in: Some(left.system.as_str().to_string()),
                converted_left: None,
                converted_right: None,
                bridge: None,
                bridges: Vec::new(),
                rules,
                reasoning,
                reason: None,
            });
        }

        if kind == Some(ComparisonKind::NotationOrder) {
            return Err(GogError::new(
                ErrorCode::CompareKindNotSupported,
                "notation-order is only defined within a notation system; cross-system comparison needs a registered ordinal-preserving bridge",
            ));
        }
        if kind == Some(ComparisonKind::FiniteSize) {
            return Err(GogError::new(
                ErrorCode::CompareKindNotSupported,
                "finite-size comparison is only defined inside the `nat` system; cross-system comparison uses an ordinal bridge",
            ));
        }
        if kind == Some(ComparisonKind::GrowthStrength) {
            return Ok(undecided_compare(
                "growth-strength",
                left_report,
                right_report,
                rules,
                reasoning,
                Reason::new("rule/unavailable", "no cross-system growth-strength rules are registered in this build"),
            ));
        }

        let paths_from_left = bridge::paths(left.system, right.system);
        let paths_from_right = bridge::paths(right.system, left.system);
        if paths_from_left.is_empty() && paths_from_right.is_empty() {
            return Ok(undecided_compare(
                "ordinal-order",
                left_report,
                right_report,
                rules,
                reasoning,
                Reason::new(
                    "bridge/unregistered",
                    format!(
                        "no registered bridge connects `{}` and `{}`; parsing and expansion do not imply cross-system comparison",
                        left.system.as_str(),
                        right.system.as_str()
                    ),
                ),
            ));
        }

        let effective = kind.unwrap_or(ComparisonKind::OrdinalOrder);
        if effective != ComparisonKind::OrdinalOrder {
            return Err(GogError::new(
                ErrorCode::CompareKindNotSupported,
                format!("the registered bridge only preserves ordinal order, not `{}`", effective.as_str()),
            ));
        }

        let mut attempts: Vec<(Vec<&'static BridgeMeta>, bool)> = paths_from_left
            .into_iter()
            .filter(|path| path.iter().all(|edge| bridge::preserves_order(edge)))
            .map(|path| (path, true))
            .collect();
        attempts.extend(
            paths_from_right
                .into_iter()
                .filter(|path| path.iter().all(|edge| bridge::preserves_order(edge)))
                .map(|path| (path, false)),
        );
        if attempts.is_empty() {
            return Ok(undecided_compare(
                "ordinal-order",
                left_report,
                right_report,
                rules,
                reasoning,
                Reason::new(
                    "bridge/out-of-domain",
                    format!(
                        "a registered bridge path connects `{}` and `{}`, but it is a translation without a proven order-preservation claim, so no ordinal-order comparison is registered",
                        left.system.as_str(),
                        right.system.as_str()
                    ),
                ),
            ));
        }

        struct Attempt {
            path: Vec<&'static BridgeMeta>,
            converted_left: Option<String>,
            converted_right: Option<String>,
            compared_in: SystemId,
            ordering: Ordering,
        }
        let mut applicable: Vec<Attempt> = Vec::new();
        let mut last_error = None;
        for (path, convert_left) in attempts {
            let Some(last) = path.last() else {
                continue;
            };
            let Some(target) = SystemId::parse(last.to) else {
                continue;
            };
            let result = if convert_left {
                convert_path(&left.value, left.system, &path).and_then(|converted| {
                    let text = value_display(&converted);
                    let ordering = compare_values(&converted, &right.value)?;
                    Ok((converted, right.value.clone(), Some(text), None, ordering))
                })
            } else {
                convert_path(&right.value, right.system, &path).and_then(|converted| {
                    let text = value_display(&converted);
                    let ordering = compare_values(&left.value, &converted)?;
                    Ok((left.value.clone(), converted, None, Some(text), ordering))
                })
            };
            match result {
                Ok((_left_value, _right_value, converted_left, converted_right, ordering)) => {
                    applicable.push(Attempt {
                        path,
                        converted_left,
                        converted_right,
                        compared_in: target,
                        ordering,
                    });
                }
                Err(error) => last_error = Some(error),
            }
        }
        if applicable.is_empty() {
            return Ok(undecided_compare(
                "ordinal-order",
                left_report,
                right_report,
                rules,
                reasoning,
                Reason::new(
                    "bridge/out-of-domain",
                    format!(
                        "registered bridge paths connect `{}` and `{}`, but none applies to these terms: {}",
                        left.system.as_str(),
                        right.system.as_str(),
                        last_error.map(|error| error.message).unwrap_or_default()
                    ),
                ),
            ));
        }
        if applicable.iter().any(|attempt| attempt.ordering != applicable[0].ordering) {
            let paths: Vec<String> = applicable
                .iter()
                .map(|attempt| attempt.path.iter().map(|edge| edge.id).collect::<Vec<_>>().join(" -> "))
                .collect();
            return Ok(undecided_compare(
                "ordinal-order",
                left_report,
                right_report,
                rules,
                reasoning,
                Reason {
                    code: "bridge/conflict".to_string(),
                    message: format!(
                        "order-preserving paths between `{}` and `{}` disagree, so no single ordinal relation is registered",
                        left.system.as_str(),
                        right.system.as_str()
                    ),
                    params: Some(serde_json::json!({ "paths": paths })),
                },
            ));
        }
        let Attempt { path, converted_left, converted_right, compared_in, ordering } = applicable.remove(0);
        let mut bridges = Vec::new();
        for edge in &path {
            let bridge_id = format!("bridge/{}@{}", edge.id, edge.version);
            push_rule(&mut rules, &bridge_id);
            reasoning.push(ReasoningStep::new(
                bridge_id,
                StepKind::Bridge,
                serde_json::json!({
                    "from": edge.from,
                    "to": edge.to,
                    "preserves": edge.preserves,
                    "domain": edge.domain,
                }),
            ));
            bridges.push(edge.reference());
        }
        push_rule(&mut rules, comparison_rule(compared_in));
        reasoning.push(ReasoningStep::new(
            comparison_rule(compared_in),
            StepKind::Compare,
            serde_json::json!({
                "system": compared_in.as_str(),
                "relation": relation(ordering),
            }),
        ));
        Ok(CompareReport {
            status: "decided",
            kind: effective.as_str(),
            left: left_report,
            right: right_report,
            relation: Some(relation(ordering)),
            compared_in: Some(compared_in.as_str().to_string()),
            converted_left,
            converted_right,
            bridge: (path.len() == 1).then(|| path[0].reference()),
            bridges,
            rules,
            reasoning,
            reason: None,
        })
    }

    /// Derives an exact rank or reports that no rule can decide it.
    ///
    /// A rank request without an explicit kind asks for the ordinal reading.
    /// The native kind only decides same-system `compare`; a notation order
    /// such as the PSS lexicographic order is not an ordinal rank.
    pub fn rank(&self, operand: Operand, kind: Option<ComparisonKind>) -> Result<RankReport> {
        let parsed = parse_operand(&operand)?;
        let effective = kind.unwrap_or(ComparisonKind::OrdinalOrder);
        let mut rules = Vec::new();
        push_rule(&mut rules, parsed.rule_id());
        let mut reasoning = vec![parsed_step(&parsed)];

        if effective == ComparisonKind::GrowthStrength {
            return Ok(undecided_rank(
                &parsed,
                effective,
                rules,
                reasoning,
                Reason::new(
                    "rule/unavailable",
                    "no function-growth rules are registered; finite observation cannot establish growth strength",
                ),
            ));
        }

        match effective {
            ComparisonKind::FiniteSize => match &parsed.value {
                Value::Nat(value) => {
                    let rule = "nat/decimal@1";
                    push_rule(&mut rules, rule);
                    reasoning.push(exact_step(rule, "canonical-decimal", &value.display()));
                    Ok(exact_rank(&parsed, effective, value.display(), rules, reasoning))
                }
                _ => Err(GogError::new(
                    ErrorCode::CompareKindNotSupported,
                    format!("`{}` is not a finite integer, so it has no finite-size rank", parsed.system.as_str()),
                )),
            },
            ComparisonKind::OrdinalOrder => match &parsed.value {
                Value::Nat(value) => {
                    let rule = "nat/finite-ordinal@1";
                    push_rule(&mut rules, rule);
                    reasoning.push(exact_step(rule, "finite-ordinal", &value.display()));
                    Ok(exact_rank(&parsed, effective, value.display(), rules, reasoning))
                }
                Value::Cnf(value) => {
                    let rule = "cnf/ordinal-value@1";
                    push_rule(&mut rules, rule);
                    reasoning.push(exact_step(rule, "normalized-term", &value.display()));
                    Ok(exact_rank(&parsed, effective, value.display(), rules, reasoning))
                }
                Value::Bms(value) => {
                    if let Some(number) = bridge::bms_finite_value(value) {
                        let rule = "bms/ordinal-value@1";
                        push_rule(&mut rules, rule);
                        reasoning.push(exact_step(rule, "zero-row-column-count", &number.to_string()));
                        return Ok(exact_rank(&parsed, effective, number.to_string(), rules, reasoning));
                    }
                    if let Ok(ordinal) = bridge::bms_to_cnf(value) {
                        let rule = "bms/ordinal-value@2";
                        push_rule(&mut rules, rule);
                        reasoning.push(exact_step(rule, "canonical-primitive-sequence", &ordinal.display()));
                        return Ok(exact_rank(&parsed, effective, ordinal.display(), rules, reasoning));
                    }
                    Ok(undecided_rank(
                        &parsed,
                        effective,
                        rules,
                        reasoning,
                        Reason::new(
                            "rule/unavailable",
                            "the matrix is neither zero-row nor a canonical height-one primitive sequence, so no ordinal value is registered",
                        ),
                    ))
                }
                Value::Veblen(value) => {
                    let rule = "veblen/ordinal-value@1";
                    push_rule(&mut rules, rule);
                    reasoning.push(exact_step(rule, "normalized-term", &value.display()));
                    Ok(exact_rank(&parsed, effective, value.display(), rules, reasoning))
                }
                Value::Bocf(value) => {
                    let rule = "bocf/ordinal-value@1";
                    push_rule(&mut rules, rule);
                    reasoning.push(exact_step(rule, "standard-term", &value.display()));
                    Ok(exact_rank(&parsed, effective, value.display(), rules, reasoning))
                }
                Value::Mocf(value) => {
                    let rule = "mocf/ordinal-value@1";
                    push_rule(&mut rules, rule);
                    reasoning.push(exact_step(rule, "standard-term", &value.display()));
                    Ok(exact_rank(&parsed, effective, value.display(), rules, reasoning))
                }
                Value::Hydra(value) => {
                    let rule = "hydra/ordinal-value@1";
                    push_rule(&mut rules, rule);
                    let ordinal = value.to_cnf().display();
                    reasoning.push(exact_step(rule, "canonical-tree", &ordinal));
                    Ok(exact_rank(&parsed, effective, ordinal, rules, reasoning))
                }
                Value::Goodstein(value) => {
                    let rule = "goodstein/ordinal-value@1";
                    push_rule(&mut rules, rule);
                    let ordinal = value.to_cnf().display();
                    reasoning.push(exact_step(rule, "hereditary-digits", &ordinal));
                    Ok(exact_rank(&parsed, effective, ordinal, rules, reasoning))
                }
                Value::Pss(_) => Ok(undecided_rank(
                    &parsed,
                    effective,
                    rules,
                    reasoning,
                    Reason::new(
                        "rule/unavailable",
                        "the reduced pair-sequence fragment has no registered ordinal value; its lexicographic order and fundamental sequences are implemented separately",
                    ),
                )),
                Value::ZeroY(_) => Ok(undecided_rank(
                    &parsed,
                    effective,
                    rules,
                    reasoning,
                    Reason::new(
                        "rule/unavailable",
                        "0-Y has no registered ordinal value; its lexicographic order and numeric instruction are implemented separately",
                    ),
                )),
            },
            ComparisonKind::GrowthStrength => unreachable!("growth strength is handled before the match"),
            ComparisonKind::NotationOrder => Err(GogError::new(
                ErrorCode::CompareKindNotSupported,
                "notation-order orders written notation only, so it has no ordinal rank",
            )),
        }
    }

    /// Observes one fundamental-sequence step.
    pub fn fs(&self, system: SystemId, term: &str, index: u64, budget_limit: u64) -> Result<FsReport> {
        let parsed = parse_operand(&Operand::new(system, term))?;
        let mut rules = Vec::new();
        push_rule(&mut rules, parsed.rule_id());
        let mut reasoning = vec![parsed_step(&parsed)];
        let mut budget = Budget::new(budget_limit);

        match &parsed.value {
            Value::Mocf(value) => {
                let fs_rule = "mocf/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match mocf::expand(value, index, &mut budget, &mut reasoning) {
                    Ok(mocf::FsOutcome::Expanded(result)) => Ok(FsReport {
                        status: "expanded",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: Some(result.display()),
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: None,
                        bms: None,
                    }),
                    Ok(mocf::FsOutcome::NotApplicable(reason)) => Ok(FsReport {
                        status: "not-applicable",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(reason),
                        bms: None,
                    }),
                    Err(error) if error.code == ErrorCode::BudgetExhausted => Ok(FsReport {
                        status: "budget-exhausted",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(Reason::from_error(&error)),
                        bms: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::Hydra(value) => {
                let fs_rule = "hydra/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match hydra::expand(value, index, &mut budget, &mut reasoning) {
                    Ok(hydra::FsOutcome::Expanded(result)) => Ok(FsReport {
                        status: "expanded",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: Some(result.display()),
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: None,
                        bms: None,
                    }),
                    Ok(hydra::FsOutcome::NotApplicable(reason)) => Ok(FsReport {
                        status: "not-applicable",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(reason),
                        bms: None,
                    }),
                    Err(error) if error.code == ErrorCode::BudgetExhausted => Ok(FsReport {
                        status: "budget-exhausted",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(Reason::from_error(&error)),
                        bms: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::Nat(_) => Ok(FsReport {
                status: "not-applicable",
                system: system.as_str().to_string(),
                input: parsed.input.clone(),
                normalized: parsed.normalized(),
                index,
                result: None,
                budget: budget.report(),
                rules,
                reasoning,
                reason: Some(Reason::new(
                    "rule/not-applicable",
                    "the `nat` system has no fundamental-sequence rule; finite integers are not limit terms",
                )),
                bms: None,
            }),
            Value::Goodstein(_) => Ok(FsReport {
                status: "not-applicable",
                system: system.as_str().to_string(),
                input: parsed.input.clone(),
                normalized: parsed.normalized(),
                index,
                result: None,
                budget: budget.report(),
                rules,
                reasoning,
                reason: Some(Reason::new(
                    "rule/not-applicable",
                    "the `goodstein` system has no fundamental-sequence rule; use the Goodstein step",
                )),
                bms: None,
            }),
            Value::Cnf(value) => {
                let fs_rule = "cnf/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match cnf::expand(value, index, &mut budget, &mut reasoning) {
                    Ok(cnf::FsOutcome::Expanded(result)) => Ok(FsReport {
                        status: "expanded",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: Some(result.display()),
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: None,
                        bms: None,
                    }),
                    Ok(cnf::FsOutcome::NotApplicable(reason)) => Ok(FsReport {
                        status: "not-applicable",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(reason),
                        bms: None,
                    }),
                    Err(error) if error.code == ErrorCode::BudgetExhausted => Ok(FsReport {
                        status: "budget-exhausted",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(Reason::from_error(&error)),
                        bms: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::Veblen(value) => {
                let fs_rule = "veblen/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match veblen::expand(value, index, &mut budget, &mut reasoning) {
                    Ok(veblen::FsOutcome::Expanded(result)) => Ok(FsReport {
                        status: "expanded",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: Some(result.display()),
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: None,
                        bms: None,
                    }),
                    Ok(veblen::FsOutcome::NotApplicable(reason)) => Ok(FsReport {
                        status: "not-applicable",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(reason),
                        bms: None,
                    }),
                    Err(error) if error.code == ErrorCode::BudgetExhausted => Ok(FsReport {
                        status: "budget-exhausted",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(Reason::from_error(&error)),
                        bms: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::Bocf(value) => {
                let fs_rule = "bocf/fundamental-sequence@2";
                push_rule(&mut rules, fs_rule);
                match bocf::expand(value, index, &mut budget, &mut reasoning) {
                    Ok(bocf::FsOutcome::Expanded(result)) => Ok(FsReport {
                        status: "expanded",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: Some(result.display()),
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: None,
                        bms: None,
                    }),
                    Ok(bocf::FsOutcome::NotApplicable(reason)) => Ok(FsReport {
                        status: "not-applicable",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(reason),
                        bms: None,
                    }),
                    Err(error) if error.code == ErrorCode::BudgetExhausted => Ok(FsReport {
                        status: "budget-exhausted",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(Reason::from_error(&error)),
                        bms: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::Bms(value) => {
                let fs_rule = "bms/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match bms::expand_recorded(value, index, &mut budget, &mut reasoning) {
                    Ok((bms::FsOutcome::Expanded(result), record)) => {
                        Ok(FsReport {
                            status: "expanded",
                            system: system.as_str().to_string(),
                            input: parsed.input.clone(),
                            normalized: parsed.normalized(),
                            index,
                            result: Some(result.display()),
                            budget: budget.report(),
                            rules,
                            reasoning,
                            reason: None,
                            bms: record,
                        })
                    }
                    Ok((bms::FsOutcome::NotApplicable(reason), _)) => Ok(FsReport {
                        status: "not-applicable",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(reason),
                        bms: None,
                    }),
                    Err(error) if error.code == ErrorCode::BudgetExhausted => Ok(FsReport {
                        status: "budget-exhausted",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(Reason::from_error(&error)),
                        bms: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::Pss(value) => {
                let fs_rule = "pss/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match pss::expand(value, index, &mut budget, &mut reasoning) {
                    Ok(pss::FsOutcome::Expanded(result)) => Ok(FsReport {
                        status: "expanded",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: Some(result.display()),
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: None,
                        bms: None,
                    }),
                    Ok(pss::FsOutcome::NotApplicable(reason)) => Ok(FsReport {
                        status: "not-applicable",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(reason),
                        bms: None,
                    }),
                    Err(error) if error.code == ErrorCode::BudgetExhausted => Ok(FsReport {
                        status: "budget-exhausted",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(Reason::from_error(&error)),
                        bms: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::ZeroY(value) => {
                let fs_rule = "0y/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match y::expand(value, index, &mut budget, &mut reasoning) {
                    Ok(y::FsOutcome::Expanded(result)) => Ok(FsReport {
                        status: "expanded",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: Some(result.display()),
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: None,
                        bms: None,
                    }),
                    Ok(y::FsOutcome::NotApplicable(reason)) => Ok(FsReport {
                        status: "not-applicable",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(reason),
                        bms: None,
                    }),
                    Err(error) if error.code == ErrorCode::BudgetExhausted => Ok(FsReport {
                        status: "budget-exhausted",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        index,
                        result: None,
                        budget: budget.report(),
                        rules,
                        reasoning,
                        reason: Some(Reason::from_error(&error)),
                        bms: None,
                    }),
                    Err(error) => Err(error),
                }
            }
        }
    }

    /// Performs one deterministic derivation step.
    pub fn step(&self, system: SystemId, term: &str, copies: u64) -> Result<StepReport> {
        if system == SystemId::Hydra {
            return self.step_hydra(term, copies);
        }
        let parsed = parse_operand(&Operand::new(system, term))?;
        let mut rules = Vec::new();
        push_rule(&mut rules, parsed.rule_id());
        let mut reasoning = vec![parsed_step(&parsed)];

        match &parsed.value {
            Value::Goodstein(value) => {
                let step_rule = "goodstein/step@1";
                push_rule(&mut rules, step_rule);
                let before = value.to_cnf().display();
                match value.step()? {
                    goodstein::StepOutcome::Stepped(next) => {
                        let after = next.to_cnf().display();
                        reasoning.push(ReasoningStep::new(
                            step_rule,
                            StepKind::Step,
                            serde_json::json!({
                                "rule": "bump-base-and-decrement",
                                "from": value.display(),
                                "to": next.display(),
                            }),
                        ));
                        Ok(StepReport {
                            status: "stepped",
                            system: system.as_str().to_string(),
                            input: parsed.input.clone(),
                            normalized: parsed.normalized(),
                            result: Some(next.display()),
                            ordinal_before: Some(before),
                            ordinal_after: Some(after),
                            rules,
                            reasoning,
                            reason: None,
                        })
                    }
                    goodstein::StepOutcome::Finished => Ok(StepReport {
                        status: "finished",
                        system: system.as_str().to_string(),
                        input: parsed.input.clone(),
                        normalized: parsed.normalized(),
                        result: None,
                        ordinal_before: Some(before),
                        ordinal_after: None,
                        rules,
                        reasoning,
                        reason: Some(Reason::new("goodstein/finished", "the hereditary representation already denotes zero")),
                    }),
                }
            }
            _ => Ok(StepReport {
                status: "not-applicable",
                system: system.as_str().to_string(),
                input: parsed.input.clone(),
                normalized: parsed.normalized(),
                result: None,
                ordinal_before: None,
                ordinal_after: None,
                rules,
                reasoning,
                reason: Some(Reason::new("rule/not-applicable", format!("the `{}` system has no step rule", system.as_str()))),
            }),
        }
    }

    /// Chops one head of a literal hydra tree.
    fn step_hydra(&self, term: &str, copies: u64) -> Result<StepReport> {
        let value = hydra::parse_raw(term)?;
        let mut rules = Vec::new();
        push_rule(&mut rules, "hydra/syntax@1");
        push_rule(&mut rules, "hydra/step@1");
        let before = value.to_cnf().display();
        match value.chop(copies)? {
            hydra::ChopOutcome::Chopped(next) => Ok(StepReport {
                status: "stepped",
                system: "hydra".to_string(),
                input: term.to_string(),
                normalized: value.display(),
                result: Some(next.display()),
                ordinal_before: Some(before),
                ordinal_after: Some(next.to_cnf().display()),
                rules,
                reasoning: vec![ReasoningStep::new(
                    "hydra/step@1",
                    StepKind::Step,
                    serde_json::json!({
                        "rule": "chop-rightmost-head",
                        "from": value.display(),
                        "to": next.display(),
                        "copies": copies.to_string(),
                    }),
                )],
                reason: None,
            }),
            hydra::ChopOutcome::Finished => Ok(StepReport {
                status: "finished",
                system: "hydra".to_string(),
                input: term.to_string(),
                normalized: value.display(),
                result: None,
                ordinal_before: Some(before),
                ordinal_after: None,
                rules,
                reasoning: vec![ReasoningStep::new(
                    "hydra/step@1",
                    StepKind::Step,
                    serde_json::json!({ "status": "finished" }),
                )],
                reason: Some(Reason::new("hydra/finished", "the hydra is already the bare root")),
            }),
        }
    }

    /// Samples fundamental-sequence observations from one fixed state.
    pub fn sample(&self, system: SystemId, term: &str, indices: &[u64], budget_limit: u64) -> Result<DriveReport> {
        self.drive_fs(system, term, indices, Mode::Sample, budget_limit)
    }

    /// Runs one continuous fundamental-sequence path.
    pub fn run(&self, system: SystemId, term: &str, indices: &[u64], budget_limit: u64) -> Result<DriveReport> {
        self.drive_fs(system, term, indices, Mode::Run, budget_limit)
    }

    /// Repeats one fundamental-sequence instruction `count` times.
    ///
    /// The driver caps its planned inputs at the output limit, so a large
    /// `count` never allocates one entry per requested step.
    pub fn reduction(&self, system: SystemId, term: &str, index: u64, count: usize, budget_limit: u64) -> Result<DriveReport> {
        let parsed = parse_operand(&Operand::new(system, term))?;
        let driven = vm::reduce(&FsProgram, &parsed.value, index, count, budget_limit, MAX_DRIVE_STEPS)?;
        Ok(self.finish_drive(system, &parsed, "fs", driven))
    }

    /// Runs deterministic derivation steps such as the Goodstein bump.
    pub fn run_steps(&self, system: SystemId, term: &str, count: usize, budget_limit: u64) -> Result<DriveReport> {
        if system != SystemId::Goodstein {
            return Err(GogError::new(
                ErrorCode::RuleNotApplicable,
                format!("the `{}` system has no parameterless step action", system.as_str()),
            ));
        }
        let parsed = parse_operand(&Operand::new(system, term))?;
        let Value::Goodstein(value) = &parsed.value else {
            return Err(GogError::new(ErrorCode::Internal, "the parsed Goodstein term carried another value"));
        };
        let inputs = vec![(); count];
        let driven = vm::drive(&GoodsteinProgram, value, &inputs, Mode::Run, budget_limit, MAX_DRIVE_STEPS)?;
        Ok(self.finish_drive(system, &parsed, "step", driven))
    }

    /// Runs hydra chop steps with explicit copy counts.
    pub fn chop(&self, system: SystemId, term: &str, copies: &[u64], budget_limit: u64) -> Result<DriveReport> {
        if system != SystemId::Hydra {
            return Err(GogError::new(
                ErrorCode::RuleNotApplicable,
                format!("the `{}` system has no chop action", system.as_str()),
            ));
        }
        let value = hydra::parse_raw(term)?;
        let driven = vm::drive(&HydraChopProgram, &value, copies, Mode::Run, budget_limit, MAX_DRIVE_STEPS)?;
        let parsed = Parsed { system, input: term.to_string(), value: Value::Hydra(value) };
        Ok(self.finish_drive(system, &parsed, "chop", driven))
    }

    fn drive_fs(&self, system: SystemId, term: &str, indices: &[u64], mode: Mode, budget_limit: u64) -> Result<DriveReport> {
        let parsed = parse_operand(&Operand::new(system, term))?;
        let driven = vm::drive(&FsProgram, &parsed.value, indices, mode, budget_limit, MAX_DRIVE_STEPS)?;
        Ok(self.finish_drive(system, &parsed, "fs", driven))
    }

    fn finish_drive(&self, system: SystemId, parsed: &Parsed, op: &'static str, driven: vm::Report) -> DriveReport {
        let mut output_rules = Vec::new();
        push_rule(&mut output_rules, parsed.rule_id());
        for id in &driven.rules {
            push_rule(&mut output_rules, id);
        }
        DriveReport {
            status: driven.status,
            op,
            system: system.as_str().to_string(),
            version: systems::version(system).to_string(),
            source: driven.source,
            current: driven.current,
            advanced: driven.advanced,
            offset: driven.offset,
            steps: driven.steps,
            rules: output_rules,
            budget: driven.budget,
            reason: driven.reason,
        }
    }

    /// Executes a registered conversion with the default ordinal requirement.
    pub fn convert(&self, operand: Operand, to: SystemId) -> Result<ConvertReport> {
        self.convert_with(operand, to, bridge::Preservation::Ordinal)
    }

    /// Executes a registered conversion under an explicit preservation claim.
    ///
    /// An ordinal request only follows edges that declare an ordinal
    /// preservation claim. An image request also accepts construction images
    /// and reports the weakest relation of the path.
    pub fn convert_with(&self, operand: Operand, to: SystemId, require: bridge::Preservation) -> Result<ConvertReport> {
        let parsed = parse_operand(&operand)?;
        let from = operand_report(&parsed);
        let mut rules = Vec::new();
        push_rule(&mut rules, parsed.rule_id());
        let mut reasoning = vec![parsed_step(&parsed)];
        let mut steps = Vec::new();

        if parsed.system == to {
            let rule = normalize_rule(parsed.system);
            push_rule(&mut rules, rule);
            reasoning.push(ReasoningStep::new(
                rule,
                StepKind::Normalize,
                serde_json::json!({
                    "from": parsed.input,
                    "to": parsed.normalized(),
                }),
            ));
            return Ok(ConvertReport {
                status: "converted",
                from: from.clone(),
                to_system: to.as_str().to_string(),
                result: Some(from),
                relation: Some("ordinal"),
                steps: Vec::new(),
                bridge: None,
                bridges: Vec::new(),
                rules,
                reasoning,
                reason: None,
            });
        }

        let all_paths = bridge::paths(parsed.system, to);
        if all_paths.is_empty() {
            return Ok(ConvertReport {
                status: "undecided",
                from,
                to_system: to.as_str().to_string(),
                result: None,
                relation: None,
                steps: Vec::new(),
                bridge: None,
                bridges: Vec::new(),
                rules,
                reasoning,
                reason: Some(Reason::new(
                    "bridge/unregistered",
                    format!(
                        "no registered bridge converts `{}` to `{}`; normalization is not a cross-system conversion",
                        parsed.system.as_str(),
                        to.as_str()
                    ),
                )),
            });
        }
        let paths: Vec<_> = all_paths
            .into_iter()
            .filter(|path| require == bridge::Preservation::Image || path.iter().all(|edge| bridge::preserves_order(edge)))
            .collect();
        if paths.is_empty() {
            return Ok(ConvertReport {
                status: "undecided",
                from,
                to_system: to.as_str().to_string(),
                result: None,
                relation: None,
                steps: Vec::new(),
                bridge: None,
                bridges: Vec::new(),
                rules,
                reasoning,
                reason: Some(Reason::new(
                    "bridge/image-only",
                    format!(
                        "every registered path from `{}` to `{}` is a construction image without an order-preservation claim",
                        parsed.system.as_str(),
                        to.as_str()
                    ),
                )),
            });
        }

        struct Converted {
            path: Vec<&'static BridgeMeta>,
            converted: Value,
            executed: Vec<(&'static BridgeMeta, String, String)>,
        }
        let mut applicable: Vec<Converted> = Vec::new();
        let mut last_error = None;
        for path in paths {
            match convert_path_edges(&parsed.value, parsed.system, &path) {
                Ok((converted, executed)) => applicable.push(Converted { path, converted, executed }),
                Err(error) => last_error = Some(error),
            }
        }
        if applicable.is_empty() {
            return Err(last_error.unwrap_or_else(|| {
                GogError::new(ErrorCode::BridgeUnregistered, "no registered bridge accepted this input")
            }));
        }
        let first_text = value_display(&applicable[0].converted);
        if applicable.iter().any(|candidate| value_display(&candidate.converted) != first_text) {
            let paths: Vec<String> = applicable
                .iter()
                .map(|candidate| candidate.path.iter().map(|edge| edge.id).collect::<Vec<_>>().join(" -> "))
                .collect();
            return Ok(ConvertReport {
                status: "undecided",
                from,
                to_system: to.as_str().to_string(),
                result: None,
                relation: None,
                steps: Vec::new(),
                bridge: None,
                bridges: Vec::new(),
                rules,
                reasoning,
                reason: Some(Reason {
                    code: "bridge/conflict".to_string(),
                    message: format!(
                        "registered paths from `{}` to `{}` produce different target terms, so no single conversion is registered",
                        parsed.system.as_str(),
                        to.as_str()
                    ),
                    params: Some(serde_json::json!({ "paths": paths })),
                }),
            });
        }
        let Converted { path, converted, executed } = applicable.remove(0);
        let relation =
            if executed.iter().all(|(edge, _, _)| bridge::preserves_order(edge)) { "ordinal" } else { "image" };
        let result = OperandReport {
            system: to.as_str().to_string(),
            input: parsed.input.clone(),
            normalized: value_display(&converted),
        };
        let mut bridges = Vec::new();
        for (edge, input, output) in executed {
            let bridge_id = format!("bridge/{}@{}", edge.id, edge.version);
            push_rule(&mut rules, &bridge_id);
            reasoning.push(ReasoningStep::new(
                bridge_id,
                StepKind::Convert,
                serde_json::json!({
                    "from": edge.from,
                    "to": edge.to,
                    "preserves": edge.preserves,
                    "domain": edge.domain,
                    "input": input.clone(),
                    "output": output.clone(),
                }),
            ));
            bridges.push(edge.reference());
            steps.push(ConvertEdge {
                bridge: edge.reference(),
                from: edge.from.to_string(),
                to: edge.to.to_string(),
                input,
                output,
            });
        }
        Ok(ConvertReport {
            status: "converted",
            from,
            to_system: to.as_str().to_string(),
            result: Some(result),
            relation: Some(relation),
            steps,
            bridge: (path.len() == 1).then(|| path[0].reference()),
            bridges,
            rules,
            reasoning,
            reason: None,
        })
    }

    /// Evaluates a derivation hierarchy on one operand.
    ///
    /// The term is first converted to standard Buchholz form through registered
    /// order-preserving bridges; the hierarchy then runs on that term. A system
    /// without such a path, including `pss`, reports `undecided` instead of a
    /// guessed value.
    pub fn growth(
        &self,
        operand: Operand,
        hierarchy: growth::Hierarchy,
        index: u64,
        budget_limit: u64,
    ) -> Result<GrowthReport> {
        self.growth_with(operand, hierarchy, index, budget_limit, None)
    }

    /// Evaluates a hierarchy under an explicit ordinal basis or the default order.
    ///
    /// `None` keeps the established preference for Cantor normal form. A named
    /// basis either keeps the input representation (`native`) or converts to the
    /// requested system first, and the report names the basis that actually ran.
    pub fn growth_with(
        &self,
        operand: Operand,
        hierarchy: growth::Hierarchy,
        index: u64,
        budget_limit: u64,
        basis: Option<growth::Basis>,
    ) -> Result<GrowthReport> {
        self.growth_bounded(operand, hierarchy, index, budget_limit, basis, None)
    }

    /// Evaluates a hierarchy with an optional frame limit.
    ///
    /// When the limit is reached the report status is `running` and carries the
    /// resumable control state. A budget stop also carries the state, so another
    /// request can continue instead of evaluating from the beginning.
    pub fn growth_bounded(
        &self,
        operand: Operand,
        hierarchy: growth::Hierarchy,
        index: u64,
        budget_limit: u64,
        basis: Option<growth::Basis>,
        max_frames: Option<usize>,
    ) -> Result<GrowthReport> {
        let parsed = parse_operand(&operand)?;
        let mut rules = Vec::new();
        push_rule(&mut rules, parsed.rule_id());
        let mut reasoning = vec![parsed_step(&parsed)];

        let (value, steps, evaluated_in) = match growth_ordinal_with(&parsed.value, parsed.system, basis, &mut rules, &mut reasoning) {
            Ok(result) => result,
            Err(reason) => {
                return Ok(GrowthReport {
                    status: "undecided",
                    hierarchy: hierarchy.as_str().to_string(),
                    system: parsed.system.as_str().to_string(),
                    input: parsed.input.clone(),
                    normalized: parsed.normalized(),
                    ordinal: None,
                    basis: basis.map_or("cnf", growth::Basis::as_str).to_string(),
                    index,
                    value: None,
                    bridge: None,
                    bridges: Vec::new(),
                    steps: Vec::new(),
                    budget: Budget::new(budget_limit).report(),
                    rules,
                    reasoning,
                    state: None,
                    reason: Some(reason),
                });
            }
        };

        push_rule(&mut rules, hierarchy.rule_id());
        let mut budget = Budget::new(budget_limit);
        let mut session = growth::GrowthSession::new(hierarchy, &value, index);
        let (status, evaluated, state, reason) =
            drive_growth_session(&mut session, &mut budget, &mut reasoning, max_frames)?;
        let ordinal = match value.as_bocf() {
            Some(term) => match bridge::bocf_to_cnf(term) {
                Ok(cnf) => cnf.display(),
                Err(_) => term.display(),
            },
            None => value.display(),
        };
        let bridges: Vec<BridgeReference> = steps.iter().map(|step| step.bridge.clone()).collect();
        Ok(GrowthReport {
            status,
            hierarchy: hierarchy.as_str().to_string(),
            system: parsed.system.as_str().to_string(),
            input: parsed.input.clone(),
            normalized: parsed.normalized(),
            ordinal: Some(ordinal),
            basis: evaluated_in.to_string(),
            index,
            value: evaluated,
            bridge: (bridges.len() == 1).then(|| bridges[0].clone()),
            bridges,
            steps,
            budget: budget.report(),
            rules,
            reasoning,
            state,
            reason,
        })
    }

    /// Continues a growth evaluation from its recorded control state.
    pub fn growth_resume(
        &self,
        state: growth::GrowthStateRecord,
        budget_limit: u64,
        max_frames: Option<usize>,
    ) -> Result<GrowthReport> {
        let hierarchy = growth::Hierarchy::parse(&state.hierarchy).ok_or_else(|| {
            GogError::new(
                ErrorCode::InputOutOfDomain,
                format!("`{}` is not a registered hierarchy", state.hierarchy),
            )
        })?;
        let mut session = growth::GrowthSession::from_record(&state).map_err(GogError::from)?;
        let mut budget = Budget::new(budget_limit);
        let mut reasoning = Vec::new();
        let (status, evaluated, next_state, reason) =
            drive_growth_session(&mut session, &mut budget, &mut reasoning, max_frames)?;
        let mut rules = Vec::new();
        push_rule(&mut rules, hierarchy.rule_id());
        Ok(GrowthReport {
            status,
            hierarchy: hierarchy.as_str().to_string(),
            system: state.system.clone(),
            input: state.input.clone(),
            normalized: state.input.clone(),
            ordinal: None,
            basis: state.basis.clone(),
            index: state.index,
            value: evaluated,
            bridge: None,
            bridges: Vec::new(),
            steps: Vec::new(),
            budget: budget.report(),
            rules,
            reasoning,
            state: next_state,
            reason,
        })
    }
}

/// Advances a growth session and classifies its stop condition.
fn drive_growth_session(
    session: &mut growth::GrowthSession,
    budget: &mut Budget,
    reasoning: &mut Vec<ReasoningStep>,
    max_frames: Option<usize>,
) -> Result<(&'static str, Option<String>, Option<growth::GrowthStateRecord>, Option<Reason>)> {
    match session.advance(budget, reasoning, max_frames.unwrap_or(usize::MAX)).map_err(GogError::from) {
        Ok(growth::SessionOutcome::Done(number)) => Ok(("evaluated", Some(number.to_string()), None, None)),
        Ok(growth::SessionOutcome::Running) => Ok(("running", None, Some(session.record()), None)),
        Err(error) if error.code == ErrorCode::BudgetExhausted => {
            Ok(("budget-exhausted", None, Some(session.record()), Some(Reason::from_error(&error))))
        }
        Err(error)
            if matches!(
                error.code,
                ErrorCode::GrowthValueOverflow | ErrorCode::GrowthTooDeep | ErrorCode::GrowthNotApplicable
            ) =>
        {
            Ok(("undecided", None, None, Some(Reason::from_error(&error))))
        }
        Err(error) => Err(error),
    }
}

/// Converts an operand value for the growth layer.
///
/// CNF is preferred whenever the term has a CNF image, so the established
/// observation-index convention below epsilon-zero stays stable. Terms beyond
/// that fragment fall back to their Buchholz, Madore or Veblen representation.
fn growth_ordinal_with(
    value: &Value,
    system: SystemId,
    requested: Option<growth::Basis>,
    rules: &mut Vec<RuleReference>,
    reasoning: &mut Vec<ReasoningStep>,
) -> std::result::Result<(growth::Ordinal, Vec<ConvertEdge>, &'static str), Reason> {
    if let Some(basis) = requested {
        if basis == growth::Basis::Native {
            return match value {
                Value::Cnf(term) => Ok((growth::Ordinal::Cnf(term.clone()), Vec::new(), "cnf")),
                Value::Veblen(term) => Ok((growth::Ordinal::Veblen(term.clone()), Vec::new(), "veblen")),
                Value::Bocf(term) => Ok((growth::Ordinal::Bocf(term.clone()), Vec::new(), "bocf")),
                Value::Mocf(term) => Ok((growth::Ordinal::Mocf(term.clone()), Vec::new(), "mocf")),
                _ => Err(Reason::new(
                    "growth/no-native-basis",
                    format!(
                        "`{}` has no native growth evaluator; choose `cnf`, `bocf`, `mocf` or `veblen` explicitly",
                        system.as_str()
                    ),
                )),
            };
        }
        let target = match basis {
            growth::Basis::Cnf => SystemId::Cnf,
            growth::Basis::Veblen => SystemId::Veblen,
            growth::Basis::Bocf => SystemId::Bocf,
            growth::Basis::Mocf => SystemId::Mocf,
            growth::Basis::Native => unreachable!("native is handled before the conversion"),
        };
        let (converted, steps) = convert_for_growth(value, system, target, rules, reasoning)?;
        return match converted {
            Value::Cnf(term) => Ok((growth::Ordinal::Cnf(term), steps, "cnf")),
            Value::Veblen(term) => Ok((growth::Ordinal::Veblen(term), steps, "veblen")),
            Value::Bocf(term) => Ok((growth::Ordinal::Bocf(term), steps, "bocf")),
            Value::Mocf(term) => Ok((growth::Ordinal::Mocf(term), steps, "mocf")),
            other => Err(Reason::new(
                "internal",
                format!("a growth conversion to `{}` returned `{}`", basis.as_str(), value_display(&other)),
            )),
        };
    }
    if let Ok((Value::Cnf(term), steps)) = convert_for_growth(value, system, SystemId::Cnf, rules, reasoning) {
        return Ok((growth::Ordinal::Cnf(term), steps, "cnf"));
    }
    // A native Madore term keeps rule versions 4/5/10/11 even when a new
    // ordinal bridge to another collapsing notation exists.
    if system == SystemId::Mocf {
        let Value::Mocf(term) = value else {
            return Err(Reason::new("internal", "the parsed Madore system carried another value"));
        };
        return Ok((growth::Ordinal::Mocf(term.clone()), Vec::new(), "mocf"));
    }
    match convert_for_growth(value, system, SystemId::Bocf, rules, reasoning) {
        Ok((Value::Bocf(term), steps)) => return Ok((growth::Ordinal::Bocf(term), steps, "bocf")),
        Ok((other, _)) => {
            return Err(Reason::new("internal", format!("a growth conversion to `bocf` returned `{}`", value_display(&other))));
        }
        Err(_) => {}
    }
    if system != SystemId::Mocf {
        match convert_for_growth(value, system, SystemId::Mocf, rules, reasoning) {
            Ok((Value::Mocf(term), steps)) => return Ok((growth::Ordinal::Mocf(term), steps, "mocf")),
            Ok((other, _)) => {
                return Err(Reason::new(
                    "internal",
                    format!("a growth conversion to `mocf` returned `{}`", value_display(&other)),
                ));
            }
            Err(_) => {}
        }
    }
    match convert_for_growth(value, system, SystemId::Veblen, rules, reasoning) {
        Ok((Value::Veblen(term), steps)) => Ok((growth::Ordinal::Veblen(term), steps, "veblen")),
        Ok((other, _)) => {
            Err(Reason::new("internal", format!("a growth conversion to `veblen` returned `{}`", value_display(&other))))
        }
        Err(error) => Err(error),
    }
}

fn convert_for_growth(
    value: &Value,
    system: SystemId,
    target: SystemId,
    rules: &mut Vec<RuleReference>,
    reasoning: &mut Vec<ReasoningStep>,
) -> std::result::Result<(Value, Vec<ConvertEdge>), Reason> {
    if system == target {
        return Ok((value.clone(), Vec::new()));
    }
    let all_paths = bridge::paths(system, target);
    if all_paths.is_empty() {
        return Err(Reason::new(
            "bridge/unregistered",
            format!(
                "no registered bridge converts `{}` to `{}`, so the derivation hierarchy has no ordinal input",
                system.as_str(),
                target.as_str()
            ),
        ));
    }
    let paths: Vec<_> = all_paths.into_iter().filter(|path| path.iter().all(|edge| bridge::preserves_order(edge))).collect();
    if paths.is_empty() {
        return Err(Reason::new(
            "bridge/out-of-domain",
            format!(
                "the registered path from `{}` to `{}` is a translation without a proven order-preservation claim, so it cannot supply an ordinal input",
                system.as_str(),
                target.as_str()
            ),
        ));
    }
    struct Converted {
        path: Vec<&'static BridgeMeta>,
        converted: Value,
        executed: Vec<(&'static BridgeMeta, String, String)>,
    }
    let mut applicable: Vec<Converted> = Vec::new();
    let mut last_error = None;
    for path in paths {
        match convert_path_edges(value, system, &path) {
            Ok((converted, executed)) => applicable.push(Converted { path, converted, executed }),
            Err(error) => last_error = Some(error),
        }
    }
    if applicable.is_empty() {
        let error =
            last_error.unwrap_or_else(|| GogError::new(ErrorCode::BridgeUnregistered, "no bridge accepted this input"));
        return Err(Reason::from_error(&error));
    }
    let first_text = value_display(&applicable[0].converted);
    if applicable.iter().any(|candidate| value_display(&candidate.converted) != first_text) {
        let paths: Vec<String> = applicable
            .iter()
            .map(|candidate| candidate.path.iter().map(|edge| edge.id).collect::<Vec<_>>().join(" -> "))
            .collect();
        return Err(Reason {
            code: "bridge/conflict".to_string(),
            message: format!(
                "order-preserving paths from `{}` to `{}` disagree, so no single growth input is registered",
                system.as_str(),
                target.as_str()
            ),
            params: Some(serde_json::json!({ "paths": paths })),
        });
    }
    let Converted { converted, executed, .. } = applicable.remove(0);
    let mut steps = Vec::new();
    for (edge, input, output) in executed {
        let bridge_id = format!("bridge/{}@{}", edge.id, edge.version);
        push_rule(rules, &bridge_id);
        reasoning.push(ReasoningStep::new(
            bridge_id,
            StepKind::Convert,
            serde_json::json!({
                "from": edge.from,
                "to": edge.to,
                "preserves": edge.preserves,
                "domain": edge.domain,
                "input": input.clone(),
                "output": output.clone(),
            }),
        ));
        steps.push(ConvertEdge {
            bridge: edge.reference(),
            from: edge.from.to_string(),
            to: edge.to.to_string(),
            input,
            output,
        });
    }
    Ok((converted, steps))
}

impl vm::State for Value {
    fn render(&self) -> String {
        value_display(self)
    }
}

impl vm::State for goodstein::Goodstein {
    fn render(&self) -> String {
        self.display()
    }
}

impl vm::State for hydra::Hydra {
    fn render(&self) -> String {
        self.display()
    }
}

fn fs_rule_id(state: &Value) -> &'static str {
    match state {
        Value::Cnf(_) => "cnf/fundamental-sequence@1",
        Value::Bms(_) => "bms/fundamental-sequence@1",
        Value::Veblen(_) => "veblen/fundamental-sequence@1",
        Value::Bocf(_) => "bocf/fundamental-sequence@2",
        Value::Mocf(_) => "mocf/fundamental-sequence@1",
        Value::Hydra(_) => "hydra/fundamental-sequence@1",
        Value::Pss(_) => "pss/fundamental-sequence@1",
        Value::ZeroY(_) => "0y/fundamental-sequence@1",
        Value::Nat(_) | Value::Goodstein(_) => "rule/not-applicable",
    }
}

struct FsProgram;

impl Program for FsProgram {
    type State = Value;
    type Input = u64;
    type Event = serde_json::Value;

    fn rule(&self, state: &Value) -> &'static str {
        fs_rule_id(state)
    }

    fn exec(&self, state: &Value, index: &u64, cx: &mut Context<'_>) -> Result<Outcome<Value, serde_json::Value>> {
        let index = *index;
        let (budget, trace) = cx.work();
        match state {
            Value::Cnf(value) => match cnf::expand(value, index, budget, trace)? {
                cnf::FsOutcome::Expanded(next) => Ok(Outcome::Advanced {
                    event: serde_json::json!({
                        "rule": "cnf/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    }),
                    next: Value::Cnf(next),
                }),
                cnf::FsOutcome::NotApplicable(reason) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::Bms(value) => match bms::expand_recorded(value, index, budget, trace)? {
                (bms::FsOutcome::Expanded(next), record) => {
                    let mut event = serde_json::json!({
                        "rule": "bms/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    });
                    if let Some(record) = record {
                        event["bms"] = serde_json::to_value(record).unwrap_or(serde_json::Value::Null);
                    }
                    Ok(Outcome::Advanced { event, next: Value::Bms(next) })
                }
                (bms::FsOutcome::NotApplicable(reason), _) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::Veblen(value) => match veblen::expand(value, index, budget, trace)? {
                veblen::FsOutcome::Expanded(next) => Ok(Outcome::Advanced {
                    event: serde_json::json!({
                        "rule": "veblen/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    }),
                    next: Value::Veblen(next),
                }),
                veblen::FsOutcome::NotApplicable(reason) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::Bocf(value) => match bocf::expand(value, index, budget, trace)? {
                bocf::FsOutcome::Expanded(next) => Ok(Outcome::Advanced {
                    event: serde_json::json!({
                        "rule": "bocf/fundamental-sequence@2",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    }),
                    next: Value::Bocf(next),
                }),
                bocf::FsOutcome::NotApplicable(reason) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::Mocf(value) => match mocf::expand(value, index, budget, trace)? {
                mocf::FsOutcome::Expanded(next) => Ok(Outcome::Advanced {
                    event: serde_json::json!({
                        "rule": "mocf/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    }),
                    next: Value::Mocf(next),
                }),
                mocf::FsOutcome::NotApplicable(reason) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::Hydra(value) => match hydra::expand(value, index, budget, trace)? {
                hydra::FsOutcome::Expanded(next) => Ok(Outcome::Advanced {
                    event: serde_json::json!({
                        "rule": "hydra/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    }),
                    next: Value::Hydra(next),
                }),
                hydra::FsOutcome::NotApplicable(reason) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::Pss(value) => match pss::expand(value, index, budget, trace)? {
                pss::FsOutcome::Expanded(next) => Ok(Outcome::Advanced {
                    event: serde_json::json!({
                        "rule": "pss/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    }),
                    next: Value::Pss(next),
                }),
                pss::FsOutcome::NotApplicable(reason) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::ZeroY(value) => match y::expand(value, index, budget, trace)? {
                y::FsOutcome::Expanded(next) => Ok(Outcome::Advanced {
                    event: serde_json::json!({
                        "rule": "0y/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    }),
                    next: Value::ZeroY(next),
                }),
                y::FsOutcome::NotApplicable(reason) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::Nat(_) => Ok(Outcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "the `nat` system has no fundamental-sequence rule",
            ))),
            Value::Goodstein(_) => Ok(Outcome::NotApplicable(Reason::new(
                "rule/not-applicable",
                "the `goodstein` system has no fundamental-sequence rule, use the Goodstein step",
            ))),
        }
    }
}

struct GoodsteinProgram;

impl Program for GoodsteinProgram {
    type State = goodstein::Goodstein;
    type Input = ();
    type Event = serde_json::Value;

    fn rule(&self, _state: &Self::State) -> &'static str {
        "goodstein/step@1"
    }

    fn exec(&self, state: &Self::State, _input: &(), cx: &mut Context<'_>) -> Result<Outcome<Self::State, Self::Event>> {
        cx.charge(1)?;
        let before = state.to_cnf().display();
        match state.step()? {
            goodstein::StepOutcome::Stepped(next) => Ok(Outcome::Advanced {
                event: serde_json::json!({
                    "rule": "bump-base-and-decrement",
                    "from": state.display(),
                    "to": next.display(),
                    "ordinal_before": before,
                    "ordinal_after": next.to_cnf().display(),
                }),
                next,
            }),
            goodstein::StepOutcome::Finished => Ok(Outcome::Halted),
        }
    }
}

struct HydraChopProgram;

impl Program for HydraChopProgram {
    type State = hydra::Hydra;
    type Input = u64;
    type Event = serde_json::Value;

    fn rule(&self, _state: &Self::State) -> &'static str {
        "hydra/step@1"
    }

    fn exec(&self, state: &Self::State, copies: &u64, cx: &mut Context<'_>) -> Result<Outcome<Self::State, Self::Event>> {
        cx.charge(1)?;
        let before = state.to_cnf().display();
        match state.chop(*copies)? {
            hydra::ChopOutcome::Chopped(next) => Ok(Outcome::Advanced {
                event: serde_json::json!({
                    "rule": "chop-rightmost-head",
                    "from": state.display(),
                    "to": next.display(),
                    "copies": copies.to_string(),
                    "ordinal_before": before,
                    "ordinal_after": next.to_cnf().display(),
                }),
                next,
            }),
            hydra::ChopOutcome::Finished => Ok(Outcome::Halted),
        }
    }
}

fn serialize_u64<S>(value: &u64, serializer: S) -> std::result::Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    serializer.serialize_str(&value.to_string())
}

fn parse_operand(operand: &Operand) -> Result<Parsed> {
    let value = match operand.system {
        SystemId::Nat => Value::Nat(nat::NatTerm::parse(&operand.term)?),
        SystemId::Cnf => Value::Cnf(cnf::parse(&operand.term)?),
        SystemId::Bms => Value::Bms(bms::parse(&operand.term)?),
        SystemId::Veblen => Value::Veblen(veblen::parse(&operand.term)?),
        SystemId::Bocf => Value::Bocf(bocf::parse(&operand.term)?),
        SystemId::Mocf => Value::Mocf(mocf::parse(&operand.term)?),
        SystemId::Hydra => Value::Hydra(hydra::parse(&operand.term)?),
        SystemId::Goodstein => Value::Goodstein(goodstein::parse(&operand.term)?),
        SystemId::Pss => Value::Pss(pss::parse(&operand.term)?),
        SystemId::ZeroY => Value::ZeroY(y::parse(&operand.term)?),
    };
    Ok(Parsed { system: operand.system, input: operand.term.clone(), value })
}

fn operand_report(parsed: &Parsed) -> OperandReport {
    OperandReport { system: parsed.system.as_str().to_string(), input: parsed.input.clone(), normalized: parsed.normalized() }
}

fn parsed_step(parsed: &Parsed) -> ReasoningStep {
    ReasoningStep::new(
        parsed.rule_id(),
        StepKind::Parse,
        serde_json::json!({
            "system": parsed.system.as_str(),
            "from": parsed.input,
            "to": parsed.normalized(),
        }),
    )
}

fn compare_values(left: &Value, right: &Value) -> Result<Ordering> {
    match (left, right) {
        (Value::Nat(left), Value::Nat(right)) => Ok(left.compare(right)),
        (Value::Cnf(left), Value::Cnf(right)) => Ok(left.compare(right)),
        (Value::Bms(left), Value::Bms(right)) => Ok(left.compare(right)),
        (Value::Veblen(left), Value::Veblen(right)) => Ok(left.compare(right)),
        (Value::Bocf(left), Value::Bocf(right)) => Ok(left.compare(right)),
        (Value::Mocf(left), Value::Mocf(right)) => Ok(left.compare(right)),
        (Value::Hydra(left), Value::Hydra(right)) => Ok(left.compare(right)),
        (Value::Goodstein(left), Value::Goodstein(right)) => Ok(left.compare(right)),
        (Value::Pss(left), Value::Pss(right)) => Ok(left.compare(right)),
        (Value::ZeroY(left), Value::ZeroY(right)) => Ok(left.compare(right)),
        _ => Err(GogError::new(ErrorCode::Internal, "compared values from different systems without a registered bridge")),
    }
}

fn convert_path(value: &Value, from: SystemId, path: &[&'static BridgeMeta]) -> Result<Value> {
    convert_path_edges(value, from, path).map(|(converted, _)| converted)
}

/// Applies every edge and records the term that entered and left it.
fn convert_path_edges(
    value: &Value,
    from: SystemId,
    path: &[&'static BridgeMeta],
) -> Result<(Value, Vec<(&'static BridgeMeta, String, String)>)> {
    let mut current = value.clone();
    let mut system = from;
    let mut steps = Vec::new();
    for edge in path {
        let target = SystemId::parse(edge.to)
            .ok_or_else(|| GogError::new(ErrorCode::Internal, format!("bridge `{}` names an unknown target", edge.id)))?;
        let input = value_display(&current);
        let next = convert_value(&current, system, target)?;
        let output = value_display(&next);
        steps.push((*edge, input, output));
        current = next;
        system = target;
    }
    Ok((current, steps))
}

fn convert_value(value: &Value, from: SystemId, to: SystemId) -> Result<Value> {
    match (from, to) {
        (SystemId::Nat, SystemId::Cnf) => match value {
            Value::Nat(value) => Ok(Value::Cnf(bridge::nat_to_cnf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "nat-to-cnf received a non-nat value")),
        },
        (SystemId::Cnf, SystemId::Nat) => match value {
            Value::Cnf(value) => Ok(Value::Nat(bridge::cnf_to_nat(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "cnf-to-nat received a non-cnf value")),
        },
        (SystemId::Cnf, SystemId::Veblen) => match value {
            Value::Cnf(value) => Ok(Value::Veblen(bridge::cnf_to_veblen(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "cnf-to-veblen received a non-cnf value")),
        },
        (SystemId::Veblen, SystemId::Cnf) => match value {
            Value::Veblen(value) => Ok(Value::Cnf(bridge::veblen_to_cnf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "veblen-to-cnf received a non-veblen value")),
        },
        (SystemId::Cnf, SystemId::Bocf) => match value {
            Value::Cnf(value) => Ok(Value::Bocf(bridge::cnf_to_bocf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "cnf-to-bocf received a non-cnf value")),
        },
        (SystemId::Bocf, SystemId::Cnf) => match value {
            Value::Bocf(value) => Ok(Value::Cnf(bridge::bocf_to_cnf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "bocf-to-cnf received a non-bocf value")),
        },
        (SystemId::Cnf, SystemId::Mocf) => match value {
            Value::Cnf(value) => Ok(Value::Mocf(bridge::cnf_to_mocf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "cnf-to-mocf received a non-cnf value")),
        },
        (SystemId::Mocf, SystemId::Cnf) => match value {
            Value::Mocf(value) => Ok(Value::Cnf(bridge::mocf_to_cnf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "mocf-to-cnf received a non-mocf value")),
        },
        (SystemId::Cnf, SystemId::Hydra) => match value {
            Value::Cnf(value) => Ok(Value::Hydra(bridge::cnf_to_hydra(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "cnf-to-hydra received a non-cnf value")),
        },
        (SystemId::Hydra, SystemId::Cnf) => match value {
            Value::Hydra(value) => Ok(Value::Cnf(bridge::hydra_to_cnf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "hydra-to-cnf received a non-hydra value")),
        },
        (SystemId::Cnf, SystemId::Goodstein) => match value {
            Value::Cnf(value) => Ok(Value::Goodstein(bridge::cnf_to_goodstein(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "cnf-to-goodstein received a non-cnf value")),
        },
        (SystemId::Goodstein, SystemId::Cnf) => match value {
            Value::Goodstein(value) => Ok(Value::Cnf(bridge::goodstein_to_cnf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "goodstein-to-cnf received a non-goodstein value")),
        },
        (SystemId::Veblen, SystemId::Bocf) => match value {
            Value::Veblen(value) => Ok(Value::Bocf(bridge::veblen_to_bocf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "veblen-to-bocf received a non-veblen value")),
        },
        (SystemId::Bocf, SystemId::Veblen) => match value {
            Value::Bocf(value) => Ok(Value::Veblen(bridge::bocf_to_veblen(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "bocf-to-veblen received a non-bocf value")),
        },
        (SystemId::Nat, SystemId::Bms) => match value {
            Value::Nat(value) => Ok(Value::Bms(bridge::nat_to_bms(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "nat-to-bms received a non-nat value")),
        },
        (SystemId::Bms, SystemId::Nat) => match value {
            Value::Bms(value) => Ok(Value::Nat(bridge::bms_to_nat(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "bms-to-nat received a non-bms value")),
        },
        (SystemId::Bms, SystemId::Cnf) => match value {
            Value::Bms(value) => Ok(Value::Cnf(bridge::bms_to_cnf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "bms-to-cnf received a non-bms value")),
        },
        (SystemId::Cnf, SystemId::Bms) => match value {
            Value::Cnf(value) => Ok(Value::Bms(bridge::cnf_to_bms(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "cnf-to-bms received a non-cnf value")),
        },
        (SystemId::Pss, SystemId::Bocf) => match value {
            Value::Pss(value) => Ok(Value::Bocf(bridge::pss_to_bocf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "pss-to-bocf received a non-pss value")),
        },
        (SystemId::Veblen, SystemId::Mocf) => match value {
            Value::Veblen(value) => Ok(Value::Mocf(bridge::veblen_to_mocf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "veblen-to-mocf received a non-veblen value")),
        },
        (SystemId::Mocf, SystemId::Veblen) => match value {
            Value::Mocf(value) => Ok(Value::Veblen(bridge::mocf_to_veblen(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "mocf-to-veblen received a non-mocf value")),
        },
        _ => Err(GogError::new(
            ErrorCode::BridgeUnregistered,
            format!("no conversion from `{}` to `{}` is registered", from.as_str(), to.as_str()),
        )),
    }
}

fn value_display(value: &Value) -> String {
    match value {
        Value::Nat(value) => value.display(),
        Value::Cnf(value) => value.display(),
        Value::Bms(value) => value.display(),
        Value::Veblen(value) => value.display(),
        Value::Bocf(value) => value.display(),
        Value::Mocf(value) => value.display(),
        Value::Hydra(value) => value.display(),
        Value::Goodstein(value) => value.display(),
        Value::Pss(value) => value.display(),
        Value::ZeroY(value) => value.display(),
    }
}

fn comparison_rule(system: SystemId) -> &'static str {
    match system {
        SystemId::Nat => "nat/size-order@1",
        SystemId::Cnf => "cnf/order@1",
        SystemId::Bms => "bms/order@1",
        SystemId::Veblen => "veblen/order@1",
        SystemId::Bocf => "bocf/order@1",
        SystemId::Mocf => "mocf/order@1",
        SystemId::Hydra => "hydra/order@1",
        SystemId::Goodstein => "goodstein/order@1",
        SystemId::Pss => "pss/order@1",
        SystemId::ZeroY => "0y/order@1",
    }
}

fn normalize_rule(system: SystemId) -> &'static str {
    match system {
        SystemId::Nat => "nat/normalize@1",
        SystemId::Cnf => "cnf/normalize@1",
        SystemId::Bms => "bms/normalize@1",
        SystemId::Veblen => "veblen/normalize@1",
        SystemId::Bocf => "bocf/normalize@1",
        SystemId::Mocf => "mocf/normalize@1",
        SystemId::Hydra => "hydra/normalize@1",
        SystemId::Goodstein => "goodstein/normalize@1",
        SystemId::Pss => "pss/normalize@1",
        SystemId::ZeroY => "0y/normalize@1",
    }
}

fn relation(ordering: Ordering) -> &'static str {
    match ordering {
        Ordering::Less => "lt",
        Ordering::Equal => "eq",
        Ordering::Greater => "gt",
    }
}

fn push_rule(rules: &mut Vec<RuleReference>, id: &str) {
    if rules.iter().any(|rule| rule.id == id) {
        return;
    }
    if let Some(meta) = rules::find(id) {
        rules.push(meta.reference());
    }
}

fn exact_step(rule: &str, basis: &str, value: &str) -> ReasoningStep {
    ReasoningStep::new(rule, StepKind::Value, serde_json::json!({ "basis": basis, "value": value }))
}

fn exact_rank(
    parsed: &Parsed,
    kind: ComparisonKind,
    value: String,
    rules: Vec<RuleReference>,
    reasoning: Vec<ReasoningStep>,
) -> RankReport {
    RankReport {
        status: "exact",
        kind: kind.as_str(),
        system: parsed.system.as_str().to_string(),
        input: parsed.input.clone(),
        normalized: parsed.normalized(),
        value: Some(value),
        lower: None,
        upper: None,
        rules,
        reasoning,
        reason: None,
    }
}

fn undecided_rank(
    parsed: &Parsed,
    kind: ComparisonKind,
    rules: Vec<RuleReference>,
    reasoning: Vec<ReasoningStep>,
    reason: Reason,
) -> RankReport {
    RankReport {
        status: "undecided",
        kind: kind.as_str(),
        system: parsed.system.as_str().to_string(),
        input: parsed.input.clone(),
        normalized: parsed.normalized(),
        value: None,
        lower: None,
        upper: None,
        rules,
        reasoning,
        reason: Some(reason),
    }
}

fn undecided_compare(
    kind: &'static str,
    left: OperandReport,
    right: OperandReport,
    rules: Vec<RuleReference>,
    reasoning: Vec<ReasoningStep>,
    reason: Reason,
) -> CompareReport {
    CompareReport {
        status: "undecided",
        kind,
        left,
        right,
        relation: None,
        compared_in: None,
        converted_left: None,
        converted_right: None,
        bridge: None,
        bridges: Vec::new(),
        rules,
        reasoning,
        reason: Some(reason),
    }
}
