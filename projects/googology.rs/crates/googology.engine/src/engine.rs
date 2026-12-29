//! 调度器：预算、比较类型、桥与推导记录。
//!
//! 引擎只做系统路由，不把各系统的项压平成单一的
//! AST。`Value` 是不透明系统值的枚举，仅用于调度。

use std::cmp::Ordering;

use serde::Serialize;

use crate::{
    rules, systems,
    vm::{self, Context, Mode, Outcome, Program},
};
use googology_bridge::{self as bridge, BridgeMeta, BridgeReference};
use googology_growth as growth;
use googology_ordinal::{bocf, cnf, mocf, nat, veblen};
use googology_rewrite::{bms, goodstein, hydra, omega_y, one_y, prss, pss, y};
use googology_types::{
    budget::{Budget, BudgetReport},
    error::{ErrorCode, GogError, Result},
    reasoning::{Reason, ReasoningStep, RuleMeta, RuleReference, StepKind},
    system::{ComparisonKind, SystemId, SystemInfo},
};

/// 一个带系统限定的项。
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Operand {
    /// 记法系统。
    pub system: SystemId,
    /// 表层文本。
    pub term: String,
}

impl Operand {
    /// 创建操作数。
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
    Prss(prss::Prss),
    ZeroY(y::ZeroY),
    OneY(one_y::OneY),
    OmegaY(omega_y::OmegaY),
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
            Value::Prss(value) => value.display(),
            Value::ZeroY(value) => value.display(),
            Value::OneY(value) => value.display(),
            Value::OmegaY(value) => value.display(),
        }
    }

    fn rule_id(&self) -> &'static str {
        if self.system == SystemId::Bms {
            return match &self.value {
                Value::Bms(matrix) if matrix.height() >= 2 => "bms/syntax@2",
                _ => "bms/syntax@1",
            };
        }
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
            SystemId::Prss => "prss/syntax@1",
            SystemId::ZeroY => "0-y/syntax@1",
            SystemId::OneY => "1-y/syntax@1",
            SystemId::OmegaY => "w-y/syntax@1",
        }
    }
}

/// 解析之后的一个操作数。
#[derive(Debug, Clone, Serialize)]
pub struct OperandReport {
    /// 记法系统。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 同一系统中的规范文本。
    pub normalized: String,
}

/// 携带系统及其规则版本的解析结果。
#[derive(Debug, Clone, Serialize)]
pub struct ParseReport {
    /// 记法系统。
    pub system: String,
    /// 该系统已实现的规则版本。
    pub version: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 同一系统中的规范文本。
    pub normalized: String,
    /// 解析与规范化所使用的规则。
    pub rules: Vec<RuleReference>,
}

/// 比较报告。
#[derive(Debug, Clone, Serialize)]
pub struct CompareReport {
    /// `decided` 或 `undecided`。
    pub status: &'static str,
    /// 被请求或被应用的比较类型。
    pub kind: &'static str,
    /// 左操作数。
    pub left: OperandReport,
    /// 右操作数。
    pub right: OperandReport,
    /// `lt`、`eq` 或 `gt`。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub relation: Option<&'static str>,
    /// 决定性比较在其上运行的系统。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub compared_in: Option<String>,
    /// 使用桥规范化后的左侧文本，仅当使用了桥时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub converted_left: Option<String>,
    /// 使用桥规范化后的右侧文本，仅当使用了桥时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub converted_right: Option<String>,
    /// 当恰好使用了一条边时，为该比较提供依据的桥。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridge: Option<BridgeReference>,
    /// 当使用多边路径时，按最短路径优先给出的完整桥链。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bridges: Vec<BridgeReference>,
    /// 该结论所使用的规则。
    pub rules: Vec<RuleReference>,
    /// 有序推导。
    pub reasoning: Vec<ReasoningStep>,
    /// 当判定未定时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// 一个有依据的界。
#[derive(Debug, Clone, Serialize)]
pub struct Bound {
    /// 界的值。
    pub value: String,
    /// 为该界提供依据的规则。
    pub rule: RuleReference,
}

/// 评级报告。
#[derive(Debug, Clone, Serialize)]
pub struct RankReport {
    /// `exact`、`interval` 或 `undecided`。
    pub status: &'static str,
    /// 被请求的类型或原生类型。
    pub kind: &'static str,
    /// 记法系统。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 规范文本。
    pub normalized: String,
    /// 当状态为 `exact` 时的精确值。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<String>,
    /// 当状态为 `interval` 时的下界。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lower: Option<Bound>,
    /// 当状态为 `interval` 时的上界。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub upper: Option<Bound>,
    /// 该结论所使用的规则。
    pub rules: Vec<RuleReference>,
    /// 有序推导。
    pub reasoning: Vec<ReasoningStep>,
    /// 当判定未定时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// 一次基本列观察。
#[derive(Debug, Clone, Serialize)]
pub struct FsReport {
    /// `expanded`、`not-applicable` 或 `budget-exhausted`。
    pub status: &'static str,
    /// 记法系统。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 规范文本。
    pub normalized: String,
    /// 请求的观察指标。
    pub index: u64,
    /// 当状态为 `expanded` 时的展开项。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<String>,
    /// 预算快照。
    pub budget: BudgetReport,
    /// 该次观察所使用的规则。
    pub rules: Vec<RuleReference>,
    /// 有序推导。
    pub reasoning: Vec<ReasoningStep>,
    /// 当没有发生展开时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
    /// 当系统为 `bms` 时的结构化 BM4 切分。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bms: Option<bms::ExpansionRecord>,
    /// 当系统为 `0-y` 时的结构化块复制切分。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub y: Option<y::BlockRecord>,
    /// 当系统为 `pss` 或 `prss` 时的结构化块展开记录。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub block: Option<googology_presentation::diagram::DiagramBlock>,
}

/// 一个确定性的推导步。
#[derive(Debug, Clone, Serialize)]
pub struct StepReport {
    /// `stepped`、`finished` 或 `not-applicable`。
    pub status: &'static str,
    /// 记法系统。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 规范文本。
    pub normalized: String,
    /// 当状态为 `stepped` 时的下一项。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<String>,
    /// 该步之前的序数评级。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ordinal_before: Option<String>,
    /// 该步之后的序数评级。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ordinal_after: Option<String>,
    /// 该步所使用的规则。
    pub rules: Vec<RuleReference>,
    /// 有序推导。
    pub reasoning: Vec<ReasoningStep>,
    /// 当没有发生步时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// 一条已执行的桥边，以及它实际见到的中间项。
#[derive(Debug, Clone, Serialize)]
pub struct ConvertEdge {
    /// 被应用的桥。
    pub bridge: BridgeReference,
    /// 该边的源系统。
    pub from: String,
    /// 该边的目标系统。
    pub to: String,
    /// 提供给该边的项。
    pub input: String,
    /// 该边产生的项。
    pub output: String,
}

/// 转换报告。
#[derive(Debug, Clone, Serialize)]
pub struct ConvertReport {
    /// `converted` 或 `undecided`。
    pub status: &'static str,
    /// 源操作数。
    pub from: OperandReport,
    /// 目标系统。
    pub to_system: String,
    /// 当状态为 `converted` 时的转换结果操作数。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub result: Option<OperandReport>,
    /// 所执行路径上最弱的保持声明。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub relation: Option<&'static str>,
    /// 每条桥边的执行记录，包含输入与输出。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<ConvertEdge>,
    /// 当恰好使用了一条边时为该转换提供依据的桥。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridge: Option<BridgeReference>,
    /// 当使用多边路径时，按最短路径优先给出的完整桥链。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bridges: Vec<BridgeReference>,
    /// 该结论所使用的规则。
    pub rules: Vec<RuleReference>,
    /// 有序推导。
    pub reasoning: Vec<ReasoningStep>,
    /// 当没有适用的已注册转换时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// 一次快速增长层级求值。
#[derive(Debug, Clone, Serialize)]
pub struct GrowthReport {
    /// `evaluated`、`undecided` 或 `budget-exhausted`。
    pub status: &'static str,
    /// 被求值的层级：`fgh` 或 `hardy`。
    pub hierarchy: String,
    /// 记法系统。
    pub system: String,
    /// 按提供原样保存的表层文本。
    pub input: String,
    /// 规范文本。
    pub normalized: String,
    /// 该层级使用的序数，以 Cantor 标准形表示。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ordinal: Option<String>,
    /// 实际运行了其规则的序数表示。
    pub basis: String,
    /// 观察指标。
    pub index: u64,
    /// 当状态为 `evaluated` 时的求值结果。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<String>,
    /// 当恰好使用了一条边时产生该 CNF 序数的桥。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bridge: Option<BridgeReference>,
    /// 用于到达该 CNF 序数的完整桥链。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bridges: Vec<BridgeReference>,
    /// 用于到达该序数的每条桥边的执行记录。
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub steps: Vec<ConvertEdge>,
    /// 预算快照。
    pub budget: BudgetReport,
    /// 该次求值所使用的规则。
    pub rules: Vec<RuleReference>,
    /// 有序推导。
    pub reasoning: Vec<ReasoningStep>,
    /// 当求值在得到值之前停止时可续跑的控制状态。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub state: Option<growth::GrowthStateRecord>,
    /// 当没有产生值时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// 一次统一驱动请求的动作。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DriveOp {
    /// 基本列观察。
    Fs,
    /// 确定性推导步，例如 Goodstein 增基。
    Step,
    /// 带显式复制次数的 Hydra 砍头。
    Chop,
}

impl DriveOp {
    /// 解析文档化的线路拼写。
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "fs" => Some(DriveOp::Fs),
            "step" => Some(DriveOp::Step),
            "chop" => Some(DriveOp::Chop),
            _ => None,
        }
    }

    /// 规范的线路拼写。
    pub const fn as_str(self) -> &'static str {
        match self {
            DriveOp::Fs => "fs",
            DriveOp::Step => "step",
            DriveOp::Chop => "chop",
        }
    }
}

/// 一次统一驱动请求的结果。
#[derive(Debug, Clone, Serialize)]
pub struct DriveReport {
    /// `completed`、`halted`、`not-applicable`、`budget-exhausted` 或 `cancelled`。
    pub status: &'static str,
    /// 被驱动的动作。
    pub op: &'static str,
    /// 记法系统。
    pub system: String,
    /// 规则版本。
    pub version: String,
    /// 源项文本。
    pub source: String,
    /// 最后一条已提交步之后的项。
    pub current: String,
    /// 已提交步的数量。
    pub advanced: usize,
    /// 第一个未提交的尝试的位置。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub offset: Option<usize>,
    /// 携带其实际指令的已提交步。
    pub steps: Vec<vm::Edge>,
    /// 该请求所使用的规则。
    pub rules: Vec<RuleReference>,
    /// 共享的预算快照。
    pub budget: BudgetReport,
    /// 当请求在消耗完所有指令之前停止时存在。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<Reason>,
}

/// 无状态调度器。
#[derive(Debug, Default, Clone, Copy)]
pub struct Engine;

/// 一次被驱动请求的已提交步数量的硬上限。
const MAX_DRIVE_STEPS: usize = 10_000;

impl Engine {
    /// 能力矩阵。
    pub fn systems(&self) -> Vec<SystemInfo> {
        systems::systems()
    }

    /// 所有规则。
    pub fn rules(&self) -> Vec<&'static RuleMeta> {
        rules::all().collect()
    }

    /// 所有桥。
    pub fn bridges(&self) -> &'static [BridgeMeta] {
        bridge::BRIDGES
    }

    /// 解析并规范化一个操作数。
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

    /// 解析保留字面书写形式的记法。
    ///
    /// Hydra 砍头作用于书写的树，而比较、评级与
    /// 基本列读取同一序数的规范树。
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

    /// 比较两个操作数，可选地在显式比较类型下进行。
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
            let bms_multi = left.system == SystemId::Bms
                && matches!((&left.value, &right.value), (Value::Bms(l), Value::Bms(r)) if l.height() >= 2 || r.height() >= 2);
            if bms_multi && kind == Some(ComparisonKind::OrdinalOrder) {
                return Err(GogError::new(
                    ErrorCode::CompareKindNotSupported,
                    "multi-row BM4 matrices only carry the declared lexicographic notation order; the ordinal-order claim stays with the height-one canonical subdomain",
                ));
            }
            let effective = if bms_multi {
                ComparisonKind::NotationOrder
            }
            else {
                kind.unwrap_or_else(|| systems::native_kind(left.system))
            };
            if !bms_multi && effective != systems::native_kind(left.system) {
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
            let rule = if bms_multi { "bms/order@2" } else { comparison_rule(left.system) };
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
            let Some(last) = path.last()
            else {
                continue;
            };
            let Some(target) = SystemId::parse(last.to)
            else {
                continue;
            };
            let result = if convert_left {
                convert_path(&left.value, left.system, &path).and_then(|converted| {
                    let text = value_display(&converted);
                    let ordering = compare_bridged(&converted, &right.value, target)?;
                    Ok((converted, right.value.clone(), Some(text), None, ordering))
                })
            }
            else {
                convert_path(&right.value, right.system, &path).and_then(|converted| {
                    let text = value_display(&converted);
                    let ordering = compare_bridged(&left.value, &converted, target)?;
                    Ok((left.value.clone(), converted, None, Some(text), ordering))
                })
            };
            match result {
                Ok((_left_value, _right_value, converted_left, converted_right, ordering)) => {
                    applicable.push(Attempt { path, converted_left, converted_right, compared_in: target, ordering });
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

    /// 推导精确评级，或报告没有规则能判定它。
    ///
    /// 不带显式类型的评级请求要求序数读法。
    /// 原生类型只决定同系统的 `compare`；像 PSS 字典序
    /// 那样的记法序并不是序数评级。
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
                Value::Prss(value) => {
                    if let Ok(ordinal) = bridge::prss_to_cnf(value) {
                        let rule = "prss/ordinal-value@1";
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
                            "the primitive-sequence word is not in the canonical fragment assigned an ordinal value; its notation order and fundamental sequences remain available",
                        ),
                    ))
                }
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
                Value::OneY(_) => Ok(undecided_rank(
                    &parsed,
                    effective,
                    rules,
                    reasoning,
                    Reason::new(
                        "rule/unavailable",
                        "1-Y has no registered ordinal value; its notation order and official finite expansion are implemented separately",
                    ),
                )),
                Value::OmegaY(_) => Ok(undecided_rank(
                    &parsed,
                    effective,
                    rules,
                    reasoning,
                    Reason::new(
                        "rule/unavailable",
                        "w-y has no registered ordinal value; its notation order and official finite expansion are implemented separately",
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

    /// 观察一个基本列步。
    pub fn fs(&self, system: SystemId, term: &str, index: u64, budget_limit: u64) -> Result<FsReport> {
        self.fs_with_options(system, term, index, budget_limit, false)
    }

    /// 观察一个基本列步；`leg_based_ascension` 仅适用于 ω-Y 的官方升支变体。
    pub fn fs_with_options(
        &self,
        system: SystemId,
        term: &str,
        index: u64,
        budget_limit: u64,
        leg_based_ascension: bool,
    ) -> Result<FsReport> {
        if leg_based_ascension && system != SystemId::OmegaY {
            return Err(GogError::new(
                ErrorCode::NativeArgumentInvalid,
                "legBasedAscension is only defined for the w-y system",
            ));
        }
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                y: None,
                block: None,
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
                y: None,
                block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::Bms(value) => {
                let multi = value.height() >= 2;
                let fs_rule = if multi { "bms/fundamental-sequence@2" } else { "bms/fundamental-sequence@1" };
                push_rule(&mut rules, fs_rule);
                let outcome = if multi {
                    bms::expand_multi_recorded(value, index, &mut budget, &mut reasoning)
                }
                else {
                    bms::expand_recorded(value, index, &mut budget, &mut reasoning)
                };
                match outcome {
                    Ok((bms::FsOutcome::Expanded(result), record)) => Ok(FsReport {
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
                        bms: record.clone(),
                        y: None,
                        block: record.as_ref().map(|record| bms_block(record, fs_rule)),
                    }),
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::Pss(value) => {
                let fs_rule = "pss/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match pss::expand_recorded(value, index, &mut budget, &mut reasoning) {
                    Ok((pss::FsOutcome::Expanded(result), record)) => Ok(FsReport {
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
                        block: record.map(pss_block),
                        y: None,
                    }),
                    Ok((pss::FsOutcome::NotApplicable(reason), _)) => Ok(FsReport {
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
                        block: None,
                        y: None,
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
                        block: None,
                        y: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::Prss(value) => {
                let fs_rule = "prss/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match prss::expand_recorded(value, index, &mut budget, &mut reasoning) {
                    Ok((prss::FsOutcome::Expanded(result), record)) => Ok(FsReport {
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
                        block: record.map(prss_block),
                        y: None,
                    }),
                    Ok((prss::FsOutcome::NotApplicable(reason), _)) => Ok(FsReport {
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
                        block: None,
                        y: None,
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
                        block: None,
                        y: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::OneY(value) => {
                let fs_rule = "1-y/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match one_y::expand_recorded(value, index, &mut budget, &mut reasoning) {
                    Ok((one_y::FsOutcome::Expanded(result), record)) => Ok(FsReport {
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
                        y: None,
                        block: record.map(one_y_block),
                    }),
                    Ok((one_y::FsOutcome::NotApplicable(reason), _)) => Ok(FsReport {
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::OmegaY(value) => {
                let fs_rule = if leg_based_ascension { "w-y/fundamental-sequence@2" } else { "w-y/fundamental-sequence@1" };
                push_rule(&mut rules, fs_rule);
                match omega_y::expand_recorded_with(value, index, &mut budget, &mut reasoning, leg_based_ascension) {
                    Ok((omega_y::FsOutcome::Expanded(result), record)) => Ok(FsReport {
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
                        y: None,
                        block: record.map(|record| omega_y_block(record, leg_based_ascension)),
                    }),
                    Ok((omega_y::FsOutcome::NotApplicable(reason), _)) => Ok(FsReport {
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
                    }),
                    Err(error) => Err(error),
                }
            }
            Value::ZeroY(value) => {
                let fs_rule = "0-y/fundamental-sequence@1";
                push_rule(&mut rules, fs_rule);
                match y::expand_recorded(value, index, &mut budget, &mut reasoning) {
                    Ok((y::FsOutcome::Expanded(result), record)) => Ok(FsReport {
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
                        block: record.is_none().then(|| zero_y_deletion(value, &result)),
                        y: record,
                    }),
                    Ok((y::FsOutcome::NotApplicable(reason), _)) => Ok(FsReport {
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
                        y: None,
                        block: None,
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
                        y: None,
                        block: None,
                    }),
                    Err(error) => Err(error),
                }
            }
        }
    }

    /// 执行一个确定性的推导步。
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

    /// 砍掉字面 Hydra 树的一个头。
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

    /// 从一个固定状态取样基本列观察。
    pub fn sample(&self, system: SystemId, term: &str, indices: &[u64], budget_limit: u64) -> Result<DriveReport> {
        self.sample_with(system, term, indices, budget_limit, false)
    }

    /// 从一个固定状态取样；`leg_based_ascension` 仅适用于 ω-Y。
    pub fn sample_with(
        &self,
        system: SystemId,
        term: &str,
        indices: &[u64],
        budget_limit: u64,
        leg_based_ascension: bool,
    ) -> Result<DriveReport> {
        self.drive_fs(system, term, indices, Mode::Sample, budget_limit, leg_based_ascension)
    }

    /// 运行一条连续的基本列路径。
    pub fn run(&self, system: SystemId, term: &str, indices: &[u64], budget_limit: u64) -> Result<DriveReport> {
        self.run_with(system, term, indices, budget_limit, false)
    }

    /// 运行一条连续的基本列路径；`leg_based_ascension` 仅适用于 ω-Y。
    pub fn run_with(
        &self,
        system: SystemId,
        term: &str,
        indices: &[u64],
        budget_limit: u64,
        leg_based_ascension: bool,
    ) -> Result<DriveReport> {
        self.drive_fs(system, term, indices, Mode::Run, budget_limit, leg_based_ascension)
    }

    /// 把一条基本列指令重复 `count` 次。
    ///
    /// 驱动器把计划输入截断在输出上限，因此很大的
    /// `count` 绝不会为每个请求的步分配一个条目。
    pub fn reduction(&self, system: SystemId, term: &str, index: u64, count: usize, budget_limit: u64) -> Result<DriveReport> {
        self.reduction_with(system, term, index, count, budget_limit, false)
    }

    /// 重复基本列指令；`leg_based_ascension` 仅适用于 ω-Y。
    pub fn reduction_with(
        &self,
        system: SystemId,
        term: &str,
        index: u64,
        count: usize,
        budget_limit: u64,
        leg_based_ascension: bool,
    ) -> Result<DriveReport> {
        if leg_based_ascension && system != SystemId::OmegaY {
            return Err(GogError::new(
                ErrorCode::NativeArgumentInvalid,
                "legBasedAscension is only defined for the w-y system",
            ));
        }
        let parsed = parse_operand(&Operand::new(system, term))?;
        let program = FsProgram::new(leg_based_ascension);
        let driven = vm::reduce(&program, &parsed.value, index, count, budget_limit, MAX_DRIVE_STEPS)?;
        Ok(self.finish_drive(system, &parsed, "fs", driven))
    }

    /// 运行确定性推导步，例如 Goodstein 增基。
    pub fn run_steps(&self, system: SystemId, term: &str, count: usize, budget_limit: u64) -> Result<DriveReport> {
        if system != SystemId::Goodstein {
            return Err(GogError::new(
                ErrorCode::RuleNotApplicable,
                format!("the `{}` system has no parameterless step action", system.as_str()),
            ));
        }
        let parsed = parse_operand(&Operand::new(system, term))?;
        let Value::Goodstein(value) = &parsed.value
        else {
            return Err(GogError::new(ErrorCode::Internal, "the parsed Goodstein term carried another value"));
        };
        let inputs = vec![(); count];
        let driven = vm::drive(&GoodsteinProgram, value, &inputs, Mode::Run, budget_limit, MAX_DRIVE_STEPS)?;
        Ok(self.finish_drive(system, &parsed, "step", driven))
    }

    /// 以显式复制次数运行 Hydra 砍头步。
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

    fn drive_fs(
        &self,
        system: SystemId,
        term: &str,
        indices: &[u64],
        mode: Mode,
        budget_limit: u64,
        leg_based_ascension: bool,
    ) -> Result<DriveReport> {
        if leg_based_ascension && system != SystemId::OmegaY {
            return Err(GogError::new(
                ErrorCode::NativeArgumentInvalid,
                "legBasedAscension is only defined for the w-y system",
            ));
        }
        let parsed = parse_operand(&Operand::new(system, term))?;
        let program = FsProgram::new(leg_based_ascension);
        let driven = vm::drive(&program, &parsed.value, indices, mode, budget_limit, MAX_DRIVE_STEPS)?;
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

    /// 以默认的序数要求执行一次已注册的转换。
    pub fn convert(&self, operand: Operand, to: SystemId) -> Result<ConvertReport> {
        self.convert_with(operand, to, bridge::Preservation::Ordinal)
    }

    /// 在显式的保持声明下执行一次已注册的转换。
    ///
    /// 序数请求只跟随声明了序数保序声明的边。镜像
    /// 请求也接受构造镜像，并报告
    /// 该路径上最弱的关系。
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
            return Err(last_error
                .unwrap_or_else(|| GogError::new(ErrorCode::BridgeUnregistered, "no registered bridge accepted this input")));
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
        let relation = if executed.iter().all(|(edge, _, _)| bridge::preserves_order(edge)) { "ordinal" } else { "image" };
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

    /// 在一个操作数上求值一个推导层级。
    ///
    /// 该项先经已注册的保序桥转换为标准 Buchholz 形式；
    /// 随后层级在该项上运行。没有这种路径的系统，
    /// 包括 `pss`，会报告 `undecided` 而不是一个
    /// 猜测的值。
    pub fn growth(
        &self,
        operand: Operand,
        hierarchy: growth::Hierarchy,
        index: u64,
        budget_limit: u64,
    ) -> Result<GrowthReport> {
        self.growth_with(operand, hierarchy, index, budget_limit, None)
    }

    /// 在显式序数基底或默认顺序下求值一个层级。
    ///
    /// `None` 保留既有的对 Cantor 标准形的偏好。命名的
    /// 基底要么保留输入的表示（`native`），要么先转换到
    /// 请求的系统，报告会给出实际运行的基底。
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

    /// 在可选的帧数上限下求值一个层级。
    ///
    /// 当达到该上限时，报告状态为 `running` 并携带
    /// 可续跑的控制状态。预算停止也会携带该状态，因此另一个
    /// 请求可以继续，而不必从头开始求值。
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

        let (value, steps, evaluated_in) =
            match growth_ordinal_with(&parsed.value, parsed.system, basis, &mut rules, &mut reasoning) {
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
        let (status, evaluated, state, reason) = drive_growth_session(&mut session, &mut budget, &mut reasoning, max_frames)?;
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

    /// 从其记录的控制状态续跑一次增长求值。
    pub fn growth_resume(
        &self,
        state: growth::GrowthStateRecord,
        budget_limit: u64,
        max_frames: Option<usize>,
    ) -> Result<GrowthReport> {
        let hierarchy = growth::Hierarchy::parse(&state.hierarchy).ok_or_else(|| {
            GogError::new(ErrorCode::InputOutOfDomain, format!("`{}` is not a registered hierarchy", state.hierarchy))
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

/// 一次增长推进的停止分类：状态标签、值、续跑记录与停止原因。
type GrowthAdvance = (&'static str, Option<String>, Option<growth::GrowthStateRecord>, Option<Reason>);

/// 推进一次增长会话并对其停止条件分类。
fn drive_growth_session(
    session: &mut growth::GrowthSession,
    budget: &mut Budget,
    reasoning: &mut Vec<ReasoningStep>,
    max_frames: Option<usize>,
) -> Result<GrowthAdvance> {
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

/// 为增长层转换一个操作数值。
///
/// 只要该项有 CNF 镜像就优先使用 CNF，因此既有的
/// ε₀ 以下的观察指标约定保持稳定。超出该片段的
/// 项回退到它们的 Buchholz、Madore 或 Veblen 表示。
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
    // 原生 Madore 项保留规则版本 4/5/10/11，即使
    // 存在通往另一种塌缩记法的新序数桥。
    if system == SystemId::Mocf {
        let Value::Mocf(term) = value
        else {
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
        let error = last_error.unwrap_or_else(|| GogError::new(ErrorCode::BridgeUnregistered, "no bridge accepted this input"));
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

fn pss_block(record: pss::ExpansionRecord) -> googology_presentation::diagram::DiagramBlock {
    googology_presentation::diagram::DiagramBlock {
        root: Some(record.parent),
        active_row: Some(record.row),
        width: Some(record.bad.len()),
        good: record.good,
        bad: record.bad,
        copies: record.copies,
        head: None,
        removed: record.removed,
        added: record.added,
        delta: record.delta,
        result: record.result,
        candidates: Vec::new(),
        rule: None,
        ascended: Vec::new(),
    }
}

fn block_event<T: serde::Serialize>(record: T, rule: &str) -> serde_json::Value {
    let mut value = serde_json::to_value(record).unwrap_or(serde_json::Value::Null);
    if let serde_json::Value::Object(map) = &mut value {
        map.insert("rule".to_string(), serde_json::Value::String(rule.to_string()));
    }
    value
}

// No growth was selected (index zero or a successor). The driver still
// removed the pending tail; record that event without inventing a Y root.
fn zero_y_deletion(source: &y::ZeroY, result: &y::ZeroY) -> googology_presentation::diagram::DiagramBlock {
    googology_presentation::diagram::DiagramBlock {
        width: Some(0),
        good: result.entries.iter().map(u64::to_string).collect(),
        removed: source.entries.last().map(u64::to_string),
        result: result.display(),
        rule: Some("0-y/fundamental-sequence@1".into()),
        ..Default::default()
    }
}

fn one_y_block(record: one_y::ExpansionRecord) -> googology_presentation::diagram::DiagramBlock {
    googology_presentation::diagram::DiagramBlock {
        root: record.root,
        active_row: Some(record.active_row),
        width: Some(record.width),
        good: record.good,
        bad: record.bad,
        copies: record.copies,
        head: None,
        removed: record.removed,
        added: record.added,
        delta: Vec::new(),
        result: record.result,
        candidates: Vec::new(),
        rule: Some("1-y/fundamental-sequence@1".to_string()),
        ascended: Vec::new(),
    }
}

fn omega_y_block(record: omega_y::ExpansionRecord, leg_based_ascension: bool) -> googology_presentation::diagram::DiagramBlock {
    googology_presentation::diagram::DiagramBlock {
        root: record.root,
        active_row: Some(record.active_row),
        width: Some(record.width),
        good: record.good,
        bad: record.bad,
        copies: record.copies,
        head: None,
        removed: record.removed,
        added: record.added,
        delta: Vec::new(),
        result: record.result,
        candidates: Vec::new(),
        rule: Some(if leg_based_ascension {
            "w-y/fundamental-sequence@2".to_string()
        }
        else {
            "w-y/fundamental-sequence@1".to_string()
        }),
        ascended: Vec::new(),
    }
}

fn prss_block(record: prss::ExpansionRecord) -> googology_presentation::diagram::DiagramBlock {
    googology_presentation::diagram::DiagramBlock {
        root: record.root,
        active_row: Some(record.active_row),
        width: Some(record.width),
        good: record.good,
        bad: record.bad,
        copies: record.copies,
        head: None,
        removed: record.removed,
        added: record.added,
        delta: Vec::new(),
        result: record.result,
        candidates: Vec::new(),
        rule: None,
        ascended: Vec::new(),
    }
}

fn bms_block(record: &bms::ExpansionRecord, rule: &str) -> googology_presentation::diagram::DiagramBlock {
    let ascended = record
        .ascended
        .as_ref()
        .map(|rows| {
            rows.iter()
                .enumerate()
                .flat_map(|(offset, flags)| {
                    flags.iter().enumerate().filter(|(_, flag)| **flag).map(move |(row, _)| {
                        googology_presentation::diagram::DiagramAscendedCell {
                            column: (record.root + offset) as u32,
                            row: row as u32,
                        }
                    })
                })
                .collect()
        })
        .unwrap_or_default();
    googology_presentation::diagram::DiagramBlock {
        root: Some(record.root),
        active_row: record.active_row.map(|value| value as usize),
        width: Some(record.bad.len()),
        good: record.good.clone(),
        bad: record.bad.clone(),
        copies: record.copies,
        head: None,
        removed: Some(record.removed.clone()),
        added: record.added.clone(),
        delta: record.delta.clone().unwrap_or_default(),
        result: record.result.clone(),
        candidates: Vec::new(),
        rule: Some(rule.to_string()),
        ascended,
    }
}

fn fs_rule_id(state: &Value) -> &'static str {
    match state {
        Value::Cnf(_) => "cnf/fundamental-sequence@1",
        Value::Bms(matrix) if matrix.height() >= 2 => "bms/fundamental-sequence@2",
        Value::Bms(_) => "bms/fundamental-sequence@1",
        Value::Veblen(_) => "veblen/fundamental-sequence@1",
        Value::Bocf(_) => "bocf/fundamental-sequence@2",
        Value::Mocf(_) => "mocf/fundamental-sequence@1",
        Value::Hydra(_) => "hydra/fundamental-sequence@1",
        Value::Pss(_) => "pss/fundamental-sequence@1",
        Value::Prss(_) => "prss/fundamental-sequence@1",
        Value::ZeroY(_) => "0-y/fundamental-sequence@1",
        Value::OneY(_) => "1-y/fundamental-sequence@1",
        Value::OmegaY(_) => "w-y/fundamental-sequence@1",
        Value::Nat(_) | Value::Goodstein(_) => "rule/not-applicable",
    }
}

struct FsProgram {
    leg_based_ascension: bool,
}

impl FsProgram {
    fn new(leg_based_ascension: bool) -> Self {
        Self { leg_based_ascension }
    }
}

impl Program for FsProgram {
    type State = Value;
    type Input = u64;
    type Event = serde_json::Value;

    fn rule(&self, state: &Value) -> &'static str {
        if self.leg_based_ascension && matches!(state, Value::OmegaY(_)) {
            "w-y/fundamental-sequence@2"
        }
        else {
            fs_rule_id(state)
        }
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
            Value::Bms(value) => {
                let multi = value.height() >= 2;
                let outcome = if multi {
                    bms::expand_multi_recorded(value, index, budget, trace)?
                }
                else {
                    bms::expand_recorded(value, index, budget, trace)?
                };
                match outcome {
                    (bms::FsOutcome::Expanded(next), record) => {
                        let mut event = serde_json::json!({
                            "rule": if multi { "bms/fundamental-sequence@2" } else { "bms/fundamental-sequence@1" },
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
                }
            }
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
            Value::Pss(value) => match pss::expand_recorded(value, index, budget, trace)? {
                (pss::FsOutcome::Expanded(next), record) => {
                    let mut event = serde_json::json!({
                        "rule": "pss/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    });
                    if let Some(record) = record {
                        event["block"] = serde_json::to_value(record).unwrap_or(serde_json::Value::Null);
                    }
                    Ok(Outcome::Advanced { event, next: Value::Pss(next) })
                }
                (pss::FsOutcome::NotApplicable(reason), _) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::Prss(value) => match prss::expand_recorded(value, index, budget, trace)? {
                (prss::FsOutcome::Expanded(next), record) => {
                    let mut event = serde_json::json!({
                        "rule": "prss/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    });
                    if let Some(record) = record {
                        event["block"] = serde_json::to_value(record).unwrap_or(serde_json::Value::Null);
                    }
                    Ok(Outcome::Advanced { event, next: Value::Prss(next) })
                }
                (prss::FsOutcome::NotApplicable(reason), _) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::OneY(value) => match one_y::expand_recorded(value, index, budget, trace)? {
                (one_y::FsOutcome::Expanded(next), record) => {
                    let mut event = serde_json::json!({
                        "rule": "1-y/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    });
                    if let Some(record) = record {
                        event["block"] = block_event(record, "1-y/fundamental-sequence@1");
                    }
                    Ok(Outcome::Advanced { event, next: Value::OneY(next) })
                }
                (one_y::FsOutcome::NotApplicable(reason), _) => Ok(Outcome::NotApplicable(reason)),
            },
            Value::OmegaY(value) => {
                let rule = if self.leg_based_ascension { "w-y/fundamental-sequence@2" } else { "w-y/fundamental-sequence@1" };
                match omega_y::expand_recorded_with(value, index, budget, trace, self.leg_based_ascension)? {
                    (omega_y::FsOutcome::Expanded(next), record) => {
                        let mut event = serde_json::json!({
                            "rule": rule,
                            "leg_based_ascension": self.leg_based_ascension,
                            "index": index.to_string(),
                            "from": value.display(),
                            "to": next.display(),
                        });
                        if let Some(record) = record {
                            event["block"] = block_event(record, rule);
                        }
                        Ok(Outcome::Advanced { event, next: Value::OmegaY(next) })
                    }
                    (omega_y::FsOutcome::NotApplicable(reason), _) => Ok(Outcome::NotApplicable(reason)),
                }
            }
            Value::ZeroY(value) => match y::expand_recorded(value, index, budget, trace)? {
                (y::FsOutcome::Expanded(next), record) => {
                    let mut event = serde_json::json!({
                        "rule": "0-y/fundamental-sequence@1",
                        "index": index.to_string(),
                        "from": value.display(),
                        "to": next.display(),
                    });
                    if let Some(record) = record {
                        event["y"] = serde_json::to_value(record).unwrap_or(serde_json::Value::Null);
                    }
                    else {
                        let mut deletion = block_event(zero_y_deletion(value, &next), "0-y/fundamental-sequence@1");
                        if let Some(fields) = deletion.as_object_mut() {
                            fields.retain(|_, value| !value.is_null());
                        }
                        event["block"] = deletion;
                    }
                    Ok(Outcome::Advanced { event, next: Value::ZeroY(next) })
                }
                (y::FsOutcome::NotApplicable(reason), _) => Ok(Outcome::NotApplicable(reason)),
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
        SystemId::Prss => Value::Prss(prss::parse(&operand.term)?),
        SystemId::ZeroY => Value::ZeroY(y::parse(&operand.term)?),
        SystemId::OneY => Value::OneY(one_y::parse(&operand.term)?),
        SystemId::OmegaY => Value::OmegaY(omega_y::parse(&operand.term)?),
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

fn compare_bridged(left: &Value, right: &Value, system: SystemId) -> Result<Ordering> {
    if system == SystemId::Prss {
        return compare_prss_ordinals(left, right);
    }
    compare_values(left, right)
}

/// PrSS 的记法序只描述写出的词；跨体系比较落到 PrSS 时，
/// 必须再经规范域桥转成 CNF 比较，不能让非规范词借用记法序。
fn compare_prss_ordinals(left: &Value, right: &Value) -> Result<Ordering> {
    match (left, right) {
        (Value::Prss(left), Value::Prss(right)) => Ok(bridge::prss_to_cnf(left)?.compare(&bridge::prss_to_cnf(right)?)),
        _ => Err(GogError::new(ErrorCode::Internal, "PrSS ordinal comparison received a non-prss value")),
    }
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
        (Value::Prss(left), Value::Prss(right)) => Ok(left.compare(right)),
        (Value::ZeroY(left), Value::ZeroY(right)) => Ok(left.compare(right)),
        (Value::OneY(left), Value::OneY(right)) => Ok(left.compare(right)),
        (Value::OmegaY(left), Value::OmegaY(right)) => Ok(left.compare(right)),
        _ => Err(GogError::new(ErrorCode::Internal, "compared values from different systems without a registered bridge")),
    }
}

fn convert_path(value: &Value, from: SystemId, path: &[&'static BridgeMeta]) -> Result<Value> {
    convert_path_edges(value, from, path).map(|(converted, _)| converted)
}

/// 一条已执行桥边的记录：桥、进入项与离开项。
type BridgeEdgeStep = (&'static BridgeMeta, String, String);

/// 应用每一条边，并记录进入与离开它的项。
fn convert_path_edges(value: &Value, from: SystemId, path: &[&'static BridgeMeta]) -> Result<(Value, Vec<BridgeEdgeStep>)> {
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
        (SystemId::Prss, SystemId::Cnf) => match value {
            Value::Prss(value) => Ok(Value::Cnf(bridge::prss_to_cnf(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "prss-to-cnf received a non-prss value")),
        },
        (SystemId::Cnf, SystemId::Prss) => match value {
            Value::Cnf(value) => Ok(Value::Prss(bridge::cnf_to_prss(value)?)),
            _ => Err(GogError::new(ErrorCode::Internal, "cnf-to-prss received a non-cnf value")),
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
        Value::Prss(value) => value.display(),
        Value::ZeroY(value) => value.display(),
        Value::OneY(value) => value.display(),
        Value::OmegaY(value) => value.display(),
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
        SystemId::Prss => "prss/order@1",
        SystemId::ZeroY => "0-y/order@1",
        SystemId::OneY => "1-y/order@1",
        SystemId::OmegaY => "w-y/order@1",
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
        SystemId::Prss => "prss/normalize@1",
        SystemId::ZeroY => "0-y/normalize@1",
        SystemId::OneY => "1-y/normalize@1",
        SystemId::OmegaY => "w-y/normalize@1",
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
