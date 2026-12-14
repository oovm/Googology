//! 序数系统上的快速增长、Hardy 与缓慢增长层级。
//!
//! 这些层级是推导层而不是记法：它们消费标准的 CNF、
//! Buchholz、Madore 或 Veblen 项，以及本次构建已经实现的
//! 基本列。它们都使用同一条极限规则
//!
//! * `A_λ(n) = A_{λ[n]}(n)`
//!
//! 其中 `λ[n]` 是该项自身系统在索引 `n` 处的观察。它们在零与后继上
//! 有所不同：
//!
//! * 快速增长：`F_0(n) = n + 1`, `F_{α+1}(n) = F_α^{n+1}(n)`;
//! * Hardy：`H_0(n) = n`, `H_{α+1}(n) = H_α(n + 1)`;
//! * 缓慢增长：`G_0(n) = 0`, `G_{α+1}(n) = G_α(n) + 1`.
//!
//! 值为 `u64`；溢出、过深的递归深度与预算耗尽会被报告，
//! 而不是被截断。

#![deny(missing_docs)]

pub mod rules;

use serde::{Deserialize, Serialize};

mod wire_u64 {
    use serde::{Deserialize, Deserializer, Serializer};

    /// 重放记录里的十进制字符串，兼容新调用方传入的精确整数。
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum WireU64 {
        Text(String),
        Number(u64),
    }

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
        match WireU64::deserialize(deserializer)? {
            WireU64::Text(text) => text.parse().map_err(serde::de::Error::custom),
            WireU64::Number(number) => Ok(number),
        }
    }
}

mod wire_option_u64 {
    use serde::{Deserialize, Deserializer, Serializer};

    /// 可空的十进制字符串或精确整数。
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum WireOptionU64 {
        Text(String),
        Number(u64),
    }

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
        let value = Option::<WireOptionU64>::deserialize(deserializer)?;
        value
            .map(|inner| match inner {
                WireOptionU64::Text(text) => text.parse().map_err(serde::de::Error::custom),
                WireOptionU64::Number(number) => Ok(number),
            })
            .transpose()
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

/// 单次求值的最大递归深度。
///
/// 该上界保护原生栈。达到该上界会报告
/// `growth/too-deep`；它并不是关于该层级的断言。
pub const MAX_DEPTH: u64 = 512;

/// 序数表示，其基本列为一次求值提供输入。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Basis {
    /// 保留输入项自身的表示。
    Native,
    /// 标准 Cantor 范式。
    Cnf,
    /// 二元 Veblen 范式。
    Veblen,
    /// Buchholz ψ 范式。
    Bocf,
    /// Madore ψ 范式。
    Mocf,
}

impl Basis {
    /// 用于报告与请求的稳定标识符。
    pub fn as_str(self) -> &'static str {
        match self {
            Basis::Native => "native",
            Basis::Cnf => "cnf",
            Basis::Veblen => "veblen",
            Basis::Bocf => "bocf",
            Basis::Mocf => "mocf",
        }
    }

    /// 解析该稳定标识符。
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

/// 由增长层求值的层级。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Hierarchy {
    /// 快速增长层级 `F_α`。
    Fast,
    /// Hardy 层级 `H_α`。
    Hardy,
    /// 缓慢增长层级 `G_α`。
    Slow,
}

impl Hierarchy {
    /// 用于报告与请求的稳定标识符。
    pub fn as_str(self) -> &'static str {
        match self {
            Hierarchy::Fast => "fgh",
            Hierarchy::Hardy => "hardy",
            Hierarchy::Slow => "sgh",
        }
    }

    /// 解析该稳定标识符。
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "fgh" => Some(Hierarchy::Fast),
            "hardy" => Some(Hierarchy::Hardy),
            "sgh" => Some(Hierarchy::Slow),
            _ => None,
        }
    }

    /// 定义该层级的规则。
    pub fn rule_id(self) -> &'static str {
        match self {
            Hierarchy::Fast => "fgh/definition@1",
            Hierarchy::Hardy => "hardy/definition@1",
            Hierarchy::Slow => "sgh/definition@1",
        }
    }

    /// 推导详情中使用的函数符号。
    fn symbol(self) -> &'static str {
        match self {
            Hierarchy::Fast => "F",
            Hierarchy::Hardy => "H",
            Hierarchy::Slow => "G",
        }
    }
}

/// 由推导层消费的标准序数表示。
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ordinal {
    /// Cantor 范式，在 epsilon-zero 以下使用。
    Cnf(Cnf),
    /// Buchholz 范式，在 epsilon-zero 以上使用。
    Bocf(Bocf),
    /// Madore psi 范式，在 epsilon-zero 以上使用。
    Mocf(Mocf),
    /// 二元 Veblen 范式。
    Veblen(Veblen),
}

impl Ordinal {
    /// 解析指定序数系统的一个项。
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

    /// 该表示的规范 id。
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

    /// 底层序数项的规范文本。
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

    /// 当值使用 Buchholz 这一层时返回其表示。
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

/// 求值一个层级时发生的失败。
///
/// 每个变体拥有自己的稳定传输代码与结构化参数；
/// 过渡性的 [`GogError`] 包装只在边界处产生。
#[derive(Debug, Diagnostic)]
#[diagnostic(prefix = "growth")]
pub enum GrowthError {
    /// 层级值离开了 `u64` 范围。
    #[diagnostic(code = "value-overflow")]
    ValueOverflow {
        /// 层级符号：`F`、`H` 或 `G`。
        hierarchy: String,
        /// 发生溢出的规则：`zero` 或 `successor`。
        rule: String,
        /// 正在求值的项，当规则涉及后继时。
        term: Option<String>,
        /// 传给该层级的索引。
        index: u64,
    },
    /// 求值超过了递归深度限制。
    #[diagnostic(code = "too-deep")]
    TooDeep {
        /// 可接受的最高递归深度。
        limit: u64,
        /// 实际达到的深度。
        depth: u64,
    },
    /// 极限项在该索引处没有基本列。
    #[diagnostic(code = "no-fundamental-sequence")]
    NoFundamentalSequence {
        /// 项文本。
        term: String,
        /// 请求的索引。
        index: u64,
        /// 记法报告的详情。
        reason: String,
    },
    /// 某项底层能力使求值失败。
    #[diagnostic(transparent)]
    Other(GogError),
}

impl GrowthError {
    /// 由过渡性 [`GogError`] 边界携带的旧代码。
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

/// 显式求值栈的硬性上限。
pub const MAX_STACK: usize = 100_000;

/// 一个可续跑的求值帧。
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

/// 可续跑求值的一个已序列化帧。
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum FrameRecord {
    /// 在某个索引处求值一个项。
    Eval {
        /// 序数表示。
        system: String,
        /// 规范项文本。
        text: String,
        /// 本次求值的索引。
        #[serde(with = "wire_u64")]
        index: u64,
        /// 本次求值的嵌套深度。
        depth: u64,
    },
    /// 给待定值加一。
    AddOne,
    /// 将一次求值重复固定次数。
    Repeat {
        /// 序数表示。
        system: String,
        /// 规范项文本。
        text: String,
        /// 仍需运行的求值次数。
        #[serde(with = "wire_u64")]
        remaining: u64,
        /// 每次求值的嵌套深度。
        next_depth: u64,
    },
}

/// 一次增长求值的序列化状态，该求值在得到值之前停止。
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GrowthStateRecord {
    /// 层级 id。
    pub hierarchy: String,
    /// 原始输入的表示。
    pub system: String,
    /// 原始输入文本。
    pub input: String,
    /// 原始观察索引。
    #[serde(with = "wire_u64")]
    pub index: u64,
    /// 实际运行的序数基底。
    pub basis: String,
    /// 待定值，当有续跑在等待它时。
    #[serde(default, with = "wire_option_u64", skip_serializing_if = "Option::is_none")]
    pub value: Option<u64>,
    /// 按栈顺序排列的帧，栈底在前。
    pub stack: Vec<FrameRecord>,
}

impl GrowthStateRecord {
    /// 该记录是否仍指明有待完成的工作。
    pub fn is_empty(&self) -> bool {
        self.stack.is_empty() && self.value.is_none()
    }
}

/// 一次有界推进的结果。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SessionOutcome {
    /// 仍有剩余工作，状态可以再次推进。
    Running,
    /// 层级值已最终确定。
    Done(u64),
}

/// 带显式栈的可续跑层级求值。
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
    /// 启动一次求值，并记录其元数据以供之后续跑。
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

    /// 从序列化状态恢复一个会话。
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

    /// 为另一次请求序列化当前状态。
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

    /// 最多运行 `max_frames` 个帧。
    ///
    /// 预算失败会保留当前帧不动，因此同一状态可以用
    /// 另一个预算重试。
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

/// 在 CNF `term` 与 `index` 处求值 `hierarchy`。
pub fn evaluate(
    hierarchy: Hierarchy,
    term: &Cnf,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> std::result::Result<u64, GrowthError> {
    evaluate_ordinal(hierarchy, &Ordinal::Cnf(term.clone()), index, budget, trace)
}

/// 在标准 Buchholz `term` 与 `index` 处求值 `hierarchy`。
pub fn evaluate_bocf(
    hierarchy: Hierarchy,
    term: &Bocf,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> std::result::Result<u64, GrowthError> {
    evaluate_ordinal(hierarchy, &Ordinal::Bocf(term.clone()), index, budget, trace)
}

/// 在标准 Madore `term` 与 `index` 处求值 `hierarchy`。
pub fn evaluate_mocf(
    hierarchy: Hierarchy,
    term: &Mocf,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> std::result::Result<u64, GrowthError> {
    evaluate_ordinal(hierarchy, &Ordinal::Mocf(term.clone()), index, budget, trace)
}

/// 在标准 Veblen `term` 与 `index` 处求值 `hierarchy`。
pub fn evaluate_veblen(
    hierarchy: Hierarchy,
    term: &Veblen,
    index: u64,
    budget: &mut Budget,
    trace: &mut Vec<ReasoningStep>,
) -> std::result::Result<u64, GrowthError> {
    evaluate_ordinal(hierarchy, &Ordinal::Veblen(term.clone()), index, budget, trace)
}

/// 在 [`Ordinal`] 项与 `index` 处求值 `hierarchy`。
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
        // Buchholz 规则给出 omega[0] = 0 与 omega[1] = 1。引擎
        // 在 epsilon-zero 以下优先采用 CNF 像，因此这条直接 Buchholz 路径
        // 仅用于没有 CNF 像的项。
        assert_eq!(bocf_value(Hierarchy::Fast, "ψ_0(1)", 0), 1);
        assert_eq!(bocf_value(Hierarchy::Fast, "ψ_0(1)", 1), 3);
        assert_eq!(bocf_value(Hierarchy::Hardy, "ψ_0(1)", 1), 2);
        assert_eq!(bocf_value(Hierarchy::Slow, "ψ_0(1)", 1), 1);
    }

    #[test]
    fn buchholz_epsilon_zero_is_evaluated_beyond_cnf() {
        // 在 Buchholz 规则中，epsilon-zero[0] = omega 且 omega[0] = 0。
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
        // 在规则 4 下，ψ(0) = epsilon-zero 且 ψ(0)[0] = 1。
        assert_eq!(mocf_value(Hierarchy::Fast, "ψ(0)", 0), 1);
        assert_eq!(mocf_value(Hierarchy::Hardy, "ψ(0)", 0), 1);
        assert_eq!(mocf_value(Hierarchy::Slow, "ψ(0)", 0), 1);
        // 在规则 11 下，ψ(Ω)[0] = 1。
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
        // φ(1,0) = epsilon-zero 且 φ(1,0)[0] = 1。
        assert_eq!(veblen_value(Hierarchy::Fast, "φ(1,0)", 0), 1);
        assert_eq!(veblen_value(Hierarchy::Hardy, "φ(1,0)", 0), 1);
        assert_eq!(veblen_value(Hierarchy::Slow, "φ(1,0)", 0), 1);
        // φ(2,0) = zeta-zero 且 φ(2,0)[0] = φ(1,0)。
        assert_eq!(veblen_value(Hierarchy::Fast, "φ(2,0)", 0), 1);
    }

    #[test]
    fn fast_zero_rule_adds_one() {
        assert_eq!(value(Hierarchy::Fast, "0", 0), 1);
        assert_eq!(value(Hierarchy::Fast, "0", 7), 8);
    }

    #[test]
    fn fast_first_finite_levels_match_the_hand_computation() {
        // F_1(n) = F_0^{n+1}(n) = 2n + 1。
        assert_eq!(value(Hierarchy::Fast, "1", 0), 1);
        assert_eq!(value(Hierarchy::Fast, "1", 1), 3);
        assert_eq!(value(Hierarchy::Fast, "1", 2), 5);
        // F_2(2) = F_1(F_1(F_1(2))) = F_1(F_1(5)) = F_1(11) = 23。
        assert_eq!(value(Hierarchy::Fast, "2", 2), 23);
        // F_3(1) = F_2(F_2(1)) = F_2(7) = F_1^8(7) = 2047。
        assert_eq!(value(Hierarchy::Fast, "3", 1), 2047);
    }

    #[test]
    fn fast_limit_rule_uses_the_cnf_observation_index() {
        // 按文档约定，omega[0] = 1 且 omega[1] = 2。
        assert_eq!(value(Hierarchy::Fast, "ω", 0), value(Hierarchy::Fast, "1", 0));
        assert_eq!(value(Hierarchy::Fast, "ω", 1), value(Hierarchy::Fast, "2", 1));
        // F_omega(0) = F_1(0) = 1 且 F_omega(1) = F_2(1) = 7。
        assert_eq!(value(Hierarchy::Fast, "ω", 0), 1);
        assert_eq!(value(Hierarchy::Fast, "ω", 1), 7);
    }

    #[test]
    fn hardy_successor_adds_one_without_iteration() {
        // 对有限 m，H_0(n) = n 且 H_m(n) = n + m。
        assert_eq!(value(Hierarchy::Hardy, "0", 5), 5);
        assert_eq!(value(Hierarchy::Hardy, "1", 5), 6);
        assert_eq!(value(Hierarchy::Hardy, "2", 5), 7);
        assert_eq!(value(Hierarchy::Hardy, "3", 1), 4);
    }

    #[test]
    fn hardy_limit_rule_uses_the_cnf_observation_index() {
        // 按文档约定，H_omega(n) = H_{n+1}(n) = 2n + 1。
        assert_eq!(value(Hierarchy::Hardy, "ω", 0), 1);
        assert_eq!(value(Hierarchy::Hardy, "ω", 1), 3);
        assert_eq!(value(Hierarchy::Hardy, "ω", 2), 5);
        // H_{omega+1}(0) = H_omega(1) = 3。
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
        // 按文档约定，G_omega(n) = G_{n+1}(n) = n + 1。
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
