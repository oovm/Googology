//! Googology 核心的稳定错误表面。
//!
//! 代码是契约而非文案：TypeScript 层比较它们、围绕它们做本地化，
//! 并且从不解析消息。每个代码都派生自此处的一个 Rust
//! 变体。

use std::fmt;

use crate::diagnostic::{Diagnostic, DiagnosticReport};

/// 核心可能报告的每一个稳定失败代码。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorCode {
    /// 缺少必需的输入记号。
    InputEmpty,
    /// 无法解析某个项或操作数。
    InputParse,
    /// 输入语法合法，但超出了已声明的子域。
    InputOutOfDomain,
    /// 比较或操作需要显式指定系统。
    InputSystemRequired,
    /// 输入超出了硬性表示上限。
    InputTooLarge,
    /// 请求的记法系统未注册。
    SystemUnknown,
    /// 有限整数未写成非负十进制数字。
    NatInvalidInteger,
    /// 有限整数超出了表示上限。
    NatTooLarge,
    /// Cantor 规范形表达式格式不正确。
    CnfInvalidTerm,
    /// 系数加法或乘法发生溢出。
    CnfCoefficientOverflow,
    /// Bashicu 矩阵的一列格式不正确。
    BmsInvalidTerm,
    /// 同一矩阵中的各列高度不一致。
    BmsHeightMismatch,
    /// 该矩阵超出了已声明的 BM4 高度 1 子域。
    BmsOutOfDomain,
    /// 某个矩阵元素不符合引擎表示。
    BmsValueOutOfRange,
    /// 展开会超出矩阵表示上限。
    BmsTooLarge,
    /// 对序列的一列格式不正确。
    PssInvalidTerm,
    /// 该对序列超出了约化的两行片段。
    PssOutOfDomain,
    /// 某个对序列元素不符合表示。
    PssValueOutOfRange,
    /// 某个对序列元素或展开超出了表示上限。
    PssTooLarge,
    /// 某个原始序列词格式不正确。
    PrssInvalidTerm,
    /// 该原始序列词超出了声明的一行规范域。
    PrssOutOfDomain,
    /// 某个原始序列元素不符合表示。
    PrssValueOutOfRange,
    /// 某个原始序列词或其展开超出了工作上限。
    PrssTooLarge,
    /// Veblen 规范形表达式格式不正确。
    VeblenInvalidTerm,
    /// 某个 Veblen 项超出了表示上限。
    VeblenTooLarge,
    /// Buchholz 规范形表达式格式不正确。
    BocfInvalidTerm,
    /// 该 Buchholz 项超出了标准形片段。
    BocfNonStandard,
    /// Buchholz 表达式使用了已声明片段之外的结构。
    BocfOutOfDomain,
    /// 某个 Buchholz 项超出了表示上限。
    BocfTooLarge,
    /// Madore 规范形表达式格式不正确。
    MocfInvalidTerm,
    /// 该 Madore 项超出了标准形片段。
    MocfNonStandard,
    /// Madore 表达式使用了已声明片段之外的结构。
    MocfOutOfDomain,
    /// 某个 Madore 项超出了表示上限。
    MocfTooLarge,
    /// Kirby–Paris hydra 表达式格式不正确。
    HydraInvalidTerm,
    /// Kirby–Paris hydra 超出了表示上限。
    HydraTooLarge,
    /// 遗传进制表达式格式不正确。
    GoodsteinInvalidTerm,
    /// 遗传进制表示超出了工作范围。
    GoodsteinTooLarge,
    /// 某个 0-Y 词格式不正确。
    ZeroYInvalidTerm,
    /// 该 0-Y 词超出了已声明的前导一域。
    ZeroYOutOfDomain,
    /// 某个 0-Y 元素不符合表示。
    ZeroYValueOutOfRange,
    /// 某个 0-Y 词或其重建纸带超出了工作上限。
    ZeroYTooLarge,
    /// 某个 1-Y 词格式不正确。
    OneYInvalidTerm,
    /// 该 1-Y 词超出了已声明的前导一域。
    OneYOutOfDomain,
    /// 某个 1-Y 元素不符合表示。
    OneYValueOutOfRange,
    /// 某个 1-Y 词或其展开超出了工作上限。
    OneYTooLarge,
    /// 1-Y 展开时整数溢出或山脉不完整。
    OneYExpansionFailed,
    /// 某个 ω-Y 词格式不正确。
    OmegaYInvalidTerm,
    /// 该 ω-Y 词超出了已声明的前导一域。
    OmegaYOutOfDomain,
    /// 某个 ω-Y 元素不符合表示。
    OmegaYValueOutOfRange,
    /// 某个 ω-Y 词或其展开超出了工作上限。
    OmegaYTooLarge,
    /// ω-Y 展开时整数溢出、结构越界或山脉不完整。
    OmegaYExpansionFailed,
    /// 请求的比较类别不适用于该系统或该对。
    CompareKindNotSupported,
    /// 请求的图形族对该系统没有对应规则。
    DiagramUnsupported,
    /// 某个图形选项超出了其声明范围。
    DiagramInvalidOption,
    /// 没有已注册的桥连接这两个系统。
    BridgeUnregistered,
    /// 桥存在，但该输入超出了其声明的域。
    BridgeOutOfDomain,
    /// 规则已注册，但对该项没有基本列。
    RuleNotApplicable,
    /// 没有规则能够判定所请求的判断。
    RuleUnavailable,
    /// 在产生结果之前观察预算就已耗尽。
    BudgetExhausted,
    /// 某个快速增长层级的值超出 u64 范围。
    GrowthValueOverflow,
    /// 快速增长层级求值超出了其递归深度限制。
    GrowthTooDeep,
    /// 该极限项在此下标处没有基本列观察。
    GrowthNotApplicable,
    /// 原生绑定收到了无效请求。
    NativeArgumentInvalid,
    /// 原生扩展未安装。
    NativeUnavailable,
    /// 内部不变量失败。
    Internal,
}

impl ErrorCode {
    /// 每个绑定使用的稳定字符串。
    pub const fn as_str(self) -> &'static str {
        match self {
            ErrorCode::InputEmpty => "input/empty",
            ErrorCode::InputParse => "input/parse",
            ErrorCode::InputOutOfDomain => "input/out-of-domain",
            ErrorCode::InputSystemRequired => "input/system-required",
            ErrorCode::InputTooLarge => "input/too-large",
            ErrorCode::SystemUnknown => "system/unknown",
            ErrorCode::NatInvalidInteger => "nat/invalid-integer",
            ErrorCode::NatTooLarge => "nat/too-large",
            ErrorCode::CnfInvalidTerm => "cnf/invalid-term",
            ErrorCode::CnfCoefficientOverflow => "cnf/coefficient-overflow",
            ErrorCode::BmsInvalidTerm => "bms/invalid-term",
            ErrorCode::BmsHeightMismatch => "bms/height-mismatch",
            ErrorCode::BmsOutOfDomain => "bms/out-of-domain",
            ErrorCode::BmsValueOutOfRange => "bms/value-out-of-range",
            ErrorCode::BmsTooLarge => "bms/too-large",
            ErrorCode::PssInvalidTerm => "pss/invalid-term",
            ErrorCode::PssOutOfDomain => "pss/out-of-domain",
            ErrorCode::PssValueOutOfRange => "pss/value-out-of-range",
            ErrorCode::PssTooLarge => "pss/too-large",
            ErrorCode::PrssInvalidTerm => "prss/invalid-term",
            ErrorCode::PrssOutOfDomain => "prss/out-of-domain",
            ErrorCode::PrssValueOutOfRange => "prss/value-out-of-range",
            ErrorCode::PrssTooLarge => "prss/too-large",
            ErrorCode::VeblenInvalidTerm => "veblen/invalid-term",
            ErrorCode::VeblenTooLarge => "veblen/too-large",
            ErrorCode::BocfInvalidTerm => "bocf/invalid-term",
            ErrorCode::BocfNonStandard => "bocf/non-standard-term",
            ErrorCode::BocfOutOfDomain => "bocf/out-of-domain",
            ErrorCode::BocfTooLarge => "bocf/too-large",
            ErrorCode::MocfInvalidTerm => "mocf/invalid-term",
            ErrorCode::MocfNonStandard => "mocf/non-standard-term",
            ErrorCode::MocfOutOfDomain => "mocf/out-of-domain",
            ErrorCode::MocfTooLarge => "mocf/too-large",
            ErrorCode::HydraInvalidTerm => "hydra/invalid-term",
            ErrorCode::HydraTooLarge => "hydra/too-large",
            ErrorCode::GoodsteinInvalidTerm => "goodstein/invalid-term",
            ErrorCode::GoodsteinTooLarge => "goodstein/too-large",
            ErrorCode::ZeroYInvalidTerm => "0-y/invalid-term",
            ErrorCode::ZeroYOutOfDomain => "0-y/out-of-domain",
            ErrorCode::ZeroYValueOutOfRange => "0-y/value-out-of-range",
            ErrorCode::ZeroYTooLarge => "0-y/too-large",
            ErrorCode::OneYInvalidTerm => "1-y/invalid-term",
            ErrorCode::OneYOutOfDomain => "1-y/out-of-domain",
            ErrorCode::OneYValueOutOfRange => "1-y/value-out-of-range",
            ErrorCode::OneYTooLarge => "1-y/too-large",
            ErrorCode::OneYExpansionFailed => "1-y/expansion-failed",
            ErrorCode::OmegaYInvalidTerm => "w-y/invalid-term",
            ErrorCode::OmegaYOutOfDomain => "w-y/out-of-domain",
            ErrorCode::OmegaYValueOutOfRange => "w-y/value-out-of-range",
            ErrorCode::OmegaYTooLarge => "w-y/too-large",
            ErrorCode::OmegaYExpansionFailed => "w-y/expansion-failed",
            ErrorCode::CompareKindNotSupported => "compare/kind-not-supported",
            ErrorCode::DiagramUnsupported => "diagram/unsupported",
            ErrorCode::DiagramInvalidOption => "diagram/invalid-option",
            ErrorCode::BridgeUnregistered => "bridge/unregistered",
            ErrorCode::BridgeOutOfDomain => "bridge/out-of-domain",
            ErrorCode::RuleNotApplicable => "rule/not-applicable",
            ErrorCode::RuleUnavailable => "rule/unavailable",
            ErrorCode::BudgetExhausted => "budget/exhausted",
            ErrorCode::GrowthValueOverflow => "growth/value-overflow",
            ErrorCode::GrowthTooDeep => "growth/too-deep",
            ErrorCode::GrowthNotApplicable => "growth/no-fundamental-sequence",
            ErrorCode::NativeArgumentInvalid => "native/argument-invalid",
            ErrorCode::NativeUnavailable => "native/unavailable",
            ErrorCode::Internal => "internal",
        }
    }
}

/// 带稳定代码的结构化失败。
#[derive(Debug, Clone, PartialEq)]
pub struct GogError {
    /// 稳定的代码。
    pub code: ErrorCode,
    /// 人类可读的技术细节。展示文本由调用方本地化。
    pub message: String,
    /// 由类型化能力错误附加的结构化诊断（若有）。
    pub diagnostic: Option<DiagnosticReport>,
}

impl GogError {
    /// 创建一个失败。
    pub fn new(code: ErrorCode, message: impl Into<String>) -> Self {
        Self { code, message: message.into(), diagnostic: None }
    }

    /// 附加绑定必须传输的结构化诊断。
    pub fn with_diagnostic(mut self, diagnostic: DiagnosticReport) -> Self {
        self.diagnostic = Some(diagnostic);
        self
    }

    /// 解析失败的便捷构造函数。
    pub fn parse(message: impl Into<String>) -> Self {
        Self::new(ErrorCode::InputParse, message)
    }

    /// 域外输入的便捷构造函数。
    pub fn out_of_domain(message: impl Into<String>) -> Self {
        Self::new(ErrorCode::InputOutOfDomain, message)
    }
}

impl fmt::Display for GogError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}: {}", self.code.as_str(), self.message)
    }
}

impl Diagnostic for GogError {
    fn code(&self) -> &'static str {
        self.code.as_str()
    }

    fn params(&self) -> serde_json::Value {
        self.diagnostic.as_ref().map_or_else(|| serde_json::json!({}), |report| report.params.clone())
    }
}

impl std::error::Error for GogError {}

/// 核心各处使用的结果别名。
pub type Result<T> = std::result::Result<T, GogError>;
