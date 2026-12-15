//! 规则元数据与推导记录。
//!
//! 每个结论都指明产生它的规则。规则带版本，
//! 并声明其域与所保持的关系。解析或展开
//! 某种记法从不意味着跨系统规则存在。

use serde::Serialize;

use crate::error::GogError;

/// 暴露给调用方的规则。
#[derive(Debug, Clone, Serialize)]
pub struct RuleReference {
    /// 稳定的规则 id，包含版本后缀。
    pub id: String,
    /// 规则的版本。
    pub version: String,
    /// 已声明的适用域。
    pub domain: String,
    /// 规则所保持的关系或值。
    pub preserves: String,
}

/// 推导步骤的类别。
///
/// 类别是稳定的传输值；调用方据此选择本地化文案，
/// 而不是解析一句英文。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum StepKind {
    /// 解析并规范化了某个输入项。
    Parse,
    /// 规范化了已解析的项。
    Normalize,
    /// 比较了两个项。
    Compare,
    /// 经过了一座已注册的桥。
    Bridge,
    /// 在系统之间转换了项。
    Convert,
    /// 应用了基本列规则。
    Expand,
    /// 从记号重建了内部执行状态。
    Reconstruct,
    /// 对增长层级求值一步。
    Evaluate,
    /// 应用了一次重写步骤，例如 hydra 步或 Goodstein 步。
    Step,
    /// 附加了精确的序数值。
    Value,
}

/// 推导中的一步。
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct ReasoningStep {
    /// 本步使用的规则 id。
    pub rule: String,
    /// 步骤的类别。
    pub kind: StepKind,
    /// 由规则拥有的结构化参数。
    pub params: serde_json::Value,
}

impl ReasoningStep {
    /// 创建一个结构化推导步骤。
    pub fn new(rule: impl Into<String>, kind: StepKind, params: serde_json::Value) -> Self {
        Self { rule: rule.into(), kind, params }
    }
}

/// 判断为何未定或不可适用。
#[derive(Debug, Clone, Serialize)]
pub struct Reason {
    /// 稳定的原因代码，通常是失败代码。
    pub code: String,
    /// 技术性说明。
    pub message: String,
    /// 结构化诊断参数（当失败携带它们时）。
    #[serde(skip_serializing_if = "Option::is_none")]
    pub params: Option<serde_json::Value>,
}

impl Reason {
    /// 从错误代码与消息创建原因。
    pub fn new(code: &str, message: impl Into<String>) -> Self {
        Self { code: code.to_string(), message: message.into(), params: None }
    }

    /// 创建一个携带 `error` 的结构化诊断的原因。
    pub fn from_error(error: &GogError) -> Self {
        Self {
            code: error.code.as_str().to_string(),
            message: error.message.clone(),
            params: error.diagnostic.as_ref().map(|report| report.params.clone()),
        }
    }
}

/// 静态规则元数据。
#[derive(Debug, Clone, Serialize)]
pub struct RuleMeta {
    /// 稳定的规则 id。
    pub id: &'static str,
    /// 拥有该规则的记法系统或桥。
    pub system: &'static str,
    /// 规则版本。
    pub version: &'static str,
    /// 适用域。
    pub domain: &'static str,
    /// 所保持的关系或值。
    pub preserves: &'static str,
    /// 一句话描述。
    pub description: &'static str,
}

impl RuleMeta {
    /// 把元数据转换为嵌入报告中的引用。
    pub fn reference(&self) -> RuleReference {
        RuleReference {
            id: self.id.to_string(),
            version: self.version.to_string(),
            domain: self.domain.to_string(),
            preserves: self.preserves.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn steps_serialize_a_kind_and_structured_params() {
        let step = ReasoningStep::new("bms/fundamental-sequence@1", StepKind::Expand, serde_json::json!({ "index": "2" }));
        assert_eq!(
            serde_json::to_value(&step).unwrap(),
            serde_json::json!({
                "rule": "bms/fundamental-sequence@1",
                "kind": "expand",
                "params": { "index": "2" },
            })
        );
    }
}
