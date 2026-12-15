//! 注册表（`systems` / `rules` / `bridges`）的线路形状。
//!
//! 这些是只读元数据：字段全部是字符串、布尔与列表，线路上保持
//! snake_case 合同（`comparison_kinds` 等），由 `#[js_name]` 固定，
//! TS 声明与两端转换共用同一份结构。

use googology_bridge::BridgeMeta as EngineBridgeMeta;
use googology_types::{reasoning::RuleMeta as EngineRuleMeta, system::SystemInfo as EngineSystemInfo};

use crate::report::WireRuleReference;

/// 单个系统的能力声明。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq)]
pub struct WireSystemInfo {
    /// 规范的 id。
    pub id: String,
    /// 规则版本。
    pub version: String,
    /// 已声明的域。
    pub domain: String,
    /// 该系统可独立判定的比较类别。
    #[js_name = "comparison_kinds"]
    pub comparison_kinds: Vec<String>,
    /// 为该系统实现的操作。
    pub operations: Vec<String>,
    /// 是否已实现基本列。
    #[js_name = "fundamental_sequence"]
    pub fundamental_sequence: bool,
    /// 序数值支持：`exact`、`partial` 或 `unavailable`。
    #[js_name = "ordinal_value"]
    pub ordinal_value: String,
    /// 由该系统拥有的规则。
    pub rules: Vec<WireRuleReference>,
}

impl From<&EngineSystemInfo> for WireSystemInfo {
    fn from(info: &EngineSystemInfo) -> Self {
        Self {
            id: info.id.to_string(),
            version: info.version.to_string(),
            domain: info.domain.to_string(),
            comparison_kinds: info.comparison_kinds.iter().map(|kind| kind.to_string()).collect(),
            operations: info.operations.iter().map(|operation| operation.to_string()).collect(),
            fundamental_sequence: info.fundamental_sequence,
            ordinal_value: info.ordinal_value.to_string(),
            rules: info.rules.iter().map(WireRuleReference::from).collect(),
        }
    }
}

/// 静态规则元数据。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireRuleInfo {
    /// 稳定的规则 id。
    pub id: String,
    /// 拥有该规则的记法系统或桥。
    pub system: String,
    /// 规则版本。
    pub version: String,
    /// 适用域。
    pub domain: String,
    /// 所保持的关系或值。
    pub preserves: String,
    /// 一句话描述。
    pub description: String,
}

impl From<&EngineRuleMeta> for WireRuleInfo {
    fn from(meta: &EngineRuleMeta) -> Self {
        Self {
            id: meta.id.to_string(),
            system: meta.system.to_string(),
            version: meta.version.to_string(),
            domain: meta.domain.to_string(),
            preserves: meta.preserves.to_string(),
            description: meta.description.to_string(),
        }
    }
}

/// 静态桥元数据。
#[cfg_attr(feature = "native", wae::object)]
#[cfg_attr(feature = "wasm", wae_wasm::wasm_object)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WireBridgeInfo {
    /// 稳定的桥 id。
    pub id: String,
    /// 桥版本。
    pub version: String,
    /// 源系统。
    pub from: String,
    /// 目标系统。
    pub to: String,
    /// 声明的适用范围域。
    pub domain: String,
    /// 所保持的关系或值。
    pub preserves: String,
    /// 一句话描述。
    pub description: String,
}

impl From<&EngineBridgeMeta> for WireBridgeInfo {
    fn from(meta: &EngineBridgeMeta) -> Self {
        Self {
            id: meta.id.to_string(),
            version: meta.version.to_string(),
            from: meta.from.to_string(),
            to: meta.to.to_string(),
            domain: meta.domain.to_string(),
            preserves: meta.preserves.to_string(),
            description: meta.description.to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn system_info_keeps_the_snake_case_protocol() {
        let info = EngineSystemInfo {
            id: "cnf",
            version: "1",
            domain: "below epsilon-zero",
            comparison_kinds: vec!["ordinal-order"],
            operations: vec!["fs", "compare"],
            fundamental_sequence: true,
            ordinal_value: "exact",
            rules: Vec::new(),
        };
        let wire = WireSystemInfo::from(&info);
        assert_eq!(wire.comparison_kinds, vec!["ordinal-order".to_string()]);
        assert!(wire.fundamental_sequence);
        assert_eq!(wire.ordinal_value, "exact");
    }

    /// 注册表字段生成声明时保持线路合同，不被 camelCase 默认改写。
    #[cfg(feature = "native")]
    #[test]
    fn declarations_keep_the_protocol_names() {
        use wae::{TsType, TypeDecl};

        let mut declarations = Vec::<TypeDecl>::new();
        WireSystemInfo::declarations(&mut declarations);
        let system = declarations.iter().find(|decl| decl.name == "WireSystemInfo").unwrap();
        assert!(system.text.contains("comparison_kinds: Array<string>"), "{}", system.text);
        assert!(system.text.contains("fundamental_sequence: boolean"), "{}", system.text);
        assert!(system.text.contains("ordinal_value: string"), "{}", system.text);
    }
}
