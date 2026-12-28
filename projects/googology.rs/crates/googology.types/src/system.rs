//! 记法身份与公开能力描述。

use serde::{
    Deserialize, Serialize,
    de::value::{Error, StrDeserializer},
};

use crate::reasoning::RuleReference;

/// 记法系统的标识符。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SystemId {
    /// 非负有限整数。
    Nat,
    /// 低于 epsilon-zero 的 Cantor 规范形。
    Cnf,
    /// 限制为高度 1 的 BM4 数组。
    Bms,
    /// 低于小 Veblen 序数的二元 Veblen 规范形。
    Veblen,
    /// 满足 ν ≤ ω 的 Buchholz ψ_ν 规范形。
    Bocf,
    /// 低于 `ε_{Ω+1}` 的 Madore ψ 规范形。
    Mocf,
    /// 低于 epsilon-zero 的 Kirby–Paris hydra。
    Hydra,
    /// 低于 epsilon-zero 的 Goodstein 遗传进制表示。
    Goodstein,
    /// 约化的两行对序列（PSS）。
    Pss,
    /// 原始序列系统（PrSS）：一行规范原始序列，与 BM4 一行偏移一对应。
    Prss,
    /// 定义在已声明前导一域上的 0-Y 数字词。
    #[serde(rename = "0-y")]
    ZeroY,
    /// 定义在已声明前导一域上的 1-Y 数字词（官方 whYmountain 展开）。
    #[serde(rename = "1-y")]
    OneY,
    /// 定义在已声明前导一域上的 ω-Y（w-y）数字词（官方 StudyAndExpandSequence 默认设置展开）。
    #[serde(rename = "w-y")]
    OmegaY,
}

impl SystemId {
    /// 仅解析精确的规范传输拼写。
    pub fn parse(raw: &str) -> Option<Self> {
        Self::deserialize(StrDeserializer::<Error>::new(raw)).ok()
    }

    /// 解析用户输入：规范拼写，兼容一轮旧写入的 `0y`。
    pub fn parse_input(raw: &str) -> Option<Self> {
        match raw {
            "0y" => Some(SystemId::ZeroY),
            _ => Self::parse(raw),
        }
    }

    /// 是否旧拼写别名；输出永远写规范拼写。
    pub const fn is_legacy_alias(raw: &str) -> bool {
        matches!(raw.as_bytes(), b"0y")
    }

    /// 规范的 id。
    pub const fn as_str(self) -> &'static str {
        match self {
            SystemId::Nat => "nat",
            SystemId::Cnf => "cnf",
            SystemId::Bms => "bms",
            SystemId::Veblen => "veblen",
            SystemId::Bocf => "bocf",
            SystemId::Mocf => "mocf",
            SystemId::Hydra => "hydra",
            SystemId::Goodstein => "goodstein",
            SystemId::Pss => "pss",
            SystemId::Prss => "prss",
            SystemId::ZeroY => "0-y",
            SystemId::OneY => "1-y",
            SystemId::OmegaY => "w-y",
        }
    }
}

/// 产品中彼此区分开的比较类别。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComparisonKind {
    /// 有限整数的大小。
    FiniteSize,
    /// 序数项的次序。
    OrdinalOrder,
    /// 函数增长指派的强度。
    GrowthStrength,
    /// 书写记法的次序，不含序数解释。
    NotationOrder,
}

impl ComparisonKind {
    /// 解析一种已记录的拼写。
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().replace('_', "-").as_str() {
            "finite-size" | "size" => Some(ComparisonKind::FiniteSize),
            "ordinal-order" | "ordinal" => Some(ComparisonKind::OrdinalOrder),
            "growth-strength" | "growth" => Some(ComparisonKind::GrowthStrength),
            "notation-order" | "notation" | "lexicographic" => Some(ComparisonKind::NotationOrder),
            _ => None,
        }
    }

    /// 规范的拼写。
    pub const fn as_str(self) -> &'static str {
        match self {
            ComparisonKind::FiniteSize => "finite-size",
            ComparisonKind::OrdinalOrder => "ordinal-order",
            ComparisonKind::GrowthStrength => "growth-strength",
            ComparisonKind::NotationOrder => "notation-order",
        }
    }
}

/// 单个系统的能力声明。
#[derive(Debug, Clone, Serialize)]
pub struct SystemInfo {
    /// 规范的 id。
    pub id: &'static str,
    /// 规则版本。
    pub version: &'static str,
    /// 已声明的域。
    pub domain: &'static str,
    /// 该系统可独立判定的比较类别。
    pub comparison_kinds: Vec<&'static str>,
    /// 为该系统实现的操作。
    pub operations: Vec<&'static str>,
    /// 是否已实现基本列。
    pub fundamental_sequence: bool,
    /// 序数值支持：`exact`、`partial` 或 `unavailable`。
    pub ordinal_value: &'static str,
    /// 由该系统拥有的规则。
    pub rules: Vec<RuleReference>,
}

#[cfg(test)]
mod tests {
    use super::SystemId;

    #[test]
    fn wire_ids_agree_with_dispatch() {
        let cases = [
            (SystemId::Nat, "nat"),
            (SystemId::Cnf, "cnf"),
            (SystemId::Bms, "bms"),
            (SystemId::Veblen, "veblen"),
            (SystemId::Bocf, "bocf"),
            (SystemId::Mocf, "mocf"),
            (SystemId::Hydra, "hydra"),
            (SystemId::Goodstein, "goodstein"),
            (SystemId::Pss, "pss"),
            (SystemId::Prss, "prss"),
            (SystemId::ZeroY, "0-y"),
            (SystemId::OneY, "1-y"),
            (SystemId::OmegaY, "w-y"),
        ];
        for (id, spelling) in cases {
            assert_eq!(id.as_str(), spelling);
            assert_eq!(SystemId::parse(spelling), Some(id));
            assert_eq!(serde_json::to_string(&id).unwrap(), format!("\"{spelling}\""));
        }
    }

    #[test]
    fn wire_ids_reject_old_aliases_and_noncanonical_spellings() {
        for old in ["bm4", "bm4-h1", "nat-int", "integer", "pair-sequence", "BMS", " bms ", "zeroy", "y"] {
            assert_eq!(SystemId::parse(old), None);
        }
    }

    #[test]
    fn legacy_0y_remains_a_readable_input_alias_but_never_an_output() {
        assert_eq!(SystemId::parse("0y"), None);
        assert_eq!(SystemId::parse_input("0y"), Some(SystemId::ZeroY));
        assert_eq!(SystemId::parse_input("0-y"), Some(SystemId::ZeroY));
        assert_eq!(SystemId::ZeroY.as_str(), "0-y");
        assert_eq!(serde_json::to_string(&SystemId::ZeroY).unwrap(), "\"0-y\"");
    }
}
