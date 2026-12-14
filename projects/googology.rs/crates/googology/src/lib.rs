//! OpenGoogology 记法工具箱的公开 Rust 外观。
//!
//! 该外观仅声明公开命名空间，并重导出拥有它们的
//! crate。分派、注册表、默认参数与数学
//! 规则都位于实现 crate 中。

#![deny(missing_docs)]

/// 共享契约：系统身份、预算、推导记录与
/// 诊断。
pub mod types {
    pub use googology_types::*;
}

/// 序数记法及其各自的解析、规范化、次序与
/// 基本列。
pub mod ordinal {
    pub use googology_ordinal::*;
}

/// 重写系统及其推导记录。
pub mod rewrite {
    pub use googology_rewrite::*;
}

/// 记法之间带有已声明域的显式翻译。
pub mod bridge {
    pub use googology_bridge::*;
}

/// 在具体项上进行的有界快速增长与 Hardy 层级求值。
pub mod growth {
    pub use googology_growth::*;
}

/// 把项与推导投影为 TeX 与图形。
pub mod presentation {
    pub use googology_presentation::*;
}

/// 系统分派、桥选择与能力聚合。
pub mod engine {
    pub use googology_engine::*;
}
