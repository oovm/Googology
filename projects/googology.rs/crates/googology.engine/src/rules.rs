//! 门面组合各能力 crate 所拥有的规则集。

use googology_types::reasoning::{RuleMeta, RuleReference};

pub(crate) fn all() -> impl Iterator<Item = &'static RuleMeta> {
    [
        googology_ordinal::rules::RULES,
        googology_rewrite::rules::RULES,
        googology_growth::rules::RULES,
        googology_bridge::rules::RULES,
    ]
    .into_iter()
    .flatten()
}

pub(crate) fn find(id: &str) -> Option<&'static RuleMeta> {
    all().find(|rule| rule.id == id)
}

pub(crate) fn reference(id: &str) -> RuleReference {
    find(id).unwrap_or_else(|| panic!("unknown static rule id {id}")).reference()
}
