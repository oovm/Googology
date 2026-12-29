//! BM4 多行纵切的引擎合同。
//!
//! 多行矩阵只有字典序与展开：序数序、排名与桥接
//! 仍限定在规范一行子域；一行路径的行为逐字保持。

use googology::{
    engine::{Engine, Operand},
    types::{
        error::ErrorCode,
        system::{ComparisonKind, SystemId},
    },
};

fn engine() -> Engine {
    Engine
}

fn operand(system: &str, term: &str) -> Operand {
    Operand::new(SystemId::parse(system).unwrap(), term)
}

#[test]
fn multi_row_comparison_reports_the_notation_order() {
    let report = engine().compare(operand("bms", "(0,0)(1,1)(2,2)"), operand("bms", "(0,0)(1,1)(2,1)"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.kind, "notation-order");
    assert_eq!(report.relation, Some("gt"));
    assert!(report.rules.iter().any(|rule| rule.id == "bms/order@2"));
    assert!(report.rules.iter().any(|rule| rule.id == "bms/syntax@2"));
}

#[test]
fn an_explicit_ordinal_order_on_multi_row_matrices_is_refused() {
    let error = engine()
        .compare(operand("bms", "(0,0)(1,1)(2,2)"), operand("bms", "(0,0)(1,1)(2,1)"), Some(ComparisonKind::OrdinalOrder))
        .unwrap_err();
    assert_eq!(error.code, ErrorCode::CompareKindNotSupported);
}

#[test]
fn height_one_keeps_the_ordinal_order_rule() {
    let report = engine().compare(operand("bms", "(0)(1)"), operand("bms", "(0)(1)(1)"), None).unwrap();
    assert_eq!(report.kind, "ordinal-order");
    assert!(report.rules.iter().any(|rule| rule.id == "bms/order@1"));
}

#[test]
fn multi_row_rank_and_bridges_stay_undecided() {
    let report = engine().rank(operand("bms", "(0,0)(1,1)(2,2)"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "rule/unavailable");

    let error = engine().convert(operand("bms", "(0,0)(1,1)(2,2)"), SystemId::Cnf).unwrap_err();
    assert_eq!(error.code, ErrorCode::BridgeOutOfDomain);
}

#[test]
fn multi_row_expansion_uses_the_second_rule_version() {
    let report = engine().fs(SystemId::Bms, "(0,0)(1,1)(2,2)", 2, 100_000).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("(0,0)(1,1)(2,1)(3,1)"));
    assert!(report.rules.iter().any(|rule| rule.id == "bms/fundamental-sequence@2"));
    let record = report.bms.expect("a limit expansion carries a record");
    assert_eq!(record.active_row, Some(1));
    assert_eq!(record.root, 1);
    assert_eq!(record.delta.as_deref().unwrap(), ["1", "0"]);
    assert_eq!(record.copies, 3);
    assert_eq!(record.ascended.as_ref().unwrap().len(), 1);

    let block = report.block.as_ref().expect("the bms report carries a block record");
    assert_eq!(block.root, Some(1));
    assert_eq!(block.active_row, Some(1));
    assert_eq!(block.rule, Some("bms/fundamental-sequence@2".to_string()));
    assert_eq!(block.copies, 3);
    assert_eq!(block.added, record.added);
    assert_eq!(block.delta, record.delta.as_deref().unwrap());
    let ascended_flags = record.ascended.as_ref().unwrap().iter().flatten().filter(|flag| **flag).count();
    assert_eq!(block.ascended.len(), ascended_flags);

    let driven = engine().run(SystemId::Bms, "(0,0)(1,1)(2,2)", &[2], 100_000).unwrap();
    let event = driven.steps[0].event.as_ref().expect("the driven step carries an event");
    assert_eq!(event["bms"]["root"], 1);
    assert_eq!(event["bms"]["active_row"], 1);
    assert_eq!(event["to"], "(0,0)(1,1)(2,1)(3,1)");
}

#[test]
fn the_height_one_record_keeps_no_multi_row_fields() {
    let report = engine().fs(SystemId::Bms, "(0)(1)(2)", 2, 100_000).unwrap();
    let record = report.bms.expect("a limit expansion carries a record");
    assert!(record.active_row.is_none());
    assert!(record.delta.is_none());
}

#[test]
fn non_standard_multi_row_forms_are_rejected() {
    for term in ["(0,0)(2,0)", "(0,1)(1,1)", "(1,0)(2,1)", "(0,0)(1,2)"] {
        let error = engine().parse(operand("bms", term)).unwrap_err();
        assert_eq!(error.code, ErrorCode::BmsOutOfDomain, "`{term}` must be rejected");
    }
}

#[test]
fn the_abyss_figure_covers_multiple_rows() {
    let report = googology::presentation::diagram::abyss(SystemId::Bms, "(0,0)(1,1)(2,2)").unwrap();
    assert_eq!(report.summary.kind, "abyss");
    assert_eq!(report.summary.system, "bms");
    assert_eq!(report.summary.cells.len(), 3);
    assert_eq!(report.summary.cells[2], vec!["2".to_string(), "2".to_string()]);
    assert_eq!(report.summary.parent_rows[1], vec![Some(0), Some(0)]);
    assert_eq!(report.summary.parent_rows[2], vec![Some(1), Some(1)]);
    // 6 个数据格（3 列 × 2 行），父边总数 4；活动行标出为 1。
    assert_eq!(report.summary.nodes, 6);
    assert_eq!(report.summary.edges, 4);
    assert_eq!(report.summary.active_row, Some(1));
    let mark = report.svg.lines().find(|line| line.contains("id=\"abyss-active-row\"")).unwrap();
    assert!(mark.contains("y1=\"126\"") && mark.contains("y2=\"142\""));
    let rule_ids: Vec<_> = report.summary.rules.iter().map(|rule| rule.id.as_str()).collect();
    assert!(rule_ids.contains(&"bms/syntax@2"));
    assert!(rule_ids.contains(&"bms/fundamental-sequence@2"));
    assert!(rule_ids.contains(&"bms/order@2"));
    assert!(!rule_ids.contains(&"bms/order@1"));
    assert!(report.svg.contains("abyss-cell-1-2"));
    assert!(googology::presentation::diagram::abyss(SystemId::Bms, "(0)(1)(2)").is_ok());
    let unsupported = googology::presentation::diagram::abyss(SystemId::Nat, "7").unwrap_err();
    assert_eq!(googology::types::error::GogError::from(unsupported).code, ErrorCode::DiagramUnsupported);
}
