//! 深渊图固定预期与反向对读的独立测试。
//!
//! 预期值来自 `documentation/fixtures/abyss.json`（由任务书数字与 BMS 父表规则
//! 独立算出），不取自本实现。

use googology_rewrite::abyss::{self, AbyssValueKind};
use googology_types::{budget::Budget, system::SystemId};
use serde_json::Value;

fn fixture() -> Value {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../documentation/fixtures/abyss.json");
    let raw = std::fs::read_to_string(path).expect("the abyss fixture must exist at documentation/fixtures/abyss.json");
    serde_json::from_str(&raw).expect("the abyss fixture must be valid JSON")
}

fn system_of(name: &str) -> SystemId {
    match name {
        "0-y" => SystemId::ZeroY,
        "bms" => SystemId::Bms,
        other => panic!("unknown fixture system `{other}`"),
    }
}

fn case<'a>(fixture: &'a Value, name: &str) -> &'a Value {
    fixture["cases"]
        .as_array()
        .unwrap()
        .iter()
        .find(|case| case["name"].as_str() == Some(name))
        .unwrap_or_else(|| panic!("missing abyss fixture case `{name}`"))
}

fn kind_name(kind: AbyssValueKind) -> &'static str {
    match kind {
        AbyssValueKind::Explicit => "explicit",
        AbyssValueKind::Unit => "unit",
        AbyssValueKind::Auxiliary => "auxiliary",
    }
}

fn word_of(values: &[Vec<abyss::AbyssValue>]) -> String {
    values[0].iter().map(|cell| cell.value.clone()).collect::<Vec<_>>().join(",")
}

#[test]
fn fixed_cases_match_independent_expectations() {
    let fixture = fixture();
    let cases = fixture["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 3);
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let system = system_of(case["system"].as_str().unwrap());
        let term = case["term"].as_str().unwrap();
        let mut budget = Budget::new(1_000_000);
        let got = abyss::from_system(system, term, &mut budget).unwrap_or_else(|error| panic!("{name}: {error}"));
        assert_eq!(got.system, case["system"].as_str().unwrap(), "{name} system");
        assert_eq!(got.normalized, case["normalized"].as_str().unwrap(), "{name} normalized");
        assert_eq!(got.columns, case["columns"].as_u64().unwrap() as usize, "{name} columns");
        assert_eq!(got.depths, case["depths"].as_u64().unwrap() as usize, "{name} depths");
        assert_eq!(got.pairable, case["pairable"].as_bool().unwrap(), "{name} pairable");
        assert_eq!(got.matrix.as_deref(), case["matrix"].as_str(), "{name} matrix");
        assert_eq!(got.pair_block.as_deref(), case["pair_block"].as_str(), "{name} pair_block");

        let expected_values = case["values"].as_array().unwrap();
        let expected_kinds = case["kinds"].as_array().unwrap();
        let readings = got.values.as_ref().unwrap_or_else(|| panic!("{name} values"));
        assert_eq!(readings.len(), expected_values.len(), "{name} value rows");
        for row in 0..readings.len() {
            let want_values = expected_values[row].as_array().unwrap();
            let want_kinds = expected_kinds[row].as_array().unwrap();
            assert_eq!(readings[row].len(), want_values.len(), "{name} value row {row} columns");
            for column in 0..readings[row].len() {
                assert_eq!(readings[row][column].value, want_values[column].as_str().unwrap(), "{name} value {row},{column}");
                assert_eq!(
                    kind_name(readings[row][column].kind),
                    want_kinds[column].as_str().unwrap(),
                    "{name} kind {row},{column}"
                );
            }
        }
        assert_eq!(serde_json::to_value(&got.levels).unwrap(), case["levels"], "{name} levels");
        assert_eq!(serde_json::to_value(&got.parents).unwrap(), case["parents"], "{name} parents");
        let counts = &case["counts"];
        assert_eq!(got.number_count(), counts["numbers"].as_u64().unwrap() as usize, "{name} numbers");
        assert_eq!(got.matrix_cell_count(), counts["matrix_cells"].as_u64().unwrap() as usize, "{name} matrix cells");
        assert_eq!(got.leg_count(), counts["legs"].as_u64().unwrap() as usize, "{name} legs");
        assert_eq!(abyss::verify_abyss(&got), Ok(()), "{name} verifies");
    }
}

#[test]
fn pairs_round_trip_through_the_other_view() {
    let fixture = fixture();

    let a = case(&fixture, "fifteen-columns");
    let a_term = a["term"].as_str().unwrap();
    let mut budget = Budget::new(1_000_000);
    let a_from_word = abyss::from_zero_y(a_term, &mut budget).unwrap();
    assert!(a_from_word.pairable);
    let a_matrix = a_from_word.matrix.clone().unwrap();
    assert_eq!(a_matrix, a["matrix"].as_str().unwrap());
    let a_from_matrix = abyss::from_bms(&a_matrix).unwrap();
    assert!(a_from_matrix.pairable);
    assert_eq!(a_from_matrix.values, a_from_word.values);
    assert_eq!(a_from_matrix.levels, a_from_word.levels);
    assert_eq!(a_from_matrix.parents, a_from_word.parents);
    assert_eq!(a_from_matrix.matrix.as_deref(), Some(a_matrix.as_str()));
    assert_eq!(a_from_matrix.columns, 15);
    assert_eq!(a_from_matrix.depths, 3);
    assert_eq!(a_from_matrix.levels.len(), 3);
    assert_eq!(a_from_matrix.leg_count(), 37);
    assert_eq!(a_from_matrix.matrix_cell_count(), 45);
    assert_eq!(a_from_matrix.number_count(), 60);
    assert!(
        a_from_matrix.values.as_ref().unwrap()[3]
            .iter()
            .all(|cell| cell.value == "1" && cell.kind == AbyssValueKind::Auxiliary)
    );
    // 末列先到 1 时只结束该列，整图仍画到全 1 的辅助行。
    assert_eq!(a_from_matrix.values.as_ref().unwrap()[3].len(), 15);
    assert_eq!(a_from_matrix.parents[0][14], Some(6));
    assert_eq!(a_from_matrix.parents[1][14], None);
    assert_eq!(a_from_matrix.parents[2][14], None);

    let b = case(&fixture, "eight-columns");
    let b_term = b["term"].as_str().unwrap();
    let b_from_matrix = abyss::from_bms(b_term).unwrap();
    assert!(b_from_matrix.pairable);
    let b_readings = b_from_matrix.values.as_ref().unwrap();
    assert_eq!(word_of(b_readings), "1,4,10,8,14,18,24,14");
    let b_word = word_of(b_readings);
    let mut budget = Budget::new(1_000_000);
    let b_from_word = abyss::from_zero_y(&b_word, &mut budget).unwrap();
    assert!(b_from_word.pairable);
    assert_eq!(b_from_word.levels, b_from_matrix.levels);
    assert_eq!(b_from_word.parents, b_from_matrix.parents);
    assert_eq!(b_from_word.values, b_from_matrix.values);
    assert_eq!(b_from_word.matrix.as_deref(), Some(b_term));
    // 八列末项三层父项都指向第 4 列（存储列 c3），不能接到更近的第 6 列（存储列 c5）。
    assert_eq!(b_from_matrix.parents[0][7], Some(3));
    assert_eq!(b_from_matrix.parents[1][7], Some(3));
    assert_eq!(b_from_matrix.parents[2][7], Some(3));
    assert_eq!(b_from_matrix.leg_count(), 19);
    assert_eq!(b_from_matrix.matrix_cell_count(), 24);
    assert_eq!(b_from_matrix.number_count(), 32);
}

#[test]
fn minimum_word_one_two_and_all_ones_word() {
    let mut budget = Budget::new(1_000_000);
    let minimum = abyss::from_zero_y("1,2", &mut budget).unwrap();
    assert_eq!(minimum.columns, 2);
    assert_eq!(minimum.depths, 1);
    assert_eq!(minimum.leg_count(), 1);
    assert_eq!(minimum.parents, vec![vec![None, Some(0)]]);
    assert_eq!(minimum.levels, vec![vec![0, 1]]);
    assert_eq!(minimum.matrix.as_deref(), Some("(0)(1)"));
    assert!(minimum.pairable);
    let values = minimum.values.as_ref().unwrap();
    assert_eq!(values.len(), 2);
    assert_eq!(
        values[0],
        vec![
            abyss::AbyssValue { value: "1".to_string(), kind: AbyssValueKind::Explicit },
            abyss::AbyssValue { value: "2".to_string(), kind: AbyssValueKind::Explicit }
        ]
    );
    assert_eq!(
        values[1],
        vec![
            abyss::AbyssValue { value: "1".to_string(), kind: AbyssValueKind::Auxiliary },
            abyss::AbyssValue { value: "1".to_string(), kind: AbyssValueKind::Auxiliary }
        ]
    );
    assert_eq!(abyss::verify_abyss(&minimum), Ok(()));

    let mut budget = Budget::new(1_000_000);
    let ones = abyss::from_zero_y("1", &mut budget).unwrap();
    assert_eq!(ones.columns, 1);
    assert_eq!(ones.depths, 0);
    assert_eq!(ones.leg_count(), 0);
    assert_eq!(ones.matrix, None);
    assert!(!ones.pairable);
    assert_eq!(ones.values.as_ref().unwrap().len(), 1);
    assert_eq!(ones.values.as_ref().unwrap()[0][0].value, "1");
    assert_eq!(abyss::verify_abyss(&ones), Ok(()));
}

#[test]
fn tampered_third_parent_is_rejected_with_its_address() {
    let fixture = fixture();
    let case = case(&fixture, "eight-columns");
    let term = case["term"].as_str().unwrap();
    let good = abyss::from_bms(term).unwrap();
    let mut tampered = good.clone();
    tampered.parents[2][7] = Some(6);
    let mismatch = abyss::verify_abyss(&tampered).unwrap_err();
    assert_eq!(mismatch.depth, Some(2));
    assert_eq!(mismatch.column, Some(7));
    assert_eq!(mismatch.field, "parent");
    assert_eq!(mismatch.expected, "3");
    assert_eq!(mismatch.found, "6");
    let error = abyss::mismatch_error(&mismatch);
    let report = error.diagnostic.as_ref().unwrap();
    assert_eq!(report.code, "abyss/mismatch");
    assert_eq!(report.params["depth"], serde_json::json!("2"));
    assert_eq!(report.params["column"], serde_json::json!("7"));

    // 把末列误接到更近的 c5 而不是 c3，同样按列地址定位失败。
    let mut tampered = good.clone();
    tampered.parents[2][7] = Some(5);
    let mismatch = abyss::verify_abyss(&tampered).unwrap_err();
    assert_eq!(mismatch.depth, Some(2));
    assert_eq!(mismatch.column, Some(7));
    assert_eq!(mismatch.field, "parent");
    assert_eq!(mismatch.expected, "3");
    assert_eq!(mismatch.found, "5");

    // 篡改差格同样会按地址定位失败。
    let mut tampered_value = good.clone();
    tampered_value.values.as_mut().unwrap()[3][7].value = "2".to_string();
    let mismatch = abyss::verify_abyss(&tampered_value).unwrap_err();
    assert_eq!(mismatch.depth, Some(3));
    assert_eq!(mismatch.column, Some(7));
    assert_eq!(mismatch.field, "value");
}

#[test]
fn missing_rows_columns_and_none_parents_stay_distinct() {
    let fixture = fixture();
    let term = case(&fixture, "eight-columns")["term"].as_str().unwrap();
    let good = abyss::from_bms(term).unwrap();

    let mut short_parent = good.clone();
    short_parent.parents[0].pop();
    let mismatch = abyss::verify_abyss(&short_parent).unwrap_err();
    assert_eq!(mismatch.depth, Some(0));
    assert_eq!(mismatch.column, None);
    assert_eq!(mismatch.field, "parent-columns");
    assert_eq!(mismatch.expected, "8");
    assert_eq!(mismatch.found, "7");

    let mut missing_parent_row = good.clone();
    missing_parent_row.parents.pop();
    let mismatch = abyss::verify_abyss(&missing_parent_row).unwrap_err();
    assert_eq!(mismatch.depth, None);
    assert_eq!(mismatch.field, "parent-rows");

    let mut short_level = good.clone();
    short_level.levels[1].pop();
    let mismatch = abyss::verify_abyss(&short_level).unwrap_err();
    assert_eq!(mismatch.depth, Some(1));
    assert_eq!(mismatch.column, None);
    assert_eq!(mismatch.field, "level-columns");

    let mut changed_none = good;
    changed_none.parents[2][3] = Some(1);
    let mismatch = abyss::verify_abyss(&changed_none).unwrap_err();
    assert_eq!(mismatch.depth, Some(2));
    assert_eq!(mismatch.column, Some(3));
    assert_eq!(mismatch.field, "parent");
    assert_eq!(mismatch.expected, "none");
    assert_eq!(mismatch.found, "1");
}

#[test]
fn non_pairable_matrix_keeps_a_bms_only_structure() {
    // 标准多行矩阵，但第 1 行 c2 的阶数 2 的父项 c1 阶数为 0，不满足 k−1 条件。
    let term = "(0,0,0)(1,0,0)(2,2,2)";
    let single = abyss::from_bms(term).unwrap();
    assert_eq!(single.columns, 3);
    assert_eq!(single.depths, 3);
    assert!(!single.pairable);
    assert_eq!(single.values, None);
    assert_eq!(single.matrix.as_deref(), Some(term));
    assert_eq!(single.leg_count(), 4);
    assert_eq!(single.levels[1][2], 2);
    assert_eq!(single.parents[1][2], Some(1));
    assert!(single.pair_block.as_deref().unwrap().contains("k-1"));
    assert_eq!(abyss::verify_abyss(&single), Ok(()));
}
