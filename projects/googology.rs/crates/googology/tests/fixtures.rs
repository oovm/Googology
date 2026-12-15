//! 共享行为语料对拍。
//!
//! `documentation/fixtures/0y.json` 是 0-Y 的跨宿主真相源：Rust、Node addon、
//! WASM 与 TypeScript SDK 必须对同一组输入给出一致的结果、切分记录、推导
//! 轨迹与错误码。本测试在 Rust 引擎一侧执行每个用例。

use googology::{
    engine::{Engine, Operand},
    types::system::SystemId,
};
use serde_json::Value;

fn engine() -> Engine {
    Engine
}

fn fixture() -> Value {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../documentation/fixtures/0y.json");
    let raw = std::fs::read_to_string(path).expect("the 0-Y fixture must exist at documentation/fixtures/0y.json");
    serde_json::from_str(&raw).expect("the 0-Y fixture must be valid JSON")
}

fn bms_fixture() -> Value {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../documentation/fixtures/bms.json");
    let raw = std::fs::read_to_string(path).expect("the BM4 fixture must exist at documentation/fixtures/bms.json");
    serde_json::from_str(&raw).expect("the BM4 fixture must be valid JSON")
}

#[test]
fn every_zero_y_case_matches_the_shared_corpus() {
    let fixture = fixture();
    for case in fixture["cases"].as_array().unwrap() {
        let name = case["name"].as_str().unwrap();
        let term = case["term"].as_str().unwrap();
        let index = case["index"].as_u64().unwrap();
        let budget = case.get("budget").and_then(Value::as_u64).unwrap_or(1_000_000);
        let report = engine().fs(SystemId::ZeroY, term, index, budget);
        if let Some(expected) = case.get("error").and_then(Value::as_str) {
            let error = report.expect_err("`{name}` must fail");
            assert_eq!(expected, error.code.as_str(), "`{name}` error code");
            continue;
        }
        let report = report.unwrap_or_else(|error| panic!("`{name}` failed: {error}"));
        if let Some(code) = case.get("code").and_then(Value::as_str) {
            assert_eq!(case["status"].as_str().unwrap(), report.status, "`{name}` status");
            assert_eq!(code, report.reason.as_ref().expect("a stopped observation carries a reason").code, "`{name}` reason");
            continue;
        }
        assert_eq!("expanded", report.status, "`{name}` status");
        assert_eq!(case["result"].as_str().unwrap(), report.result.as_deref().unwrap(), "`{name}` result");

        if let Some(expected) = case.get("record") {
            let record = report.y.as_ref().unwrap_or_else(|| panic!("`{name}` must carry a block record"));
            let wire = serde_json::to_value(record).unwrap();
            for field in ["root", "active_row", "width", "copies", "head", "result"] {
                assert_eq!(expected[field], wire[field], "`{name}` record.{field}");
            }
            for field in ["good", "bad", "added"] {
                assert_eq!(expected[field], wire[field], "`{name}` record.{field}");
            }
        }
        else {
            assert!(report.y.is_none(), "`{name}` must not carry a block record");
        }

        if let Some(trace) = case.get("trace") {
            let reconstruct = report
                .reasoning
                .iter()
                .find(|step| step.kind == googology::types::reasoning::StepKind::Reconstruct)
                .expect("a reconstructed tape carries a reconstruct step");
            assert_eq!(trace["heights"], reconstruct.params["heights"], "`{name}` heights");
            assert_eq!(trace["rows"], reconstruct.params["rows"], "`{name}` rows");
        }
    }
}

#[test]
fn every_bms_case_matches_the_shared_corpus() {
    let fixture = bms_fixture();
    for case in fixture["cases"].as_array().unwrap() {
        let name = case["name"].as_str().unwrap();
        let term = case["term"].as_str().unwrap();
        let index = case["index"].as_u64().unwrap();
        if let Some(expected) = case.get("error").and_then(Value::as_str) {
            let error = engine().fs(SystemId::Bms, term, index, 1_000_000).expect_err("`{name}` must fail");
            assert_eq!(expected, error.code.as_str(), "`{name}` error code");
            continue;
        }
        let report =
            engine().fs(SystemId::Bms, term, index, 1_000_000).unwrap_or_else(|error| panic!("`{name}` failed: {error}"));
        assert_eq!("expanded", report.status, "`{name}` status");
        assert_eq!(case["result"].as_str().unwrap(), report.result.as_deref().unwrap(), "`{name}` result");
        match case.get("record") {
            Some(Value::Null) => {
                assert!(report.bms.is_none(), "`{name}` must not carry a record");
                continue;
            }
            Some(expected) => {
                let wire = serde_json::to_value(report.bms.as_ref().unwrap_or_else(|| panic!("`{name}` record"))).unwrap();
                assert_eq!(&expected["parent"], &wire["parent"], "`{name}` parent");
                assert_eq!(&expected["copies"], &wire["copies"], "`{name}` copies");
                assert_eq!(&expected["result"], &wire["result"], "`{name}` result record");
                for field in ["good", "bad", "added"] {
                    if let Some(items) = expected.get(field) {
                        assert_eq!(items, &wire[field], "`{name}` {field}");
                    }
                }
                if let Some(active_row) = expected.get("active_row") {
                    assert_eq!(Some(active_row), wire.get("active_row"), "`{name}` active row");
                    assert_eq!(expected.get("delta"), wire.get("delta"), "`{name}` delta");
                }
                else {
                    assert!(wire.get("active_row").is_none(), "`{name}` must not carry multi-row fields");
                }
            }
            None => {}
        }
    }
}

#[test]
fn the_zero_y_drive_events_carry_the_same_record() {
    let fixture = fixture();
    for case in fixture["cases"].as_array().unwrap() {
        let Some(expected) = case.get("record")
        else {
            continue;
        };
        let name = case["name"].as_str().unwrap();
        let report = engine()
            .run(SystemId::ZeroY, case["term"].as_str().unwrap(), &[case["index"].as_u64().unwrap()], 1_000_000)
            .unwrap_or_else(|error| panic!("`{name}` drive failed: {error}"));
        let event =
            report.steps.last().expect("the driven plan committed a step").event.as_ref().expect("the step carries an event");
        assert_eq!(expected["root"], event["y"]["root"], "`{name}` driven root");
        assert_eq!(expected["head"], event["y"]["head"], "`{name}` driven head");
        assert_eq!(expected["result"], event["y"]["result"], "`{name}` driven result");
    }
}

#[test]
fn parsed_operands_keep_the_fixture_terms() {
    let fixture = fixture();
    for case in fixture["cases"].as_array().unwrap() {
        let term = case["term"].as_str().unwrap();
        if case.get("error").is_some() {
            continue;
        }
        let report =
            engine().parse(Operand::new(SystemId::ZeroY, term)).unwrap_or_else(|error| panic!("parse `{term}`: {error}"));
        assert_eq!(term, report.normalized, "normalized `{term}`");
    }
}
