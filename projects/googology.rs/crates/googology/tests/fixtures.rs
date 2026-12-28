//! 共享行为语料对拍。
//!
//! `documentation/fixtures/0y.json` 是 0-Y 的跨宿主真相源：Rust、Node addon、
//! WASM 与 TypeScript SDK 必须对同一组输入给出一致的结果、切分记录、推导
//! 轨迹与错误码。本测试在 Rust 引擎一侧执行每个用例。
//!
//! 其余体系（veblen、bocf、mocf、hydra、goodstein、pss 与增长层级）各有一份
//! 同格式语料，`run_corpus` 用统一的操作词表逐项执行并断言。

use googology::{
    bridge::Preservation,
    engine::{Engine, Operand},
    growth::{Basis, Hierarchy},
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
            if let Some(candidates) = expected.get("candidates") {
                assert_eq!(candidates, &wire["candidates"], "`{name}` record.candidates");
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

/// 读取一份按体系命名的共享语料。
fn corpus(name: &str) -> Value {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../documentation/fixtures/");
    let raw = std::fs::read_to_string(format!("{path}{name}.json"))
        .unwrap_or_else(|error| panic!("the `{name}` corpus must exist at documentation/fixtures/{name}.json: {error}"));
    serde_json::from_str(&raw).unwrap_or_else(|error| panic!("the `{name}` corpus must be valid JSON: {error}"))
}

fn case_system(value: &Value, default: Option<SystemId>) -> SystemId {
    value
        .get("system")
        .and_then(Value::as_str)
        .map(|raw| SystemId::parse(raw).expect("corpus system"))
        .or(default)
        .expect("corpus case needs a system")
}

/// `right` 与 `from` 既可以是文本（沿用文件体系），也可以是带体系的对象。
fn case_operand(value: &Value, key: &str, default: Option<SystemId>) -> Operand {
    let entry = &value[key];
    if entry.is_object() {
        return Operand::new(case_system(entry, default), entry["term"].as_str().unwrap());
    }
    Operand::new(case_system(value, default), entry.as_str().unwrap_or_else(|| panic!("corpus `{key}` must be text")))
}

/// 语料的三类覆盖计数：精确结果、停止判定（含拒绝状态）与稳定错误码。
struct Tally {
    normal: usize,
    stopped: usize,
    rejected: usize,
}

/// 执行一份共享语料。每个操作都同时支持 `error`（稳定错误码）、
/// `status` + `code`（停止判定）与精确结果三种断言形态。
fn run_corpus(name: &str) -> Tally {
    let corpus = corpus(name);
    let default = corpus.get("system").and_then(Value::as_str).and_then(SystemId::parse);
    let mut tally = Tally { normal: 0, stopped: 0, rejected: 0 };
    for case in corpus["cases"].as_array().unwrap() {
        let label = case["name"].as_str().unwrap();
        let system = case_system(case, default);
        let term = case.get("term").and_then(Value::as_str).unwrap_or("");
        let expected_error = case.get("error").and_then(Value::as_str);
        match case["op"].as_str().unwrap() {
            "parse" => match engine().parse(Operand::new(system, term)) {
                Ok(report) => {
                    assert!(expected_error.is_none(), "`{label}` must be rejected");
                    assert_eq!(case["normalized"].as_str().unwrap(), report.normalized, "`{label}` normalized");
                    tally.normal += 1;
                }
                Err(error) => {
                    assert_eq!(expected_error.unwrap_or("unexpected error"), error.code.as_str(), "`{label}` error code");
                    tally.rejected += 1;
                }
            },
            "parseTree" => match engine().parse_tree(Operand::new(system, term)) {
                Ok(report) => {
                    assert!(expected_error.is_none(), "`{label}` must be rejected");
                    assert_eq!(case["normalized"].as_str().unwrap(), report.normalized, "`{label}` normalized");
                    tally.normal += 1;
                }
                Err(error) => {
                    assert_eq!(expected_error.unwrap_or("unexpected error"), error.code.as_str(), "`{label}` error code");
                    tally.rejected += 1;
                }
            },
            "fs" => {
                let index = case["index"].as_u64().unwrap();
                let budget = case.get("budget").and_then(Value::as_u64).unwrap_or(1_000_000);
                match engine().fs(system, term, index, budget) {
                    Ok(report) => {
                        assert!(expected_error.is_none(), "`{label}` must be rejected");
                        assert_eq!(
                            case.get("status").and_then(Value::as_str).unwrap_or("expanded"),
                            report.status,
                            "`{label}` status"
                        );
                        if let Some(code) = case.get("code").and_then(Value::as_str) {
                            assert_eq!(
                                code,
                                report.reason.expect("a stopped observation carries a reason").code,
                                "`{label}` reason"
                            );
                            tally.stopped += 1;
                        }
                        else {
                            assert_eq!(case["result"].as_str().unwrap(), report.result.unwrap(), "`{label}` result");
                            tally.normal += 1;
                        }
                    }
                    Err(error) => {
                        assert_eq!(expected_error.unwrap_or("unexpected error"), error.code.as_str(), "`{label}` error code");
                        tally.rejected += 1;
                    }
                }
            }
            "compare" => match engine().compare(Operand::new(system, term), case_operand(case, "right", default), None) {
                Ok(report) => {
                    assert!(expected_error.is_none(), "`{label}` must be rejected");
                    assert_eq!(
                        case.get("status").and_then(Value::as_str).unwrap_or("decided"),
                        report.status,
                        "`{label}` status"
                    );
                    if let Some(code) = case.get("code").and_then(Value::as_str) {
                        assert_eq!(
                            code,
                            report.reason.expect("an undecided comparison carries a reason").code,
                            "`{label}` reason"
                        );
                        tally.stopped += 1;
                    }
                    else {
                        assert_eq!(case["relation"].as_str().unwrap(), report.relation.unwrap(), "`{label}` relation");
                        if let Some(bridge) = case.get("bridge") {
                            assert_eq!(
                                bridge.as_str().unwrap(),
                                report.bridge.expect("a bridged decision names the bridge").id,
                                "`{label}` bridge"
                            );
                        }
                        tally.normal += 1;
                    }
                }
                Err(error) => {
                    assert_eq!(expected_error.unwrap_or("unexpected error"), error.code.as_str(), "`{label}` error code");
                    tally.rejected += 1;
                }
            },
            "rank" => match engine().rank(Operand::new(system, term), None) {
                Ok(report) => {
                    assert!(expected_error.is_none(), "`{label}` must be rejected");
                    assert_eq!(
                        case.get("status").and_then(Value::as_str).unwrap_or("exact"),
                        report.status,
                        "`{label}` status"
                    );
                    if let Some(code) = case.get("code").and_then(Value::as_str) {
                        assert_eq!(code, report.reason.expect("an undecided rank carries a reason").code, "`{label}` reason");
                        tally.stopped += 1;
                    }
                    else {
                        assert_eq!(case["value"].as_str().unwrap(), report.value.unwrap(), "`{label}` value");
                        tally.normal += 1;
                    }
                }
                Err(error) => {
                    assert_eq!(expected_error.unwrap_or("unexpected error"), error.code.as_str(), "`{label}` error code");
                    tally.rejected += 1;
                }
            },
            "step" => {
                let copies = case.get("copies").and_then(Value::as_u64).unwrap_or(0);
                match engine().step(system, term, copies) {
                    Ok(report) => {
                        assert!(expected_error.is_none(), "`{label}` must be rejected");
                        assert_eq!(
                            case.get("status").and_then(Value::as_str).unwrap_or("stepped"),
                            report.status,
                            "`{label}` status"
                        );
                        if report.status == "finished" {
                            tally.stopped += 1;
                        }
                        else {
                            assert_eq!(case["result"].as_str().unwrap(), report.result.unwrap(), "`{label}` result");
                            tally.normal += 1;
                        }
                    }
                    Err(error) => {
                        assert_eq!(expected_error.unwrap_or("unexpected error"), error.code.as_str(), "`{label}` error code");
                        tally.rejected += 1;
                    }
                }
            }
            "convert" => {
                let to = SystemId::parse(case["to"].as_str().unwrap()).expect("corpus conversion target");
                let from =
                    if case.get("from").is_some() { case_operand(case, "from", default) } else { Operand::new(system, term) };
                let result = match case.get("require").and_then(Value::as_str) {
                    Some("image") => engine().convert_with(from, to, Preservation::Image),
                    _ => engine().convert(from, to),
                };
                match result {
                    Ok(report) => {
                        assert!(expected_error.is_none(), "`{label}` must be rejected");
                        assert_eq!("converted", report.status, "`{label}` status");
                        assert_eq!(case["result"].as_str().unwrap(), report.result.unwrap().normalized, "`{label}` result");
                        assert_eq!(case["relation"].as_str().unwrap(), report.relation.unwrap(), "`{label}` relation");
                        if let Some(bridge) = case.get("bridge") {
                            assert_eq!(
                                bridge.as_str().unwrap(),
                                report.bridge.expect("a conversion names the bridge").id,
                                "`{label}` bridge"
                            );
                        }
                        tally.normal += 1;
                    }
                    Err(error) => {
                        assert_eq!(expected_error.unwrap_or("unexpected error"), error.code.as_str(), "`{label}` error code");
                        tally.rejected += 1;
                    }
                }
            }
            "growth" => {
                let hierarchy = Hierarchy::parse(case["hierarchy"].as_str().unwrap()).expect("corpus hierarchy");
                let basis = case.get("basis").map(|value| Basis::parse(value.as_str().unwrap()).expect("corpus basis"));
                let result = engine().growth_bounded(
                    Operand::new(system, term),
                    hierarchy,
                    case["index"].as_u64().unwrap(),
                    case.get("budget").and_then(Value::as_u64).unwrap_or(100_000),
                    basis,
                    None,
                );
                match result {
                    Ok(report) => {
                        assert!(expected_error.is_none(), "`{label}` must be rejected");
                        assert_eq!(
                            case.get("status").and_then(Value::as_str).unwrap_or("evaluated"),
                            report.status,
                            "`{label}` status"
                        );
                        if let Some(code) = case.get("code").and_then(Value::as_str) {
                            assert_eq!(
                                code,
                                report.reason.expect("a stopped growth carries a reason").code,
                                "`{label}` reason"
                            );
                            tally.stopped += 1;
                        }
                        else {
                            assert_eq!(case["value"].as_str().unwrap(), report.value.unwrap(), "`{label}` value");
                            tally.normal += 1;
                        }
                        if let Some(selected) = case.get("selectedBasis") {
                            assert_eq!(selected.as_str().unwrap(), report.basis, "`{label}` basis");
                        }
                    }
                    Err(error) => {
                        assert_eq!(expected_error.unwrap_or("unexpected error"), error.code.as_str(), "`{label}` error code");
                        tally.rejected += 1;
                    }
                }
            }
            "resume" => {
                assert!(expected_error.is_none(), "`{label}` must not fail");
                let hierarchy = Hierarchy::parse(case["hierarchy"].as_str().unwrap()).expect("corpus hierarchy");
                let budget = case.get("budget").and_then(Value::as_u64).unwrap_or(100_000);
                let index = case["index"].as_u64().unwrap();
                let splits = case["splits"].as_array().unwrap();
                // 与宿主一致：帧数 0 表示不额外限制。
                let frames = |value: &Value| match value.as_u64().unwrap() {
                    0 => None,
                    count => Some(count as usize),
                };
                let mut report = engine()
                    .growth_bounded(Operand::new(system, term), hierarchy, index, budget, None, frames(&splits[0]))
                    .unwrap_or_else(|error| panic!("`{label}` first split failed: {error}"));
                for split in &splits[1..] {
                    let state = report.state.clone().expect("a running report carries a resume state");
                    report = engine()
                        .growth_resume(state, budget, frames(split))
                        .unwrap_or_else(|error| panic!("`{label}` resume failed: {error}"));
                }
                assert_eq!(case["status"].as_str().unwrap(), report.status, "`{label}` status");
                assert_eq!(case["value"].as_str().unwrap(), report.value.as_deref().unwrap(), "`{label}` value");
                let one_shot = engine()
                    .growth_bounded(Operand::new(system, term), hierarchy, index, budget, None, None)
                    .unwrap_or_else(|error| panic!("`{label}` one-shot failed: {error}"));
                assert_eq!(one_shot.status, report.status, "`{label}` split chain must match the one-shot status");
                assert_eq!(one_shot.value, report.value, "`{label}` split chain must match the one-shot value");
                tally.normal += 1;
            }
            other => panic!("`{name}` has an unknown corpus op `{other}`"),
        }
    }
    tally
}

/// 每个体系语料都必须给出正常、边界与拒绝三类用例。
fn assert_coverage(name: &str) {
    let tally = run_corpus(name);
    assert!(tally.normal >= 1, "`{name}` must freeze at least one normal case");
    assert!(tally.stopped >= 1, "`{name}` must freeze at least one boundary or stopped case");
    assert!(tally.rejected >= 1, "`{name}` must freeze at least one rejection");
}

#[test]
fn every_veblen_case_matches_the_shared_corpus() {
    assert_coverage("veblen");
}

#[test]
fn every_bocf_case_matches_the_shared_corpus() {
    assert_coverage("bocf");
}

#[test]
fn every_mocf_case_matches_the_shared_corpus() {
    assert_coverage("mocf");
}

#[test]
fn every_hydra_case_matches_the_shared_corpus() {
    assert_coverage("hydra");
}

#[test]
fn every_goodstein_case_matches_the_shared_corpus() {
    assert_coverage("goodstein");
}

#[test]
fn every_pss_case_matches_the_shared_corpus() {
    assert_coverage("pss");
}

#[test]
fn every_prss_case_matches_the_shared_corpus() {
    assert_coverage("prss");
}

#[test]
fn every_one_y_case_matches_the_shared_corpus() {
    assert_coverage("1y");
}

#[test]
fn every_omega_y_case_matches_the_shared_corpus() {
    assert_coverage("wy");
}

#[test]
fn every_growth_case_matches_the_shared_corpus() {
    assert_coverage("growth");
}
