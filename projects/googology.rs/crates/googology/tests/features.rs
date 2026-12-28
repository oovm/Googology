//! 特性覆盖账本对拍。
//!
//! `documentation/features.json` 冻结了每个已发布体系的支持声明、代表性样例
//! 与域外拒绝。本测试把账本逐项对照实时注册表，并实际执行每个样例与每个拒
//! 绝，使账本无法与引擎行为脱节。

use googology::{
    bridge::Preservation,
    engine::{Engine, Operand},
    growth::{Basis, Hierarchy},
    types::system::SystemId,
};
use serde_json::Value;

fn ledger() -> Value {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../documentation/features.json");
    let raw = std::fs::read_to_string(path).expect("the feature ledger must exist at documentation/features.json");
    serde_json::from_str(&raw).expect("the feature ledger must be valid JSON")
}

fn engine() -> Engine {
    Engine
}

fn text(value: &Value, key: &str) -> String {
    value[key].as_str().unwrap_or_else(|| panic!("ledger entry missing `{key}`")).to_string()
}

fn system_id(value: &Value) -> SystemId {
    let raw = value
        .get("id")
        .or_else(|| value.get("system"))
        .and_then(Value::as_str)
        .unwrap_or_else(|| panic!("ledger entry needs an `id` or `system`"));
    SystemId::parse(raw).unwrap_or_else(|| panic!("unknown system id in the ledger: {raw}"))
}

fn string_set(values: &[Value]) -> Vec<String> {
    values.iter().map(|value| value.as_str().expect("ledger entry must be a string").to_string()).collect()
}

#[test]
fn ledger_registry_counts_match_the_live_registry() {
    let ledger = ledger();
    let registry = &ledger["registry"];
    let systems = engine().systems();
    assert_eq!(registry["systems"].as_u64().unwrap() as usize, systems.len(), "system count");
    assert_eq!(registry["rules"].as_u64().unwrap() as usize, engine().rules().len(), "rule count");
    assert_eq!(registry["bridges"].as_u64().unwrap() as usize, engine().bridges().len(), "bridge count");
    assert_eq!(
        registry["systems"].as_u64().unwrap() as usize,
        ledger["systems"].as_array().unwrap().len(),
        "ledger system rows"
    );
    assert_eq!(
        registry["bridges"].as_u64().unwrap() as usize,
        ledger["bridges"].as_array().unwrap().len(),
        "ledger bridge rows"
    );
}

#[test]
fn every_ledger_system_matches_the_live_capability_matrix() {
    let ledger = ledger();
    let registry = engine().systems();
    for row in ledger["systems"].as_array().unwrap() {
        let id = system_id(row);
        let info = registry
            .iter()
            .find(|info| info.id == id.as_str())
            .unwrap_or_else(|| panic!("`{}` is not registered", id.as_str()));
        assert_eq!(text(row, "version"), info.version, "{} version", id.as_str());
        assert_eq!(text(row, "domain"), info.domain, "{} domain", id.as_str());
        assert_eq!(text(row, "ordinalValue"), info.ordinal_value, "{} ordinal value", id.as_str());
        assert_eq!(string_set(row["comparisonKinds"].as_array().unwrap()), info.comparison_kinds, "{} kinds", id.as_str());
        assert_eq!(string_set(row["operations"].as_array().unwrap()), info.operations, "{} operations", id.as_str());
        let ledger_rules: Vec<String> =
            row["rules"].as_array().unwrap().iter().map(|rule| rule.as_str().unwrap().to_string()).collect();
        let registry_rules: Vec<String> = info.rules.iter().map(|rule| rule.id.clone()).collect();
        assert_eq!(ledger_rules, registry_rules, "{} rules", id.as_str());
    }
}

#[test]
fn every_ledger_bridge_matches_the_live_bridge_table() {
    let ledger = ledger();
    for row in ledger["bridges"].as_array().unwrap() {
        let id = text(row, "id");
        let meta =
            engine().bridges().iter().find(|bridge| bridge.id == id).unwrap_or_else(|| panic!("`{id}` is not registered"));
        assert_eq!(text(row, "version"), meta.version, "{id} version");
        assert_eq!(text(row, "from"), meta.from, "{id} source");
        assert_eq!(text(row, "to"), meta.to, "{id} target");
        let image = googology::bridge::preservation(&id) == Some(Preservation::Image);
        assert_eq!(text(row, "preservation") == "image", image, "{id} preservation classification");
    }
    let registered: Vec<&str> = engine().bridges().iter().map(|bridge| bridge.id).collect();
    for row in ledger["bridges"].as_array().unwrap() {
        assert!(registered.contains(&&text(row, "id")[..]), "ledger bridge missing from the registry");
    }
}

fn operand_for(row: &Value, term_key: &str, system: SystemId) -> Operand {
    let value = &row[term_key];
    if value.is_object() {
        return Operand::new(system_id(value), text(value, "term"));
    }
    Operand::new(system, value.as_str().unwrap_or_else(|| panic!("ledger entry `{term_key}` must be text or an object")))
}

#[test]
fn every_ledger_sample_executes_as_recorded() {
    let ledger = ledger();
    for row in ledger["systems"].as_array().unwrap() {
        let system = system_id(row);
        let label = system.as_str();
        for sample in row["samples"].as_array().unwrap() {
            match text(sample, "op").as_str() {
                "parse" => {
                    let report = engine()
                        .parse(Operand::new(system, text(sample, "term").as_str()))
                        .unwrap_or_else(|error| panic!("`{label}` parse sample failed: {error}"));
                    assert_eq!(text(sample, "normalized"), report.normalized, "`{label}` parse");
                }
                "parseTree" => {
                    let report = engine()
                        .parse_tree(Operand::new(system, text(sample, "term").as_str()))
                        .unwrap_or_else(|error| panic!("`{label}` parseTree sample failed: {error}"));
                    assert_eq!(text(sample, "normalized"), report.normalized, "`{label}` parseTree");
                }
                "compare" => {
                    let report = engine()
                        .compare(
                            Operand::new(system, text(sample, "term").as_str()),
                            operand_for(sample, "right", system),
                            None,
                        )
                        .unwrap_or_else(|error| panic!("`{label}` compare sample failed: {error}"));
                    assert_eq!(report.status, "decided", "`{label}` compare must decide the sample");
                    assert_eq!(text(sample, "relation"), report.relation.unwrap(), "`{label}` compare");
                }
                "rank" => {
                    let report = engine()
                        .rank(Operand::new(system, text(sample, "term").as_str()), None)
                        .unwrap_or_else(|error| panic!("`{label}` rank sample failed: {error}"));
                    assert_eq!(report.status, "exact", "`{label}` rank sample must be exact");
                    assert_eq!(text(sample, "value"), report.value.unwrap(), "`{label}` rank");
                }
                "fs" => {
                    let index = sample["index"].as_u64().expect("fs index must be a number");
                    let report = engine()
                        .fs(system, text(sample, "term").as_str(), index, 1_000_000)
                        .unwrap_or_else(|error| panic!("`{label}` fs sample failed: {error}"));
                    assert_eq!(report.status, "expanded", "`{label}` fs sample must expand");
                    assert_eq!(text(sample, "result"), report.result.unwrap(), "`{label}` fs");
                }
                "step" => {
                    let copies = sample.get("copies").map(|value| value.as_u64().unwrap()).unwrap_or(0);
                    let report = engine()
                        .step(system, text(sample, "term").as_str(), copies)
                        .unwrap_or_else(|error| panic!("`{label}` step sample failed: {error}"));
                    assert_eq!(
                        text(sample, "result"),
                        report.result.unwrap_or_else(|| report.status.to_string()),
                        "`{label}` step"
                    );
                }
                "convert" => {
                    let to = SystemId::parse(&text(sample, "to")).expect("ledger conversion target must be a system");
                    let report = match sample.get("preservation").map(|value| value.as_str().unwrap()) {
                        Some("image") => {
                            engine().convert_with(Operand::new(system, text(sample, "term").as_str()), to, Preservation::Image)
                        }
                        _ => engine().convert(Operand::new(system, text(sample, "term").as_str()), to),
                    }
                    .unwrap_or_else(|error| panic!("`{label}` convert sample failed: {error}"));
                    assert_eq!(report.status, "converted", "`{label}` convert sample must convert");
                    assert_eq!(text(sample, "result"), report.result.unwrap().normalized, "`{label}` convert");
                }
                other => panic!("`{label}` has an unknown ledger sample op `{other}`"),
            }
        }
    }
}

#[test]
fn every_ledger_rejection_reports_the_recorded_code() {
    let ledger = ledger();
    for row in ledger["systems"].as_array().unwrap() {
        let system = system_id(row);
        let label = system.as_str();
        for rejection in row["rejections"].as_array().unwrap() {
            let expected = text(rejection, "code");
            let term = text(rejection, "term");
            match text(rejection, "op").as_str() {
                "parse" => {
                    let error =
                        engine().parse(Operand::new(system, term.as_str())).expect_err("a recorded parse rejection must fail");
                    assert_eq!(expected, error.code.as_str(), "`{label}` parse rejection");
                }
                "rank" => {
                    let report = engine()
                        .rank(Operand::new(system, term.as_str()), None)
                        .unwrap_or_else(|error| panic!("`{label}` rank rejection must report a verdict: {error}"));
                    assert_eq!(report.status, "undecided", "`{label}` rank rejection must stay undecided");
                    assert_eq!(expected, report.reason.unwrap().code, "`{label}` rank rejection");
                }
                other => panic!("`{label}` has an unknown ledger rejection op `{other}`"),
            }
        }
        for entry in row.get("notApplicable").and_then(Value::as_array).map(Vec::as_slice).unwrap_or(&[]) {
            let report = engine()
                .fs(system, text(entry, "term").as_str(), entry["index"].as_u64().expect("index must be a number"), 1_000_000)
                .unwrap_or_else(|error| panic!("`{label}` not-applicable entry failed: {error}"));
            assert_eq!(report.status, "not-applicable", "`{label}` not-applicable entry");
            assert_eq!(text(entry, "code"), report.reason.unwrap().code, "`{label}` not-applicable reason");
        }
    }
}

#[test]
fn every_ledger_growth_sample_evaluates_as_recorded() {
    let ledger = ledger();
    let growth = &ledger["growth"];
    let registered: Vec<String> = engine().rules().iter().map(|rule| rule.id.to_string()).collect();
    for id in growth["rules"].as_array().unwrap() {
        assert!(registered.iter().any(|rule| rule == id.as_str().unwrap()), "growth rule `{}` missing from the registry", id);
    }
    for sample in growth["samples"].as_array().unwrap() {
        let hierarchy = Hierarchy::parse(&text(sample, "hierarchy")).expect("ledger hierarchy must be registered");
        let system = system_id(sample);
        let basis =
            sample.get("basis").map(|value| Basis::parse(value.as_str().unwrap()).expect("ledger basis must be registered"));
        let report = engine()
            .growth_with(
                Operand::new(system, text(sample, "term").as_str()),
                hierarchy,
                sample["index"].as_u64().unwrap(),
                100_000,
                basis,
            )
            .unwrap_or_else(|error| panic!("growth sample failed: {error}"));
        assert_eq!(report.status, "evaluated", "growth sample must evaluate");
        assert_eq!(text(sample, "value"), report.value.unwrap(), "growth sample value");
        if let Some(expected) = sample.get("selectedBasis") {
            assert_eq!(expected.as_str().unwrap(), report.basis, "growth sample basis selection");
        }
    }
}

#[test]
fn the_ledger_freezes_the_consumer_pin_of_the_build() {
    let ledger = ledger();
    let pin = &ledger["consumerPin"];
    let manifest = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../Cargo.toml")).unwrap();
    let rev = text(pin, "waeCargoRev");
    assert!(manifest.contains(&rev), "the Cargo workspace must pin the WAE revision recorded in the ledger");
    let package = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../package.json")).unwrap();
    let npm = text(pin, "waeNpm");
    assert!(package.contains(&format!("\"@wae/wae\": \"{npm}\"")), "the npm pin must match the ledger");
    let workflow =
        std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../.github/workflows/publish-npm.yml")).unwrap();
    assert!(
        workflow.contains("pnpm exec wae native build"),
        "the publish workflow must build through the workspace-frozen WAE tool, not an ad-hoc version"
    );
    assert!(
        !workflow.contains("@wae/wae@0.0.6"),
        "the publish workflow must not carry a WAE tool version older than the ledger pin"
    );
}

#[test]
fn every_ledger_corpus_pointer_resolves_to_a_frozen_corpus() {
    let ledger = ledger();
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../../");
    let mut corpora: Vec<String> = ledger["systems"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|row| row.get("corpus").and_then(Value::as_str))
        .map(str::to_string)
        .collect();
    if let Some(growth) = ledger["growth"].get("corpus").and_then(Value::as_str) {
        corpora.push(growth.to_string());
    }
    assert!(corpora.len() >= 9, "every expanded system must ship a corpus pointer");
    for pointer in &corpora {
        let corpus: Value = serde_json::from_str(
            &std::fs::read_to_string(format!("{root}{pointer}")).unwrap_or_else(|_| panic!("corpus `{pointer}` must exist")),
        )
        .unwrap_or_else(|_| panic!("corpus `{pointer}` must be valid JSON"));
        assert_eq!("googology-fixture/1", corpus["schema"].as_str().unwrap(), "`{pointer}` schema");
        assert!(!corpus["cases"].as_array().unwrap().is_empty(), "`{pointer}` carries cases");
    }
}

#[test]
fn comparison_kinds_stay_separate_in_the_ledger() {
    let ledger = ledger();
    let kinds: Vec<(String, Vec<String>)> = ledger["systems"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| (text(row, "id"), string_set(row["comparisonKinds"].as_array().unwrap())))
        .collect();
    assert_eq!(kinds.iter().find(|(id, _)| id == "pss").unwrap().1, vec!["notation-order".to_string()]);
    assert_eq!(kinds.iter().find(|(id, _)| id == "0-y").unwrap().1, vec!["notation-order".to_string()]);
    assert_eq!(kinds.iter().find(|(id, _)| id == "1-y").unwrap().1, vec!["notation-order".to_string()]);
    assert_eq!(kinds.iter().find(|(id, _)| id == "w-y").unwrap().1, vec!["notation-order".to_string()]);
    assert_eq!(kinds.iter().find(|(id, _)| id == "nat").unwrap().1, vec!["finite-size".to_string()]);
    for (id, kinds) in &kinds {
        if id == "nat" || id == "pss" || id == "prss" || id == "0-y" || id == "1-y" || id == "w-y" {
            continue;
        }
        assert_eq!(*kinds, vec!["ordinal-order".to_string()], "`{id}` must keep the ordinal kind");
    }
}
