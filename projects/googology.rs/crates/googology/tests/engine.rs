use googology::{
    engine::{Engine, Operand},
    growth::Hierarchy,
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
fn same_system_comparison_keeps_the_three_kinds_separate() {
    let report = engine().compare(operand("nat", "5"), operand("nat", "100"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.kind, "finite-size");
    assert_eq!(report.relation, Some("lt"));

    let report = engine().compare(operand("cnf", "ω^2"), operand("cnf", "ω·3 + 50"), None).unwrap();
    assert_eq!(report.kind, "ordinal-order");
    assert_eq!(report.relation, Some("gt"));

    let report = engine().compare(operand("bms", "(0)(1)"), operand("bms", "(0)(1)(1)"), None).unwrap();
    assert_eq!(report.kind, "ordinal-order");
    assert_eq!(report.relation, Some("lt"));
}

#[test]
fn cross_system_comparison_requires_and_records_a_bridge() {
    let report = engine().compare(operand("nat", "5"), operand("cnf", "ω"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("lt"));
    assert_eq!(report.compared_in.as_deref(), Some("cnf"));
    assert_eq!(report.converted_left.as_deref(), Some("5"));
    assert!(report.bridge.as_ref().unwrap().id.contains("nat-to-cnf"));

    let report = engine().compare(operand("cnf", "ω"), operand("nat", "5"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("gt"));
    assert_eq!(report.converted_right.as_deref(), Some("5"));

    let report = engine().compare(operand("cnf", "ω^2"), operand("veblen", "φ(0,3)"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("lt"));
    assert_eq!(report.compared_in.as_deref(), Some("veblen"));
    assert!(report.bridge.as_ref().unwrap().id.contains("cnf-to-veblen"));
}

#[test]
fn terms_outside_a_bridge_domain_are_undecided_instead_of_guessed() {
    let report = engine().compare(operand("bocf", "ψ_0(Ω + 1)"), operand("veblen", "φ(ω,0)"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.relation, None);
    assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain");

    let report = engine().compare(operand("veblen", "φ(2,ω)"), operand("bocf", "ψ_0(Ω + 1)"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain");
}

#[test]
fn canonical_primitive_sequences_compare_with_every_ordinal_system() {
    let report = engine().compare(operand("bms", "(0)(1)"), operand("cnf", "ω"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.compared_in.as_deref(), Some("cnf"));
    assert_eq!(report.converted_left.as_deref(), Some("ω"));

    let report = engine().compare(operand("bms", "(0)(1)(2)"), operand("veblen", "φ(1,0)"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("lt"));
    assert_eq!(report.compared_in.as_deref(), Some("veblen"));

    let report = engine().compare(operand("bocf", "ψ_0(Ω)"), operand("bms", "(0)(1)(1)"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("gt"));
    assert_eq!(report.compared_in.as_deref(), Some("bocf"));

    let report = engine().compare(operand("cnf", "ω^ω"), operand("bms", "(0)(1)(2)"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.compared_in.as_deref(), Some("bms"));
}

#[test]
fn zero_row_matrices_rank_and_compare_as_finite_ordinals() {
    let report = engine().rank(operand("bms", "()()()"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "exact");
    assert_eq!(report.value.as_deref(), Some("3"));
    assert!(report.rules.iter().any(|rule| rule.id == "bms/ordinal-value@1"));

    let report = engine().compare(operand("nat", "3"), operand("bms", "()()()"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.compared_in.as_deref(), Some("bms"));

    let report = engine().compare(operand("bms", "()()"), operand("cnf", "ω"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("lt"));
    assert_eq!(report.compared_in.as_deref(), Some("cnf"));
}

#[test]
fn comparison_kind_mismatches_are_explicit() {
    let error = engine().compare(operand("cnf", "ω"), operand("cnf", "ω + 1"), Some(ComparisonKind::FiniteSize)).unwrap_err();
    assert_eq!(error.code, ErrorCode::CompareKindNotSupported);

    let report = engine().compare(operand("cnf", "ω"), operand("cnf", "ω + 1"), Some(ComparisonKind::GrowthStrength)).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "rule/unavailable");
}

#[test]
fn rank_reports_exact_values_or_refuses() {
    let report = engine().rank(operand("cnf", "ω^2 + 1"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "exact");
    assert_eq!(report.value.as_deref(), Some("ω^2 + 1"));

    let report = engine().rank(operand("bms", "(0)(1)"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "exact");
    assert_eq!(report.value.as_deref(), Some("ω"));
    assert!(report.rules.iter().any(|rule| rule.id == "bms/ordinal-value@2"));

    let error = engine().rank(operand("bms", "(0)(0)(1)"), Some(ComparisonKind::OrdinalOrder)).unwrap_err();
    assert_eq!(error.code, ErrorCode::BmsOutOfDomain);

    let report = engine().rank(operand("nat", "42"), Some(ComparisonKind::GrowthStrength)).unwrap();
    assert_eq!(report.status, "undecided");
}

#[test]
fn fundamental_sequences_have_independent_expectations() {
    let report = engine().fs(SystemId::Cnf, "ω^2", 2, 100).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("ω·3"));

    let report = engine().fs(SystemId::Bms, "(0)(1)(2)", 2, 100).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("(0)(1)(1)(1)"));

    let report = engine().fs(SystemId::Cnf, "ω^2 + 1", 0, 100).unwrap();
    assert_eq!(report.status, "not-applicable");
    assert_eq!(report.reason.unwrap().code, "rule/not-applicable");
}

#[test]
fn veblen_terms_parse_compare_expand_and_rank() {
    let report = engine().parse(operand("veblen", "φ(0,φ(1,0))")).unwrap();
    assert_eq!(report.normalized, "φ_1(0)");

    let report = engine().compare(operand("veblen", "ω"), operand("veblen", "φ(1,0)"), None).unwrap();
    assert_eq!(report.relation, Some("lt"));

    let report = engine().fs(SystemId::Veblen, "φ(1,0)", 1, 100).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("φ_0(1)"));

    let report = engine().rank(operand("veblen", "φ(1,0)"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "exact");
    assert_eq!(report.value.as_deref(), Some("φ_1(0)"));
}

#[test]
fn buchholz_terms_parse_compare_expand_and_rank() {
    let report = engine().parse(operand("bocf", "psi_0(psi_1(0))")).unwrap();
    assert_eq!(report.system, "bocf");
    assert_eq!(report.normalized, "ψ_0(ψ_1(0))");

    let epsilon_zero = operand("bocf", "ψ_0(ψ_1(0))");
    let next = operand("bocf", "ψ_0(ψ_1(0)+1)");
    assert_eq!(engine().compare(epsilon_zero.clone(), next, None).unwrap().relation, Some("lt"));
    assert_eq!(engine().compare(epsilon_zero.clone(), operand("bocf", "ψ_1(0)"), None).unwrap().relation, Some("lt"));

    let report = engine().rank(epsilon_zero, Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "exact");
    assert_eq!(report.value.as_deref(), Some("ψ_0(ψ_1(0))"));

    let report = engine().fs(SystemId::Bocf, "ψ_0(2)", 2, 100).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("ψ_0(1) + ψ_0(1)"));

    let report = engine().fs(SystemId::Bocf, "ψ_0(ψ_1(0))", 0, 100).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("ψ_0(1)"));

    let report = engine().fs(SystemId::Bocf, "ψ_1(0)", 0, 100).unwrap();
    assert_eq!(report.status, "not-applicable");
    assert_eq!(report.reason.unwrap().code, "rule/not-applicable");

    let error = engine().parse(operand("bocf", "ψ_0(ψ_0(ψ_1(0)))")).unwrap_err();
    assert_eq!(error.code, ErrorCode::BocfNonStandard);

    let report = engine().convert(operand("cnf", "ω^2"), SystemId::Bocf).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "ψ_0(2)");

    let report = engine().compare(operand("cnf", "ω^2"), operand("bocf", "ψ_0(2)"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.bridge.unwrap().id, "cnf-to-bocf");

    let error = engine().convert(operand("bocf", "ψ_0(ψ_1(0))"), SystemId::Cnf).unwrap_err();
    assert_eq!(error.code, ErrorCode::BridgeOutOfDomain);

    let report = engine().compare(operand("bocf", "ψ_0(ψ_1(0))"), operand("veblen", "φ(1,0)"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.bridge.unwrap().id, "bocf-to-veblen");

    let report = engine().compare(operand("bocf", "ψ_0(ψ_1(0)+1)"), operand("veblen", "φ(ω,0)"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain");
}

#[test]
fn madore_terms_parse_compare_and_rank() {
    let report = engine().parse(operand("mocf", "ψ(Ω+1)")).unwrap();
    assert_eq!(report.system, "mocf");
    assert_eq!(report.normalized, "ψ(Ω + 1)");

    let left = operand("mocf", "ψ(Ω)");
    let right = operand("mocf", "ψ(Ω+1)");
    assert_eq!(engine().compare(left.clone(), right, None).unwrap().relation, Some("lt"));
    assert_eq!(engine().compare(operand("mocf", "Ω^2"), operand("mocf", "Ω"), None).unwrap().relation, Some("gt"));

    let report = engine().rank(left, Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "exact");
    assert_eq!(report.value.as_deref(), Some("ψ(Ω)"));

    let report = engine().fs(SystemId::Mocf, "ψ(Ω)", 2, 100).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("ψ(ψ(1))"));

    let report = engine().fs(SystemId::Mocf, "Ω^2", 2, 100).unwrap();
    assert_eq!(report.status, "not-applicable");
    assert_eq!(report.reason.unwrap().code, "rule/not-applicable");

    let error = engine().parse(operand("mocf", "ψ(ψ(Ω))")).unwrap_err();
    assert_eq!(error.code, ErrorCode::MocfNonStandard);

    let report = engine().compare(operand("mocf", "ω + 1"), operand("cnf", "ω + 1"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.bridge.unwrap().id, "mocf-to-cnf");

    let report = engine().compare(operand("mocf", "ψ(0)"), operand("bocf", "ψ_0(ψ_1(0))"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.compared_in.as_deref(), Some("bocf"));
    assert_eq!(report.bridges.len(), 2);
}

#[test]
fn bridge_paths_compose_for_cross_system_comparison() {
    let report = engine().compare(operand("nat", "3"), operand("bocf", "3"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.compared_in.as_deref(), Some("bocf"));
    assert_eq!(report.bridges.len(), 2);
    assert!(report.bridge.is_none());

    let report = engine().compare(operand("veblen", "φ(0,1)"), operand("bocf", "ψ_0(1)"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.bridges.len(), 1);
    assert_eq!(report.bridge.unwrap().id, "veblen-to-bocf");

    let report = engine().convert(operand("nat", "5"), SystemId::Bocf).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "5");
    assert_eq!(report.bridges.len(), 2);

    let report = engine().convert(operand("veblen", "φ(0,1)"), SystemId::Bocf).unwrap();
    assert_eq!(report.result.unwrap().normalized, "ψ_0(1)");
}

#[test]
fn hydra_terms_parse_compare_expand_rank_and_convert() {
    let report = engine().parse(operand("hydra", "(()(()))")).unwrap();
    assert_eq!(report.system, "hydra");
    assert_eq!(report.normalized, "((()))");

    let report = engine().rank(operand("hydra", "(((())))"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "exact");
    assert_eq!(report.value.as_deref(), Some("ω^ω"));

    assert_eq!(engine().compare(operand("hydra", "((()))"), operand("hydra", "((()()))"), None).unwrap().relation, Some("lt"));

    let report = engine().fs(SystemId::Hydra, "((()))", 2, 100).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("(()()())"));

    let report = engine().fs(SystemId::Hydra, "(())", 0, 100).unwrap();
    assert_eq!(report.status, "not-applicable");

    let report = engine().convert(operand("cnf", "ω^ω + ω"), SystemId::Hydra).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "(((()))(()))");

    let report = engine().compare(operand("hydra", "(((())))"), operand("cnf", "ω^ω"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
}

#[test]
fn goodstein_terms_parse_rank_step_and_convert() {
    let report = engine().parse(operand("goodstein", "g[2](ω^ω + ω + 1)")).unwrap();
    assert_eq!(report.system, "goodstein");
    assert_eq!(report.normalized, "g[2](ω^ω + ω + 1)");

    let report = engine().rank(operand("goodstein", "g[3](ω + 1)"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "exact");
    assert_eq!(report.value.as_deref(), Some("ω + 1"));

    assert_eq!(
        engine().compare(operand("goodstein", "g[2](ω + 1)"), operand("goodstein", "g[3](ω)"), None).unwrap().relation,
        Some("gt")
    );
    let report = engine().compare(operand("goodstein", "g[3](ω)"), operand("cnf", "ω"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("eq"));
    assert_eq!(report.bridge.unwrap().id, "goodstein-to-cnf");

    let report = engine().step(SystemId::Goodstein, "g[2](ω + 1)", 1).unwrap();
    assert_eq!(report.status, "stepped");
    assert_eq!(report.result.as_deref(), Some("g[3](ω)"));
    assert_eq!(report.ordinal_before.as_deref(), Some("ω + 1"));
    assert_eq!(report.ordinal_after.as_deref(), Some("ω"));

    let report = engine().step(SystemId::Goodstein, "g[2](0)", 1).unwrap();
    assert_eq!(report.status, "finished");

    let report = engine().step(SystemId::Cnf, "ω", 1).unwrap();
    assert_eq!(report.status, "not-applicable");

    let report = engine().convert(operand("cnf", "ω + 1"), SystemId::Goodstein).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "g[2](ω + 1)");
}

#[test]
fn pss_translates_to_buchholz_on_the_supported_fragment() {
    let default = engine().convert(operand("pss", "(0,0)(1,0)"), SystemId::Bocf).unwrap();
    assert_eq!(default.status, "undecided");
    assert_eq!(default.reason.unwrap().code, "bridge/image-only");

    let report =
        engine().convert_with(operand("pss", "(0,0)(1,0)"), SystemId::Bocf, googology::bridge::Preservation::Image).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.relation, Some("image"));
    assert_eq!(report.result.unwrap().normalized, "ψ_0(1)");

    let report =
        engine().convert_with(operand("pss", "(0,0)(1,1)"), SystemId::Bocf, googology::bridge::Preservation::Image).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "ψ_0(ψ_1(0))");

    let report = engine().compare(operand("pss", "(0,0)(1,0)"), operand("cnf", "ω"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain");

    let error = engine()
        .convert_with(operand("pss", "(0,0)(1,0)(2,1)"), SystemId::Bocf, googology::bridge::Preservation::Image)
        .unwrap_err();
    assert_eq!(error.code, ErrorCode::BridgeOutOfDomain);
}

#[test]
fn pss_terms_parse_compare_expand_and_translate() {
    let report = engine().parse(operand("pss", "(0,0)(1,1)")).unwrap();
    assert_eq!(report.system, "pss");
    assert_eq!(report.normalized, "(0,0)(1,1)");

    let report = engine().compare(operand("pss", "(0,0)(1,0)"), operand("pss", "(0,0)(1,1)"), None).unwrap();
    assert_eq!(report.relation, Some("lt"));

    let report = engine().fs(SystemId::Pss, "(0,0)(1,1)", 2, 100).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("(0,0)(1,0)(2,0)"));

    let report = engine().fs(SystemId::Pss, "(0,0)", 0, 100).unwrap();
    assert_eq!(report.status, "not-applicable");

    let report = engine().rank(operand("pss", "(0,0)(1,1)"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "rule/unavailable");

    let report = engine().compare(operand("pss", "(0,0)(1,0)"), operand("cnf", "ω"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain");

    let report = engine().compare(operand("pss", "(0,0)(1,1)"), operand("bocf", "ψ_0(ψ_1(0))"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain");

    let report = engine().compare(operand("pss", "(0,0)(1,1)"), operand("cnf", "ω^ω"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain");
}

#[test]
fn zero_y_words_expand_compare_and_stay_without_a_rank() {
    let report = engine().parse(operand("0-y", "1, 3, 5")).unwrap();
    assert_eq!(report.system, "0-y");
    assert_eq!(report.version, "1");
    assert_eq!(report.normalized, "1,3,5");

    let error = engine().parse(operand("0-y", "2,3")).unwrap_err();
    assert_eq!(error.code, ErrorCode::ZeroYOutOfDomain);
    assert_eq!(error.diagnostic.unwrap().params["reason"]["leading-one"]["found"], 2);

    let report = engine().fs(SystemId::ZeroY, "1,3", 2, 100).unwrap();
    assert_eq!(report.status, "expanded");
    assert_eq!(report.result.as_deref(), Some("1,2,3"));
    assert_eq!(report.index, 2);

    let report = engine().fs(SystemId::ZeroY, "1,3,5", 2, 100).unwrap();
    assert_eq!(report.result.as_deref(), Some("1,3,4,6,7,9"));

    let report = engine().fs(SystemId::ZeroY, "0", 0, 100).unwrap();
    assert_eq!(report.status, "not-applicable");

    let report = engine().fs(SystemId::ZeroY, "1,3,5", 100, 3).unwrap();
    assert_eq!(report.status, "budget-exhausted");

    let sample = engine().sample(SystemId::ZeroY, "1,3", &[0, 1, 2], 100).unwrap();
    assert_eq!(sample.status, "completed");
    assert_eq!(sample.advanced, 3);
    assert_eq!(sample.steps[0].to, "1");
    assert_eq!(sample.steps[1].to, "1,2");
    assert_eq!(sample.steps[2].to, "1,2,3");

    let report = engine().compare(operand("0-y", "1,2"), operand("0-y", "1,2,3"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.kind, "notation-order");
    assert_eq!(report.relation, Some("lt"));

    let error =
        engine().compare(operand("0-y", "1,2"), operand("0-y", "1,2,3"), Some(ComparisonKind::OrdinalOrder)).unwrap_err();
    assert_eq!(error.code, ErrorCode::CompareKindNotSupported);

    let report = engine().compare(operand("0-y", "1,3"), operand("cnf", "ω"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "bridge/unregistered");

    let report = engine().rank(operand("0-y", "1,3"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "rule/unavailable");

    let info = engine().systems().into_iter().find(|info| info.id == "0-y").unwrap();
    assert!(info.fundamental_sequence);
    assert_eq!(info.ordinal_value, "unavailable");
    assert_eq!(info.comparison_kinds, vec!["notation-order"]);
    assert!(info.operations.contains(&"fs"));
}

#[test]
fn growth_reasoning_keeps_full_u64_values() {
    // H_0(n) = n 是独立的见证：取值必须等于下标。
    for index in [9_007_199_254_740_991, 9_007_199_254_740_992, 9_007_199_254_740_993] {
        let written = index.to_string();
        let report = engine().growth_with(operand("cnf", "0"), Hierarchy::Hardy, index, 1000, None).unwrap();
        assert_eq!(report.index, index);
        assert_eq!(report.value.as_deref(), Some(written.as_str()));

        let wire = serde_json::to_value(&report).unwrap();
        assert_eq!(wire["index"], serde_json::json!(index));
        assert_eq!(wire["value"], serde_json::json!(written));
        let last = wire["reasoning"].as_array().unwrap().last().unwrap();
        assert_eq!(last["params"]["index"], serde_json::json!(written));
        assert_eq!(last["params"]["value"], serde_json::json!(written));
    }
}

#[test]
fn a_large_reduction_count_does_not_allocate_before_the_budget() {
    let report = engine().reduction(SystemId::Cnf, "ω", 0, 10_000_000, 0).unwrap();
    assert_eq!(report.status, "budget-exhausted");
    assert_eq!(report.advanced, 0);
    assert_eq!(report.offset, Some(0));
}

#[test]
fn hydra_chop_step_preserves_the_tree_and_decreases_the_rank() {
    let report = engine().step(SystemId::Hydra, "((()))", 2).unwrap();
    assert_eq!(report.status, "stepped");
    assert_eq!(report.normalized, "((()))");
    assert_eq!(report.result.as_deref(), Some("(()()())"));
    assert_eq!(report.ordinal_before.as_deref(), Some("ω"));
    assert_eq!(report.ordinal_after.as_deref(), Some("3"));

    let report = engine().step(SystemId::Hydra, "(()(()))", 1).unwrap();
    assert_eq!(report.normalized, "(()(()))");
    assert_eq!(report.ordinal_before.as_deref(), Some("ω"));

    let report = engine().step(SystemId::Hydra, "()", 1).unwrap();
    assert_eq!(report.status, "finished");
}

const SYSTEMS: [&str; 8] = ["nat", "cnf", "bms", "veblen", "bocf", "mocf", "hydra", "goodstein"];

/// 用每个系统自己的记法写出的有限序数 3。
fn finite_three(system: &str) -> &'static str {
    match system {
        "nat" | "cnf" | "veblen" | "bocf" | "mocf" => "3",
        "bms" => "()()()",
        "hydra" => "(()()())",
        "goodstein" => "g[4](3)",
        _ => unreachable!("unregistered system in the comparison matrix"),
    }
}

#[test]
fn every_ordered_system_pair_decides_a_shared_finite_value() {
    for left in SYSTEMS {
        for right in SYSTEMS {
            let report =
                engine().compare(operand(left, finite_three(left)), operand(right, finite_three(right)), None).unwrap();
            assert_eq!(report.status, "decided", "{left} versus {right}");
            assert_eq!(report.relation, Some("eq"), "{left} versus {right}");
            if left == right {
                assert!(report.bridge.is_none(), "a same-system comparison names no bridge");
            }
            else {
                assert!(!report.bridges.is_empty(), "{left} versus {right} must name its bridge path");
            }
        }
    }
}

#[test]
fn every_ordinal_system_pair_decides_a_shared_omega_power() {
    const OMEGA_POWER: [(&str, &str); 7] = [
        ("cnf", "ω^ω"),
        ("bms", "(0)(1)(2)"),
        ("veblen", "φ(0,ω)"),
        ("bocf", "ψ_0(ω)"),
        ("mocf", "ω^ω"),
        ("hydra", "(((())))"),
        ("goodstein", "g[2](ω^ω)"),
    ];
    for (left, left_term) in OMEGA_POWER {
        for (right, right_term) in OMEGA_POWER {
            let report = engine().compare(operand(left, left_term), operand(right, right_term), None).unwrap();
            assert_eq!(report.status, "decided", "{left} versus {right}");
            assert_eq!(report.relation, Some("eq"), "{left} versus {right}");
            if left != right {
                assert!(!report.bridges.is_empty(), "{left} versus {right} must name its bridge path");
            }
        }
    }
}

#[test]
fn growth_strength_is_undecided_across_every_system_pair() {
    for left in SYSTEMS {
        for right in SYSTEMS {
            let report = engine()
                .compare(
                    operand(left, finite_three(left)),
                    operand(right, finite_three(right)),
                    Some(ComparisonKind::GrowthStrength),
                )
                .unwrap();
            assert_eq!(report.status, "undecided", "{left} versus {right}");
            assert_eq!(report.reason.unwrap().code, "rule/unavailable", "{left} versus {right}");
        }
    }
}

#[test]
fn ordinal_system_pairs_report_out_of_domain_on_unbridged_fragments() {
    let pairs = [
        (("bocf", "ψ_0(Ω + 1)"), ("veblen", "φ(ω,0)")),
        (("mocf", "ψ(Ω+1)"), ("veblen", "φ(2,ω)")),
        (("mocf", "Ω"), ("veblen", "φ(2,ω)")),
    ];
    for ((left_system, left_term), (right_system, right_term)) in pairs {
        let report = engine().compare(operand(left_system, left_term), operand(right_system, right_term), None).unwrap();
        assert_eq!(report.status, "undecided", "{left_system} versus {right_system}");
        assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain", "{left_system} versus {right_system}");
    }
}

#[test]
fn budget_exhaustion_is_a_separate_outcome() {
    let report = engine().fs(SystemId::Cnf, "ω^ω", 0, 0).unwrap();
    assert_eq!(report.status, "budget-exhausted");
    assert_eq!(report.reason.unwrap().code, "budget/exhausted");
}

#[test]
fn growth_evaluates_cnf_and_bridged_ordinals() {
    let report = engine().growth(operand("cnf", "2"), Hierarchy::Fast, 2, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.hierarchy, "fgh");
    assert_eq!(report.ordinal.as_deref(), Some("2"));
    assert_eq!(report.value.as_deref(), Some("23"));
    assert!(report.rules.iter().any(|rule| rule.id == "fgh/definition@1"));

    let report = engine().growth(operand("nat", "1"), Hierarchy::Fast, 2, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.value.as_deref(), Some("5"));
    assert!(report.bridge.as_ref().unwrap().id.contains("nat-to-cnf"));

    let report = engine().growth(operand("bms", "(0)(1)"), Hierarchy::Fast, 1, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.ordinal.as_deref(), Some("ω"));
    assert_eq!(report.value.as_deref(), Some("7"));
    assert!(report.bridge.as_ref().unwrap().id.contains("bms-to-cnf"));

    let report = engine().growth(operand("hydra", "(())"), Hierarchy::Fast, 1, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.value.as_deref(), Some("3"));
}

#[test]
fn hardy_evaluates_the_same_cnf_values() {
    let report = engine().growth(operand("cnf", "ω"), Hierarchy::Hardy, 2, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.hierarchy, "hardy");
    assert_eq!(report.ordinal.as_deref(), Some("ω"));
    assert_eq!(report.value.as_deref(), Some("5"));
    assert!(report.rules.iter().any(|rule| rule.id == "hardy/definition@1"));

    let report = engine().growth(operand("bms", "(0)(1)"), Hierarchy::Hardy, 1, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.value.as_deref(), Some("3"));

    let report = engine().growth(operand("cnf", "3"), Hierarchy::Hardy, 1, 10_000).unwrap();
    assert_eq!(report.value.as_deref(), Some("4"));
}

#[test]
fn slow_evaluates_the_same_cnf_values() {
    let report = engine().growth(operand("cnf", "ω"), Hierarchy::Slow, 2, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.hierarchy, "sgh");
    assert_eq!(report.ordinal.as_deref(), Some("ω"));
    assert_eq!(report.value.as_deref(), Some("3"));
    assert!(report.rules.iter().any(|rule| rule.id == "sgh/definition@1"));

    let report = engine().growth(operand("bms", "(0)(1)"), Hierarchy::Slow, 1, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.value.as_deref(), Some("2"));
}

#[test]
fn growth_evaluates_buchholz_beyond_cnf_and_rejects_uncountable_limits() {
    let report = engine().growth(operand("bocf", "ψ_0(ψ_1(0))"), Hierarchy::Fast, 0, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.ordinal.as_deref(), Some("ψ_0(ψ_1(0))"));
    assert_eq!(report.value.as_deref(), Some("1"));
    assert!(report.bridges.is_empty());

    let report = engine().growth(operand("veblen", "φ(1,0)"), Hierarchy::Hardy, 0, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.ordinal.as_deref(), Some("ψ_0(ψ_1(0))"));
    assert_eq!(report.value.as_deref(), Some("0"));
    assert_eq!(report.bridges.len(), 1);

    let report = engine().growth(operand("mocf", "ψ(Ω)"), Hierarchy::Fast, 0, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.ordinal.as_deref(), Some("ψ(Ω)"));
    assert_eq!(report.value.as_deref(), Some("1"));
    assert!(report.bridges.is_empty());

    let report = engine().growth(operand("mocf", "Ω"), Hierarchy::Fast, 3, 10_000).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "growth/no-fundamental-sequence");

    let report = engine().growth(operand("bocf", "ψ_1(0)"), Hierarchy::Fast, 0, 10_000).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "growth/no-fundamental-sequence");
}

#[test]
fn veblen_and_madore_share_fixed_points_and_omega_power_collapses() {
    for (veblen_text, mocf_text) in [
        ("φ(1,0)", "ψ(0)"),
        ("φ(1,ω)", "ψ(ω)"),
        ("φ(1,ω+1)", "ψ(ω+1)"),
        ("φ(1,φ(0,ω))", "ψ(ω^ω)"),
        ("φ(2,0)", "ψ(Ω)"),
        ("φ(2,2)", "ψ(Ω+Ω+Ω)"),
        ("φ(3,0)", "ψ(Ω^2)"),
        ("φ(4,1)", "ψ(Ω^3+Ω^3)"),
    ] {
        let report = engine().compare(operand("veblen", veblen_text), operand("mocf", mocf_text), None).unwrap();
        assert_eq!(report.status, "decided", "{veblen_text} vs {mocf_text}: {report:?}");
        assert_eq!(report.relation, Some("eq"), "{veblen_text} vs {mocf_text}");
    }

    let report = engine().compare(operand("veblen", "φ(2,0)"), operand("mocf", "ψ(Ω^2)"), None).unwrap();
    assert_eq!(report.status, "decided");
    assert_eq!(report.relation, Some("lt"));

    let report = engine().convert(operand("mocf", "Ω"), SystemId::Veblen).unwrap_err();
    assert_eq!(report.code, ErrorCode::BridgeOutOfDomain);
}

#[test]
fn growth_evaluates_veblen_without_a_cnf_image() {
    let report = engine().growth(operand("veblen", "φ(2,0)"), Hierarchy::Fast, 0, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.ordinal.as_deref(), Some("ψ_0(ψ_1(ψ_1(0)))"));
    assert_eq!(report.value.as_deref(), Some("1"));
    assert_eq!(report.bridges.len(), 1);
}

#[test]
fn growth_evaluates_veblen_directly_when_all_bridges_reject_the_term() {
    // Veblen 到 Buchholz 的桥只接受有限下标。因此一个超限
    // 下标会走 Veblen 直接后端。
    let report = engine().growth(operand("veblen", "φ(ω,0)"), Hierarchy::Fast, 0, 10_000).unwrap();
    assert_eq!(report.status, "evaluated");
    assert_eq!(report.ordinal.as_deref(), Some("φ_φ_0(1)(0)"));
    assert_eq!(report.value.as_deref(), Some("1"));
    assert!(report.bridges.is_empty());
}

#[test]
fn growth_reports_unregistered_bridges_budgets_and_overflow() {
    let report = engine().growth(operand("pss", "(0,0)(1,0)"), Hierarchy::Fast, 0, 10_000).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain");

    let report = engine().growth(operand("pss", "(0,0)(1,1)"), Hierarchy::Fast, 0, 10_000).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "bridge/out-of-domain");

    let report = engine().growth(operand("cnf", "ω"), Hierarchy::Fast, 5, 2).unwrap();
    assert_eq!(report.status, "budget-exhausted");
    assert_eq!(report.reason.unwrap().code, "budget/exhausted");

    let report = engine().growth(operand("cnf", "0"), Hierarchy::Fast, u64::MAX, 100).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "growth/value-overflow");

    let report = engine().growth(operand("cnf", "1"), Hierarchy::Hardy, u64::MAX, 100).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.reason.unwrap().code, "growth/value-overflow");
}

#[test]
fn conversions_are_registered_or_rejected() {
    let report = engine().convert(operand("nat", "42"), SystemId::Cnf).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "42");

    let error = engine().convert(operand("cnf", "ω"), SystemId::Nat).unwrap_err();
    assert_eq!(error.code, ErrorCode::BridgeOutOfDomain);

    let report = engine().convert(operand("bms", "(0)(1)(2)"), SystemId::Cnf).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "ω^ω");

    let report = engine().convert(operand("cnf", "ω^ω + 1"), SystemId::Bms).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "(0)(1)(2)(0)");

    let error = engine().convert(operand("bms", "(0)(0)(1)"), SystemId::Cnf).unwrap_err();
    assert_eq!(error.code, ErrorCode::BmsOutOfDomain);

    let report = engine().convert(operand("bms", "()()()"), SystemId::Nat).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "3");

    let report = engine().convert(operand("cnf", "ω + 1"), SystemId::Cnf).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.result.unwrap().normalized, "ω + 1");
}

#[test]
fn rank_defaults_to_the_ordinal_reading() {
    let report = engine().rank(operand("pss", "(0,0)(1,1)"), None).unwrap();
    assert_eq!(report.status, "undecided");
    assert_eq!(report.kind, "ordinal-order");
    assert_eq!(report.reason.unwrap().code, "rule/unavailable");

    let report = engine().rank(operand("nat", "7"), None).unwrap();
    assert_eq!(report.status, "exact");
    assert_eq!(report.kind, "ordinal-order");
    assert_eq!(report.value.as_deref(), Some("7"));

    let report = engine().rank(operand("pss", "(0,0)(1,1)"), Some(ComparisonKind::NotationOrder)).unwrap_err();
    assert_eq!(report.code, ErrorCode::CompareKindNotSupported);
}

#[test]
fn conversion_records_every_edge_input_and_output() {
    let report = engine().convert(operand("bms", "(0)(1)(2)"), SystemId::Veblen).unwrap();
    assert_eq!(report.status, "converted");
    assert_eq!(report.relation, Some("ordinal"));
    assert_eq!(report.steps.len(), 2);
    assert_eq!(report.steps[0].bridge.id, "bms-to-cnf");
    assert_eq!(report.steps[0].input, "(0)(1)(2)");
    assert_eq!(report.steps[0].output, "ω^ω");
    assert_eq!(report.steps[1].bridge.id, "cnf-to-veblen");
    assert_eq!(report.steps[1].input, "ω^ω");
    assert_eq!(report.steps[1].output, report.result.as_ref().unwrap().normalized);
    assert_ne!(report.steps[0].output, report.steps[1].output);
}

#[test]
fn capabilities_match_the_implemented_conversions() {
    let systems = engine().systems();
    for id in ["bocf", "mocf"] {
        let info = systems.iter().find(|info| info.id == id).unwrap();
        assert!(info.operations.contains(&"conv"), "`{id}` must declare its registered conversions");
    }
    let image = engine().bridges().iter().find(|bridge| bridge.id == "pss-to-bocf").unwrap();
    assert_eq!(googology::bridge::preservation(image.id), Some(googology::bridge::Preservation::Image));
    assert_eq!(image.reference().relation, "image");
    let ordinal = engine().bridges().iter().find(|bridge| bridge.id == "bms-to-cnf").unwrap();
    assert_eq!(ordinal.reference().relation, "ordinal");
}

#[test]
fn observation_indices_cross_the_wire_as_exact_integers() {
    let report = engine().fs(SystemId::Cnf, "ω", 9_007_199_254_740_993, 100).unwrap();
    let wire = serde_json::to_value(&report).unwrap();
    assert_eq!(wire["index"], serde_json::json!(9_007_199_254_740_993u64));
    assert!(
        wire["reasoning"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|step| step["params"].get("index").is_some())
            .all(|step| step["params"]["index"].is_string())
    );
}

#[test]
fn the_driver_samples_and_runs_the_omega_squared_example() {
    let sample = engine().sample(SystemId::Cnf, "ω^2", &[0, 1, 2], 1000).unwrap();
    assert_eq!(sample.status, "completed");
    assert_eq!(sample.advanced, 3);
    assert_eq!(sample.current, "ω^2");
    assert_eq!(sample.steps[0].to, "ω");
    assert_eq!(sample.steps[1].to, "ω·2");
    assert_eq!(sample.steps[2].to, "ω·3");

    let run = engine().run(SystemId::Cnf, "ω^2", &[0, 1, 2], 1000).unwrap();
    assert_eq!(run.status, "not-applicable");
    assert_eq!(run.advanced, 2);
    assert_eq!(run.current, "2");
    assert_eq!(run.offset, Some(2));
    assert_eq!(run.steps.len(), 2);

    let empty = engine().run(SystemId::Cnf, "ω^2", &[], 1000).unwrap();
    assert_eq!(empty.status, "completed");
    assert_eq!(empty.advanced, 0);
    assert_eq!(empty.current, "ω^2");
}

#[test]
fn the_driver_keeps_goodstein_bases_across_batches() {
    let first = engine().run_steps(SystemId::Goodstein, "g[2](ω)", 1, 1000).unwrap();
    assert_eq!(first.status, "completed");
    assert_eq!(first.current, "g[3](2)");

    let second = engine().run_steps(SystemId::Goodstein, "g[3](ω)", 1, 1000).unwrap();
    assert_eq!(second.current, "g[4](3)");

    let rest = engine().run_steps(SystemId::Goodstein, &first.current, 8, 1000).unwrap();
    assert_eq!(rest.status, "halted");
    assert_eq!(rest.advanced, 2);
    assert_eq!(rest.offset, Some(2));
    assert_eq!(rest.current, "g[5](0)");
}

#[test]
fn the_driver_chops_the_written_tree() {
    let report = engine().chop(SystemId::Hydra, "(()(()))", &[2], 1000).unwrap();
    assert_eq!(report.status, "completed");
    assert_eq!(report.advanced, 1);
    assert_eq!(report.current, "(()()()())");
    assert_eq!(report.steps[0].event.as_ref().unwrap()["copies"], serde_json::json!("2"));
}

#[test]
fn a_growth_evaluation_resumes_from_its_state() {
    let direct = engine().growth_with(operand("bocf", "ψ_0(1)"), Hierarchy::Hardy, 2, 10_000, None).unwrap();
    assert_eq!(direct.status, "evaluated");
    assert_eq!(direct.value.as_deref(), Some("5"));

    let first = engine().growth_bounded(operand("bocf", "ψ_0(1)"), Hierarchy::Hardy, 2, 10_000, None, Some(1)).unwrap();
    assert_eq!(first.status, "running");
    let mut state = first.state.expect("a running evaluation carries its state");
    let mut attempts = 0;
    let finished = loop {
        let report = engine().growth_resume(state, 10_000, Some(1)).unwrap();
        if report.status == "running" {
            state = report.state.expect("a running evaluation carries its state");
            attempts += 1;
            assert!(attempts < 10_000, "the resumable evaluation did not finish");
            continue;
        }
        break report;
    };
    assert_eq!(finished.status, "evaluated");
    assert_eq!(finished.value.as_deref(), Some("5"));

    let stopped = engine().growth_bounded(operand("bocf", "ψ_0(1)"), Hierarchy::Hardy, 2, 0, None, Some(1)).unwrap();
    assert_eq!(stopped.status, "budget-exhausted");
    assert!(stopped.state.is_some());
}

#[test]
fn prss_terms_convert_rank_compare_and_drive_growth_on_the_canonical_fragment() {
    let converted = engine().convert(operand("prss", "1,2,3"), SystemId::Cnf).unwrap();
    assert_eq!(converted.status, "converted");
    assert_eq!(converted.relation.as_deref(), Some("ordinal"));
    assert_eq!(converted.result.as_ref().unwrap().normalized, "ω^ω");
    assert_eq!(converted.bridge.as_ref().unwrap().id, "prss-to-cnf");

    let back = engine().convert(operand("cnf", "ω^ω + 1"), SystemId::Prss).unwrap();
    assert_eq!(back.status, "converted");
    assert_eq!(back.result.unwrap().normalized, "1,2,3,1");

    let veblen = engine().convert(operand("prss", "1,2,2"), SystemId::Veblen).unwrap();
    assert_eq!(veblen.status, "converted");
    assert_eq!(veblen.result.as_ref().unwrap().normalized, "φ_0(2)");
    assert_eq!(veblen.bridges.len(), 2);

    let rank = engine().rank(operand("prss", "1,2,3"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(rank.status, "exact");
    assert_eq!(rank.value.as_deref(), Some("ω^ω"));
    assert!(rank.reasoning.iter().any(|step| step.rule == "prss/ordinal-value@1"));

    let compared = engine().compare(operand("prss", "1,2,3"), operand("cnf", "ω^ω"), None).unwrap();
    assert_eq!(compared.status, "decided");
    assert_eq!(compared.relation, Some("eq"));
    assert_eq!(compared.compared_in.as_deref(), Some("cnf"));

    let via_reverse = engine().compare(operand("prss", "1,2,2"), operand("hydra", "(((())))"), None).unwrap();
    assert_eq!(via_reverse.status, "decided");
    assert_eq!(via_reverse.relation, Some("lt"));

    let growth = engine().growth(operand("prss", "1,2"), Hierarchy::Hardy, 2, 10_000).unwrap();
    assert_eq!(growth.status, "evaluated");
    assert_eq!(growth.value.as_deref(), Some("5"));
    assert!(growth.bridges.iter().any(|bridge| bridge.id == "prss-to-cnf"));
}

#[test]
fn prss_non_canonical_words_do_not_gain_ordinal_claims() {
    let error = engine().convert(operand("prss", "1,1,2"), SystemId::Cnf).unwrap_err();
    assert_eq!(error.code, ErrorCode::BridgeOutOfDomain);

    let compared = engine().compare(operand("prss", "1,1,2"), operand("cnf", "ω"), None).unwrap();
    assert_eq!(compared.status, "undecided");
    assert_eq!(compared.reason.unwrap().code, "bridge/out-of-domain");

    let rank = engine().rank(operand("prss", "1,1,2"), Some(ComparisonKind::OrdinalOrder)).unwrap();
    assert_eq!(rank.status, "undecided");
    assert_eq!(rank.reason.unwrap().code, "rule/unavailable");

    let growth = engine().growth(operand("prss", "1,1,2"), Hierarchy::Hardy, 2, 10_000).unwrap();
    assert_eq!(growth.status, "undecided");
}

#[test]
fn native_execution_never_requires_a_bridge() {
    for (system, term) in [("cnf", "ω^2"), ("bms", "(0)(1)(2)"), ("hydra", "((()))")] {
        let report = engine().run(SystemId::parse(system).unwrap(), term, &[0, 1], 100).unwrap();
        assert!(report.rules.iter().all(|rule| !rule.id.starts_with("bridge/")), "{system} named a bridge rule");
        assert!(!report.steps.is_empty(), "{system} produced no native steps");
    }
    let report = engine().run_steps(SystemId::Goodstein, "g[2](ω)", 1, 100).unwrap();
    assert!(report.rules.iter().all(|rule| !rule.id.starts_with("bridge/")));
}

#[test]
fn the_driver_shares_one_budget() {
    let report = engine().run(SystemId::Cnf, "ω^2", &[0, 1, 2], 0).unwrap();
    assert_eq!(report.status, "budget-exhausted");
    assert_eq!(report.advanced, 0);
    assert_eq!(report.offset, Some(0));
    assert_eq!(report.current, "ω^2");
}
