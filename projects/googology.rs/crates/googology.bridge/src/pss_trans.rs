//! 将配对序列翻译为 Buchholz 项。
//!
//! `Trans` 与 `Mark` 遵循 p進大好きbot（2024）的
//! 《ペア数列の停止性》第 7.3 节。递归子句按原文实现，
//! 包括第 5.1–7.1 节的 `Pred`、`P`、`Adm` 与 `<Next` 结构。
//!
//! 第 7.3 节的第 5 条对未归约的项定义 `Trans(M) := Trans(Red(M))`。
//! 本模块带守卫地反复应用 `Red`，直至到达归约片段。
//! 原文声称 `Red` 幂等且其像落在 `RTPS` 中；
//! 在字面递归下，这两个断言在退化项上都不成立，
//! 因此非归约的不动点或超出守卫的连续运行
//! 会被报告为域外，而不是被近似。同样，
//! 结果必须是标准 Buchholz 项；归约后的像仍可能落在
//! `OT` 之外，而那种像在这里没有已注册的序数值。

use std::cmp::Ordering;

use googology_ordinal::bocf::{Bocf, Principal, Subscript};
use googology_rewrite::{
    pss::{Pss, le0},
    pss_reduce::red,
    pss_structure::{adm, admissible, is_monomial, is_zero_term, p_components, pred},
};
use googology_types::error::{ErrorCode, GogError};

use crate::BridgeError;

/// 将一个归约后的配对序列翻译为 Buchholz 项。
///
/// 结果会按 Buchholz 项层的标准形式条件进行检查，
/// 因为只有标准项才携带着比较引擎所使用的
/// 序数序。
pub fn trans(term: &Pss) -> std::result::Result<Bocf, BridgeError> {
    let result = trans_term(term)?;
    if !result.is_standard() {
        return Err(out_of_domain(
            term,
            "the Buchholz image is not a standard term; only the standard fragment has a registered ordinal value",
        ));
    }
    Ok(result)
}

fn trans_term(term: &Pss) -> std::result::Result<Bocf, BridgeError> {
    let reduced = reduced_form(term)?;
    let term = &reduced;
    let columns = &term.columns;
    let Some(&first) = columns.first()
    else {
        return Err(internal("a pair-sequence term must contain a column"));
    };
    let j1 = columns.len() - 1;
    if j1 == 0 {
        return Ok(if first == [0, 0] { zero() } else { d(first[1], zero()) });
    }
    if is_monomial(term) {
        let previous = pred(term);
        let t1 = trans_term(&previous)?;
        if t1.is_zero() {
            return Ok(d(0, d(columns[j1][1], zero())));
        }
        let (c2, c1) = monomial_replacement(term)?;
        return replace_on_spine(&t1, &c1, &c2);
    }

    let components = p_components(term)?;
    let last = components.last().ok_or_else(|| internal("the P decomposition is empty"))?;
    let j0 = columns.len() - last.columns.len();
    let prefix = Pss { columns: columns[..j0].to_vec() };
    let head = trans_term(&prefix)?;
    if is_zero_term(last) {
        return Ok(ordinal_add(&head, &d(0, zero())));
    }
    let tail = trans_term(last)?;
    Ok(ordinal_add(&head, &tail))
}

fn mark_term(term: &Pss, m: usize) -> std::result::Result<Bocf, BridgeError> {
    let reduced = reduced_form(term)?;
    let term = &reduced;
    let columns = &term.columns;
    let Some(&first) = columns.first()
    else {
        return Err(internal("a pair-sequence term must contain a column"));
    };
    let j1 = columns.len() - 1;
    if j1 == 0 {
        return Ok(if first == [0, 0] { zero() } else { d(first[1], zero()) });
    }
    if is_monomial(term) {
        if m == j1 {
            return Ok(d(columns[j1][1], zero()));
        }
        if m > j1 {
            return Err(internal("a Mark index must not exceed the last column"));
        }
        let previous = pred(term);
        let t1 = trans_term(&previous)?;
        if t1.is_zero() {
            return Ok(if m == 0 { d(0, d(columns[j1][1], zero())) } else { d(columns[j1][1], zero()) });
        }
        let (c2, c1) = monomial_replacement(term)?;
        let c0 = mark_term(&previous, m)?;
        // 脚注 43 记录了这个回退分支；它对这里接受的
        // 片段不可达，但原文明确给出了定义。
        return Ok(replace_on_spine(&c0, &c1, &c2).unwrap_or_else(|_| d(columns[j1][1], zero())));
    }

    let components = p_components(term)?;
    let last = components.last().ok_or_else(|| internal("the P decomposition is empty"))?;
    let j0 = columns.len() - last.columns.len();
    if is_zero_term(last) {
        return Ok(d(0, zero()));
    }
    if m < j0 {
        return Err(internal("a Mark index in a multi-term must lie in the last component"));
    }
    mark_term(last, m - j0)
}

/// 单项式子句所用的二元组 `(c2, c1)`，不含替换。
fn monomial_replacement(term: &Pss) -> std::result::Result<(Bocf, Bocf), BridgeError> {
    let columns = &term.columns;
    let j1 = columns.len() - 1;
    let j0 = (0..j1)
        .rev()
        .find(|&j| le0(columns, j, j1))
        .ok_or_else(|| internal("a monomial term has no row-0 ancestor at the last column"))?;
    let admissible = admissible(term, j0);
    let previous = pred(term);
    let c1 = mark_term(&previous, adm(term, j0))?;
    let (v, t2) = split_principal(&c1)?;
    let c2 = build_c2(term, j0, v, &t2, admissible)?;
    Ok((c2, c1))
}

fn build_c2(term: &Pss, j0: usize, v: u32, t2: &Bocf, admissible: bool) -> std::result::Result<Bocf, BridgeError> {
    let columns = &term.columns;
    let j1 = columns.len() - 1;
    let last = columns[j1][1];
    let root = columns[j0][1];
    if last == 0 {
        return Ok(if admissible { d(v, ordinal_add(t2, &d(last, zero()))) } else { nested_branch(v, root, last, t2) });
    }
    if root >= last {
        return Ok(if admissible { d(v, ordinal_add(t2, &d(last, zero()))) } else { nested_branch(v, root, last, t2) });
    }
    let Some(next) = root.checked_add(1)
    else {
        return Err(internal("the row-1 entry of the split column overflows"));
    };
    if next != last {
        return Err(internal("the monomial conditions (I)-(VI) are not exhaustive"));
    }
    if j0 + 1 < j1 { Ok(d(v, ordinal_add(t2, &d(last, zero())))) } else { Ok(d(v, d(last, zero()))) }
}

fn nested_branch(v: u32, root: u32, last: u32, t2: &Bocf) -> Bocf {
    if t2.is_zero() {
        return d(v, d(root, d(last, zero())));
    }
    let mut terms = t2.terms.clone();
    let tail = terms.pop().expect("the term is non-empty");
    if tail.nu == Subscript::Finite(root) {
        let t3 = Bocf { terms };
        let t4 = (*tail.arg).clone();
        let inner = ordinal_add(&t4, &d(last, zero()));
        return d(v, ordinal_add(&t3, &d(root, inner)));
    }
    let inner = ordinal_add(t2, &d(last, zero()));
    d(v, ordinal_add(t2, &d(root, inner)))
}

fn split_principal(term: &Bocf) -> std::result::Result<(u32, Bocf), BridgeError> {
    if term.terms.len() != 1 {
        return Err(internal("a marked Buchholz term must be a single principal"));
    }
    let principal = &term.terms[0];
    match principal.nu {
        Subscript::Finite(v) => Ok((v, (*principal.arg).clone())),
        Subscript::Omega => Err(internal("the translation produced the limit subscript omega")),
    }
}

fn d(nu: u32, arg: Bocf) -> Bocf {
    Bocf { terms: vec![Principal { nu: Subscript::Finite(nu), arg: Box::new(arg) }] }
}

fn zero() -> Bocf {
    Bocf::zero()
}

/// 在范式项上进行的 Buchholz 序数加法。
fn ordinal_add(left: &Bocf, right: &Bocf) -> Bocf {
    if left.is_zero() {
        return right.clone();
    }
    if right.is_zero() {
        return left.clone();
    }
    let lead = &right.terms[0];
    let mut terms = Vec::new();
    for principal in &left.terms {
        if compare_principals(principal, lead) == Ordering::Less {
            break;
        }
        terms.push(principal.clone());
    }
    terms.extend(right.terms.iter().cloned());
    Bocf { terms }
}

fn compare_principals(left: &Principal, right: &Principal) -> Ordering {
    Bocf { terms: vec![left.clone()] }.compare(&Bocf { terms: vec![right.clone()] })
}

/// 在 `term` 的右脊内部替换 `target`。
///
/// `scb` 分解把 `term` 写成 `s c b`，其中 `c` 是右脊上的一个主项，
/// 这正好是此处遍历的形状。
fn replace_on_spine(term: &Bocf, target: &Bocf, replacement: &Bocf) -> std::result::Result<Bocf, BridgeError> {
    if term == target {
        return Ok(replacement.clone());
    }
    let Some(last) = term.terms.last()
    else {
        return Err(internal("the marked principal does not occur on the right spine"));
    };
    if let Ok(arg) = replace_on_spine(&last.arg, target, replacement) {
        let mut terms = term.terms.clone();
        let last = terms.pop().expect("the term is non-empty");
        terms.push(Principal { nu: last.nu, arg: Box::new(arg) });
        return Ok(Bocf { terms });
    }
    let last_term = Bocf { terms: vec![last.clone()] };
    if &last_term == target {
        let mut terms = term.terms.clone();
        terms.pop();
        terms.extend(replacement.terms.iter().cloned());
        return Ok(Bocf { terms });
    }
    Err(internal("the marked principal does not occur on the right spine"))
}

/// 为到达归约片段所允许的 `Red` 最大应用次数。
///
/// 原文声称一次应用就足够；字面递归在退化项上
/// 并不能确立这一点，因此该扩展通过
/// 报告受守卫的失败而非无限递归来保持全定义。
const RED_GUARD: usize = 64;

/// 反复应用第 7.3 节第 5 条，直至该项被归约。
fn reduced_form(term: &Pss) -> std::result::Result<Pss, BridgeError> {
    let mut current = term.clone();
    for _ in 0..RED_GUARD {
        if current.is_reduced() {
            return Ok(current);
        }
        let next = red(&current)?;
        if next == current {
            return Err(out_of_domain(
                term,
                "the reduction map fixes a non-reduced term, so the section 7.3 clause 5 recursion has no smaller argument",
            ));
        }
        current = next;
    }
    Err(out_of_domain(
        term,
        "the reduction map did not reach the reduced fragment within the guard, so no translation is registered",
    ))
}

fn out_of_domain(term: &Pss, detail: &str) -> BridgeError {
    BridgeError::term_out_of_domain(term.display(), format!("the translation is outside the implemented fragment: {detail}"))
}

fn internal(detail: impl Into<String>) -> BridgeError {
    BridgeError::Other(GogError::new(ErrorCode::Internal, detail))
}

#[cfg(test)]
mod tests {
    use super::*;
    use googology_rewrite::pss;

    fn parse(text: &str) -> Pss {
        pss::parse(text).expect("the sample must be a reduced pair sequence")
    }

    fn image(text: &str) -> Bocf {
        trans(&parse(text)).unwrap_or_else(|error| panic!("`{text}`: {error}"))
    }

    fn term(columns: &[[u32; 2]]) -> Pss {
        Pss { columns: columns.to_vec() }
    }

    #[test]
    fn translates_non_reduced_terms_through_red() {
        let source = term(&[[0, 0], [0, 2]]);
        assert!(!source.is_reduced());
        assert_eq!(trans(&source).expect("the reduced image is standard"), image("(0,0)(1,1)"));
    }

    #[test]
    fn non_reduced_terms_reach_a_result_or_a_guarded_failure() {
        // 即使在原文的幂等断言不成立之处，守卫也保持第 5 条全定义；
        // 每个结果都必须是标准像或已声明的桥域失败，
        // 绝不会是挂起或内部错误。
        let mut translated = 0usize;
        for source in all_terms(3, 3).iter().filter(|source| !source.is_reduced()) {
            match trans(source) {
                Ok(image) => {
                    assert!(image.is_standard(), "`{}` produced a non-standard image", source.display());
                    translated += 1;
                }
                Err(error) => {
                    let error = GogError::from(error);
                    assert_eq!(error.code, ErrorCode::BridgeOutOfDomain, "`{}`: {}", source.display(), error.message);
                }
            }
        }
        assert!(translated > 10, "too few non-reduced terms translated");
    }

    #[test]
    fn translates_the_small_generators() {
        assert_eq!(image("(0,0)"), zero());
        assert_eq!(image("(1,1)"), d(1, zero()));
        assert_eq!(image("(0,0)(1,0)"), d(0, d(0, zero())));
        assert_eq!(image("(0,0)(1,1)"), d(0, d(1, zero())));
        assert_eq!(image("(0,0)(0,0)"), d(0, zero()));
    }

    #[test]
    fn translates_multi_term_samples() {
        assert_eq!(image("(0,0)(0,0)(1,0)"), d(0, d(0, zero())));
        let omega = d(0, d(0, zero()));
        assert_eq!(image("(0,0)(1,0)(0,0)(1,0)"), ordinal_add(&omega, &omega));
    }

    #[test]
    fn translates_the_first_monomial_limit() {
        let expected = d(0, Bocf { terms: vec![one(), one()] });
        assert_eq!(image("(0,0)(1,0)(1,0)"), expected);
    }

    #[test]
    fn marks_lie_on_the_right_spine() {
        let samples = [
            "(0,0)(1,0)",
            "(0,0)(1,1)",
            "(0,0)(1,0)(1,0)",
            "(0,0)(1,0)(2,0)",
            "(0,0)(1,1)(1,0)",
            "(0,0)(1,0)(0,0)(1,0)",
            "(0,0)(0,0)(1,0)",
        ];
        for text in samples {
            let term = parse(text);
            let translated = image(text);
            let j1 = term.columns.len() - 1;
            let multi = !is_zero_term(&term) && !is_monomial(&term);
            let first_of_last = if multi {
                let components = p_components(&term).expect("the sample admits a P decomposition");
                term.columns.len() - components.last().expect("the decomposition is non-empty").columns.len()
            }
            else {
                0
            };
            for m in first_of_last..=j1 {
                if m > 0 && (!admissible(&term, m) || !le0(&term.columns, m, j1)) {
                    continue;
                }
                let mark = mark_term(&term, m).unwrap_or_else(|error| panic!("`{text}`, mark {m}: {error}"));
                if mark.is_zero() {
                    continue;
                }
                assert_eq!(mark.terms.len(), 1, "`{text}`, mark {m}: a mark must be a principal");
                let replaced =
                    replace_on_spine(&translated, &mark, &mark).unwrap_or_else(|error| panic!("`{text}`, mark {m}: {error}"));
                assert_eq!(replaced, translated, "`{text}`, mark {m}: the mark is not on the right spine");
            }
        }
    }

    #[test]
    fn sampled_translation_is_monotonic_on_the_declared_order() {
        // 仅作为回归取样。该桥是一个翻译；原文
        // 并未证明这种词典序在整个
        // RTPS 上被反映，因此 `compare` 不使用该桥。
        let texts = ["(0,0)", "(0,0)(0,0)", "(0,0)(1,0)", "(0,0)(1,0)(0,0)", "(0,0)(1,0)(1,0)", "(0,0)(1,1)"];
        let values: Vec<(Pss, Bocf)> = texts.iter().map(|text| (parse(text), image(text))).collect();
        for (left, left_image) in &values {
            for (right, right_image) in &values {
                assert_eq!(
                    left.compare(right),
                    left_image.compare(right_image),
                    "translation changed the order of `{}` and `{}`",
                    left.display(),
                    right.display()
                );
            }
        }
    }

    #[test]
    fn every_supported_small_fundamental_step_descends_in_buchholz() {
        use googology_rewrite::pss;
        use googology_types::budget::Budget;

        let mut candidates = Vec::new();
        for length in 1..=4usize {
            let mut columns = vec![[0u32; 2]; length];
            enumerate_columns(&mut columns, 0, 3, &mut candidates);
        }
        let mut checked = 0usize;
        for term in candidates {
            let Ok(source) = trans(&term)
            else {
                continue;
            };
            for index in 0..3u64 {
                let mut budget = Budget::new(100_000);
                let mut trace = Vec::new();
                let Ok(pss::FsOutcome::Expanded(next)) = pss::expand(&term, index, &mut budget, &mut trace)
                else {
                    continue;
                };
                let Ok(target) = trans(&next)
                else {
                    continue;
                };
                assert_eq!(
                    target.compare(&source),
                    Ordering::Less,
                    "Trans did not descend for `{}` at index {index}: {} -> {}",
                    term.display(),
                    source.display(),
                    target.display()
                );
                checked += 1;
            }
        }
        assert!(checked > 100, "too few descending fundamental steps checked");
    }

    #[test]
    fn every_small_translation_preserves_zero_ness_and_standardness() {
        let mut candidates = Vec::new();
        for length in 1..=3usize {
            let mut columns = vec![[0u32; 2]; length];
            enumerate_columns(&mut columns, 0, 3, &mut candidates);
        }
        assert!(candidates.len() > 50, "the enumeration produced too few reduced terms");
        let mut translated = 0usize;
        for term in &candidates {
            if let Ok(image) = trans(term) {
                assert_eq!(is_zero_term(term), image.is_zero(), "`{}` changed zero-ness", term.display());
                assert!(image.is_standard(), "`{}` produced a non-standard image", term.display());
                translated += 1;
            }
        }
        assert!(translated > 15, "too few terms translated");
    }

    fn all_terms(max_length: usize, max_entry: u32) -> Vec<Pss> {
        let mut out = Vec::new();
        for length in 1..=max_length {
            let mut columns = vec![[0u32; 2]; length];
            enumerate_all(&mut columns, 0, max_entry, &mut out);
        }
        out
    }

    fn enumerate_all(columns: &mut [[u32; 2]], position: usize, max_entry: u32, out: &mut Vec<Pss>) {
        if position == columns.len() {
            out.push(Pss { columns: columns.to_vec() });
            return;
        }
        for row0 in 0..=max_entry {
            for row1 in 0..=max_entry {
                columns[position] = [row0, row1];
                enumerate_all(columns, position + 1, max_entry, out);
            }
        }
    }

    fn enumerate_columns(columns: &mut [[u32; 2]], position: usize, max_entry: u32, out: &mut Vec<Pss>) {
        if position == columns.len() {
            let term = Pss { columns: columns.to_vec() };
            if term.is_reduced() {
                out.push(term);
            }
            return;
        }
        for row0 in 0..=max_entry {
            for row1 in 0..=max_entry {
                columns[position] = [row0, row1];
                enumerate_columns(columns, position + 1, max_entry, out);
            }
        }
    }

    fn one() -> Principal {
        Principal { nu: Subscript::Finite(0), arg: Box::new(zero()) }
    }
}
