//! Translation of pair sequences into Buchholz terms.
//!
//! `Trans` and `Mark` follow section 7.3 of "ペア数列の停止性" by
//! p進大好きbot (2024). The recursive clauses are implemented as stated,
//! including the `Pred`, `P`, `Adm` and `<Next` structure of sections 5.1–7.1.
//!
//! The reduction map `Red` of section 6.5 is a separate rule block. Until it
//! is registered, a recursive `P` component that is not already reduced is
//! reported as out of domain instead of being approximated by a guessed
//! translation. Likewise, the result must be a standard Buchholz term; the
//! translation of a merely reduced, non-standard pair sequence can land
//! outside `OT`, and that image has no registered ordinal value here.

use std::cmp::Ordering;

use googology_ordinal::bocf::{Bocf, Principal, Subscript};
use googology_rewrite::pss::{Pss, le0};
use googology_types::error::{ErrorCode, GogError, Result};

/// Translates a reduced pair sequence into a Buchholz term.
///
/// The result is checked against the standard-form condition of the Buchholz
/// term layer, because only standard terms carry the ordinal order used by the
/// comparison engine.
pub fn trans(term: &Pss) -> Result<Bocf> {
    let result = trans_term(term)?;
    if !result.is_standard() {
        return Err(out_of_domain(
            term,
            "the Buchholz image is not a standard term; only the standard fragment has a registered ordinal value",
        ));
    }
    Ok(result)
}

fn trans_term(term: &Pss) -> Result<Bocf> {
    let columns = &term.columns;
    let Some(&first) = columns.first() else {
        return Err(internal("a pair-sequence term must contain a column"));
    };
    let j1 = columns.len() - 1;
    if !term.is_reduced() {
        return Err(out_of_domain(
            term,
            "the reduction map (section 6.5) is not implemented, so a non-reduced component has no registered translation",
        ));
    }
    if j1 == 0 {
        return Ok(if first == [0, 0] { zero() } else { d(first[1], zero()) });
    }
    if is_monomial(term) {
        let pred = predecessor(term);
        let t1 = trans_term(&pred)?;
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

fn mark_term(term: &Pss, m: usize) -> Result<Bocf> {
    let columns = &term.columns;
    let Some(&first) = columns.first() else {
        return Err(internal("a pair-sequence term must contain a column"));
    };
    let j1 = columns.len() - 1;
    if !term.is_reduced() {
        return Err(out_of_domain(
            term,
            "the reduction map (section 6.5) is not implemented, so a non-reduced component has no registered mark",
        ));
    }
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
        let pred = predecessor(term);
        let t1 = trans_term(&pred)?;
        if t1.is_zero() {
            return Ok(if m == 0 { d(0, d(columns[j1][1], zero())) } else { d(columns[j1][1], zero()) });
        }
        let (c2, c1) = monomial_replacement(term)?;
        let c0 = mark_term(&pred, m)?;
        // Footnote 43 records the fallback branch; it is unreachable for the
        // fragment accepted here, but the source defines it explicitly.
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

/// The pair `(c2, c1)` used by the monomial clause, excluding the replacement.
fn monomial_replacement(term: &Pss) -> Result<(Bocf, Bocf)> {
    let columns = &term.columns;
    let j1 = columns.len() - 1;
    let j0 = (0..j1)
        .rev()
        .find(|&j| le0(columns, j, j1))
        .ok_or_else(|| internal("a monomial term has no row-0 ancestor at the last column"))?;
    let admissible = admissible(term, j0);
    let pred = predecessor(term);
    let c1 = mark_term(&pred, adm(term, j0))?;
    let (v, t2) = split_principal(&c1)?;
    let c2 = build_c2(term, j0, v, &t2, admissible)?;
    Ok((c2, c1))
}

fn build_c2(term: &Pss, j0: usize, v: u32, t2: &Bocf, admissible: bool) -> Result<Bocf> {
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
    let Some(next) = root.checked_add(1) else {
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

/// `(0, earlier) <=_M (0, later)` via the row-0 `<Next` chain.
fn is_monomial(term: &Pss) -> bool {
    let columns = &term.columns;
    if columns.is_empty() || is_zero_term(term) {
        return false;
    }
    if columns.len() == 1 {
        return true;
    }
    le0(columns, 0, columns.len() - 1)
}

/// A zero term is a one-column term with row-1 entry zero.
fn is_zero_term(term: &Pss) -> bool {
    term.columns.len() == 1 && term.columns[0][1] == 0
}

fn predecessor(term: &Pss) -> Pss {
    if term.columns.len() <= 1 {
        return term.clone();
    }
    Pss { columns: term.columns[..term.columns.len() - 1].to_vec() }
}

/// `P(M)`: the zero or monomial components of a pair sequence.
fn p_components(term: &Pss) -> Result<Vec<Pss>> {
    if is_zero_term(term) || is_monomial(term) {
        return Ok(vec![term.clone()]);
    }
    let columns = &term.columns;
    let j1 = columns.len() - 1;
    let j0 = (1..=j1)
        .find(|&j| j == j1 || le0(columns, j, j1))
        .ok_or_else(|| internal("the P decomposition found no split column"))?;
    let mut components = p_components(&Pss { columns: columns[..j0].to_vec() })?;
    components.push(Pss { columns: columns[j0..].to_vec() });
    for component in &components {
        if !is_zero_term(component) && !is_monomial(component) {
            return Err(internal("a P component is neither zero nor monomial"));
        }
    }
    Ok(components)
}

/// Row-1 `<Next` of section 5.1.
fn next1(term: &Pss, earlier: usize, later: usize) -> bool {
    let columns = &term.columns;
    if earlier >= later || later >= columns.len() {
        return false;
    }
    if columns[earlier][1] >= columns[later][1] {
        return false;
    }
    if !le0(columns, earlier, later) {
        return false;
    }
    for between in (earlier + 1)..later {
        if le0(columns, between, later) && columns[between][1] < columns[later][1] {
            return false;
        }
    }
    true
}

/// Section 6.3: `j` is M-admissible unless it exceeds the length or lies
/// strictly between two consecutive row-1 `<Next` links.
fn admissible(term: &Pss, j: usize) -> bool {
    if j > term.columns.len() {
        return false;
    }
    let left = j > 0 && next1(term, j - 1, j);
    let right = next1(term, j, j + 1);
    !(left && right)
}

/// `Adm_M(j)`, the greatest M-admissible index at or below `j`.
fn adm(term: &Pss, j: usize) -> usize {
    if admissible(term, j) { j } else { (0..j).rev().find(|&candidate| admissible(term, candidate)).unwrap_or(0) }
}

fn split_principal(term: &Bocf) -> Result<(u32, Bocf)> {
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

/// Buchholz ordinal addition on terms in normal form.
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

/// Replaces `target` inside the right spine of `term`.
///
/// A `scb` decomposition writes `term = s c b` with `c` a principal on the
/// right spine, which is exactly the shape visited here.
fn replace_on_spine(term: &Bocf, target: &Bocf, replacement: &Bocf) -> Result<Bocf> {
    if term == target {
        return Ok(replacement.clone());
    }
    let Some(last) = term.terms.last() else {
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

fn out_of_domain(term: &Pss, detail: &str) -> GogError {
    GogError::new(
        ErrorCode::BridgeOutOfDomain,
        format!("the translation of `{}` is outside the implemented fragment: {detail}", term.display()),
    )
}

fn internal(detail: impl Into<String>) -> GogError {
    GogError::new(ErrorCode::Internal, detail)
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
            } else {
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
        // A regression sample only. The bridge is a translation; the source
        // does not prove that this lexicographic order is reflected on all of
        // RTPS, so `compare` does not use this bridge.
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
            let Ok(source) = trans(&term) else {
                continue;
            };
            for index in 0..3u64 {
                let mut budget = Budget::new(100_000);
                let mut trace = Vec::new();
                let Ok(pss::FsOutcome::Expanded(next)) = pss::expand(&term, index, &mut budget, &mut trace) else {
                    continue;
                };
                let Ok(target) = trans(&next) else {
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
