//! Structural maps of the two-row pair-sequence formalization.
//!
//! The definitions follow sections 6.2–6.4 of "ペア数列の停止性" by
//! p進大好きbot (2024): the zero, monomial and multi-term classification,
//! `Pred`, `Derp`, `IncrFirst`, the `P` decomposition, `IdxSum`, `TrMax`,
//! `Br`, `FirstNodes` and `Joints`.
//!
//! These maps are purely structural: none of them assigns an ordinal. They are
//! defined on all pair sequences, including the non-reduced slices that occur
//! inside reduced terms. `TrMax`, `Br`, `FirstNodes` and `Joints` are defined
//! only on monomial pair sequences and report `pss/out-of-domain` otherwise.

use googology_types::error::{ErrorCode, GogError, Result};

use crate::pss::{Pss, le0};

/// The three shapes of section 6.2.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// A zero term: one column whose row-1 entry is zero.
    Zero,
    /// A monomial term: not zero, with `(0,0) <=_M (0, j1)`.
    Monomial,
    /// A multi-term: not zero and not monomial.
    Multiterm,
}

/// Classifies a pair sequence by the shape definitions of section 6.2.
pub fn shape(term: &Pss) -> Shape {
    if is_zero_term(term) {
        Shape::Zero
    } else if is_monomial(term) {
        Shape::Monomial
    } else {
        Shape::Multiterm
    }
}

/// Whether `term` is a zero term: a single column with row-1 entry zero.
pub fn is_zero_term(term: &Pss) -> bool {
    term.columns.len() == 1 && term.columns[0][1] == 0
}

/// Whether `term` is a monomial term.
///
/// A term is monomial when it is not zero and `(0,0) <=_M (0, j1)`; for a
/// single non-zero column the chain is the one-element chain, so the condition
/// holds trivially.
pub fn is_monomial(term: &Pss) -> bool {
    let Some(&first) = term.columns.first() else {
        return false;
    };
    if is_zero_term(term) {
        return false;
    }
    if term.columns.len() == 1 {
        return first[1] != 0;
    }
    le0(&term.columns, 0, term.columns.len() - 1)
}

/// Whether `term` is a multi-term.
pub fn is_multiterm(term: &Pss) -> bool {
    !is_zero_term(term) && !is_monomial(term)
}

/// `Pred(M)`: the term with its last column removed, or the term itself when it
/// has one column (section 5.2).
pub fn pred(term: &Pss) -> Pss {
    let length = term.columns.len();
    if length <= 1 {
        return term.clone();
    }
    Pss { columns: term.columns[..length - 1].to_vec() }
}

/// `Derp(M)`: the term with its first column removed; empty for a one-column
/// term (section 5.2).
pub fn derp(term: &Pss) -> Vec<[u32; 2]> {
    if term.columns.len() <= 1 {
        return Vec::new();
    }
    term.columns[1..].to_vec()
}

/// `IncrFirst(M)`: increments every row-0 entry by one (section 6.1).
///
/// The source works over `N`; an entry at `u32::MAX` is reported as
/// `pss/too-large` because this representation cannot hold the successor.
pub fn incr_first(term: &Pss) -> Result<Pss> {
    let mut columns = Vec::with_capacity(term.columns.len());
    for column in &term.columns {
        let row0 = column[0]
            .checked_add(1)
            .ok_or_else(|| GogError::new(ErrorCode::PssTooLarge, "IncrFirst overflows the representable row-0 entry"))?;
        columns.push([row0, column[1]]);
    }
    Ok(Pss { columns })
}

/// `P(M)`: the decomposition into zero or monomial components (section 6.2).
///
/// The result is never empty. For a zero or monomial term it is the term
/// itself; for a multi-term the split column is the least `j` with
/// `0 < j <= j1` and `(0,j) <=_M (0,j1)`.
pub fn p_components(term: &Pss) -> Result<Vec<Pss>> {
    let end = last_index(term)?;
    if is_zero_term(term) || is_monomial(term) {
        return Ok(vec![term.clone()]);
    }
    let split = (1..=end)
        .find(|&j| le0(&term.columns, j, end))
        .ok_or_else(|| internal("the P decomposition found no split column; `(0,j1) <=_M (0,j1)` must always hold"))?;
    let mut components = p_components(&Pss { columns: term.columns[..split].to_vec() })?;
    components.push(Pss { columns: term.columns[split..].to_vec() });
    for component in &components {
        if !is_zero_term(component) && !is_monomial(component) {
            return Err(internal("a P component is neither zero nor monomial"));
        }
    }
    Ok(components)
}

/// `IdxSum(Q)`: the `len(Q) + 1` cumulative column counts of a component list.
pub fn idx_sum(components: &[Pss]) -> Vec<usize> {
    let mut starts = Vec::with_capacity(components.len() + 1);
    let mut offset = 0usize;
    starts.push(0);
    for component in components {
        offset += component.columns.len();
        starts.push(offset);
    }
    starts
}

/// Row-0 `<Next_M` of section 5.1.
///
/// The unique predecessor of `(0, later)` among columns before it: a strictly
/// smaller entry with no strictly smaller entry in between.
pub fn next0(term: &Pss, earlier: usize, later: usize) -> bool {
    let columns = &term.columns;
    if earlier >= later || later >= columns.len() {
        return false;
    }
    if columns[earlier][0] >= columns[later][0] {
        return false;
    }
    for between in (earlier + 1)..later {
        if columns[between][0] < columns[later][0] {
            return false;
        }
    }
    true
}

/// Row-1 `<Next_M` of section 5.1.
///
/// The leader must be a row-0 ancestor of the target, and no later row-0
/// ancestor may carry a smaller row-1 entry.
pub fn next1(term: &Pss, earlier: usize, later: usize) -> bool {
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

/// Section 6.3: `j` is non-`M`-admissible when it lies behind the length or
/// strictly between two consecutive row-1 `<Next_M` links.
pub fn admissible(term: &Pss, index: usize) -> bool {
    if index > term.columns.len() {
        return false;
    }
    let left = index > 0 && next1(term, index - 1, index);
    let right = next1(term, index, index + 1);
    !(left && right)
}

/// `Adm_M(j)`: the greatest `M`-admissible index at or below `j` (section 6.3).
pub fn adm(term: &Pss, index: usize) -> usize {
    if admissible(term, index) { index } else { (0..index).rev().find(|&j| admissible(term, j)).unwrap_or(0) }
}

/// `TrMax(M)`: the length of the initial run of row-1 `<Next_M` links.
///
/// The source writes this as the maximum `j` such that every `j' < j` satisfies
/// `(1,j') <Next_M (1,j'+1)`; the condition is a prefix property, so the maximum
/// is the number of consecutive links.
pub fn tr_max(term: &Pss) -> Result<usize> {
    require_monomial(term)?;
    let mut trunk = 0usize;
    while next1(term, trunk, trunk + 1) {
        trunk += 1;
    }
    Ok(trunk)
}

/// `Br(M)`: the `P` decomposition of the columns after the trunk (section 6.4).
pub fn br(term: &Pss) -> Result<Vec<Pss>> {
    let trunk = tr_max(term)?;
    let end = last_index(term)?;
    if trunk == end {
        return Ok(Vec::new());
    }
    p_components(&Pss { columns: term.columns[trunk + 1..].to_vec() })
}

/// `FirstNodes(M)`: the first column of each branch, plus the term length.
pub fn first_nodes(term: &Pss) -> Result<Vec<usize>> {
    let trunk = tr_max(term)?;
    let starts = idx_sum(&br(term)?);
    Ok(starts.into_iter().map(|start| trunk + 1 + start).collect())
}

/// `Joints(M)`: the row-0 `<Next_M` predecessor of each `FirstNodes` column.
pub fn joints(term: &Pss) -> Result<Vec<usize>> {
    let branches = br(term)?;
    let nodes = first_nodes(term)?;
    let mut joints = Vec::with_capacity(branches.len());
    for &target in &nodes[..branches.len()] {
        let joint = (0..target)
            .find(|&j| next0(term, j, target))
            .ok_or_else(|| internal("a FirstNodes column has no row-0 <Next predecessor"))?;
        joints.push(joint);
    }
    Ok(joints)
}

fn require_monomial(term: &Pss) -> Result<()> {
    if !is_monomial(term) {
        return Err(GogError::new(
            ErrorCode::PssOutOfDomain,
            "TrMax, Br, FirstNodes and Joints are defined for monomial pair sequences only",
        ));
    }
    Ok(())
}

fn last_index(term: &Pss) -> Result<usize> {
    term.columns.len().checked_sub(1).ok_or_else(|| internal("an empty pair sequence has no structural decomposition"))
}

fn internal(detail: impl Into<String>) -> GogError {
    GogError::new(ErrorCode::Internal, detail)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pss::parent0;

    fn term(columns: &[[u32; 2]]) -> Pss {
        Pss { columns: columns.to_vec() }
    }

    fn reduced(text: &str) -> Pss {
        crate::pss::parse(text).expect("the sample must be a reduced pair sequence")
    }

    #[test]
    fn classifies_the_three_shapes() {
        assert_eq!(shape(&reduced("(0,0)")), Shape::Zero);
        assert_eq!(shape(&term(&[[2, 0]])), Shape::Zero);
        assert_eq!(shape(&term(&[[1, 1]])), Shape::Monomial);
        assert_eq!(shape(&reduced("(0,0)(1,1)")), Shape::Monomial);
        assert_eq!(shape(&reduced("(0,0)(1,1)(0,0)")), Shape::Multiterm);
        assert_eq!(shape(&term(&[[1, 1], [1, 0]])), Shape::Multiterm);
    }

    #[test]
    fn pred_and_derp_follow_the_definitions() {
        let sample = term(&[[0, 0], [1, 1], [2, 0]]);
        assert_eq!(pred(&sample).columns, vec![[0, 0], [1, 1]]);
        assert_eq!(derp(&sample), vec![[1, 1], [2, 0]]);
        let single = term(&[[1, 1]]);
        assert_eq!(pred(&single).columns, vec![[1, 1]]);
        assert!(derp(&single).is_empty());
    }

    #[test]
    fn p_decomposes_multi_terms_into_monomial_components() {
        let sample = reduced("(0,0)(1,1)(0,0)");
        let components = p_components(&sample).expect("the decomposition is defined");
        assert_eq!(components.len(), 2);
        assert_eq!(components[0].display(), "(0,0)(1,1)");
        assert_eq!(components[1].display(), "(0,0)");
        assert_eq!(idx_sum(&components), vec![0, 2, 3]);

        let monomial = reduced("(0,0)(1,1)(2,0)");
        assert_eq!(p_components(&monomial).expect("a monomial term is a single component").len(), 1);
    }

    #[test]
    fn structural_maps_on_the_first_branching_monomial() {
        let sample = reduced("(0,0)(1,1)(2,0)");
        assert_eq!(tr_max(&sample), Ok(1));
        let branches = br(&sample).expect("a monomial term has branches");
        assert_eq!(branches.len(), 1);
        assert_eq!(branches[0].display(), "(2,0)");
        assert_eq!(first_nodes(&sample), Ok(vec![2, 3]));
        assert_eq!(joints(&sample), Ok(vec![1]));
    }

    #[test]
    fn structural_maps_on_a_two_component_branch() {
        let sample = term(&[[0, 0], [1, 1], [2, 0], [2, 0]]);
        assert_eq!(tr_max(&sample), Ok(1));
        let branches = br(&sample).expect("a monomial term has branches");
        assert_eq!(branches.len(), 2);
        assert_eq!(first_nodes(&sample), Ok(vec![2, 3, 4]));
        assert_eq!(joints(&sample), Ok(vec![1, 1]));
    }

    #[test]
    fn structural_maps_reject_non_monomial_terms() {
        assert_eq!(tr_max(&term(&[[2, 0]])).unwrap_err().code, ErrorCode::PssOutOfDomain);
        assert_eq!(br(&reduced("(0,0)(1,1)(0,0)")).unwrap_err().code, ErrorCode::PssOutOfDomain);
    }

    #[test]
    fn le0_is_reflexive_and_agrees_with_row_zero_next() {
        for sample in enumerate(4, 2) {
            for index in 0..sample.columns.len() {
                assert!(le0(&sample.columns, index, index), "`{}` is not reflexive at {index}", sample.display());
                if index > 0 {
                    let predecessors: Vec<usize> = (0..index).filter(|&j| next0(&sample, j, index)).collect();
                    assert_eq!(
                        predecessors,
                        parent0(&sample.columns, index).into_iter().collect::<Vec<_>>(),
                        "`{}` row-0 <Next at {index}",
                        sample.display()
                    );
                }
            }
        }
    }

    #[test]
    fn p_decomposition_properties_hold_for_every_small_term() {
        let samples = enumerate(4, 2);
        assert!(samples.len() > 5000, "the enumeration produced too few terms");
        for sample in &samples {
            let components = p_components(sample).expect("P is defined on every pair sequence");
            let flattened: Vec<[u32; 2]> = components.iter().flat_map(|component| component.columns.clone()).collect();
            assert_eq!(flattened, sample.columns, "P did not preserve `{}`", sample.display());
            for component in &components {
                assert!(
                    is_zero_term(component) || is_monomial(component),
                    "`{}` has a non-monomial component `{}`",
                    sample.display(),
                    component.display()
                );
            }
            assert_eq!(
                components.len() > 1,
                is_multiterm(sample),
                "the multi-term split of `{}` disagrees with the shape",
                sample.display()
            );
            let starts = idx_sum(&components);
            for (index, component) in components.iter().enumerate() {
                assert_eq!(&sample.columns[starts[index]..starts[index + 1]], component.columns.as_slice());
            }
            for left in 0..components.len() {
                for right in left..components.len() {
                    assert!(
                        components[left].columns[0][0] >= components[right].columns[0][0],
                        "`{}` left ends are not monotone",
                        sample.display()
                    );
                }
            }
        }
    }

    #[test]
    fn incr_first_preserves_the_row_zero_order_and_commutes_with_p() {
        for sample in enumerate(3, 2) {
            let shifted = incr_first(&sample).expect("the entries are small enough");
            for earlier in 0..sample.columns.len() {
                for later in earlier..sample.columns.len() {
                    assert_eq!(
                        le0(&sample.columns, earlier, later),
                        le0(&shifted.columns, earlier, later),
                        "IncrFirst changed <=_M for `{}` at ({earlier},{later})",
                        sample.display()
                    );
                    if earlier < later {
                        assert_eq!(
                            next1(&sample, earlier, later),
                            next1(&shifted, earlier, later),
                            "IncrFirst changed row-1 <Next for `{}` at ({earlier},{later})",
                            sample.display()
                        );
                    }
                }
            }
            let shifted_components = p_components(&shifted).expect("P is defined after IncrFirst");
            let components = p_components(&sample).expect("P is defined");
            let mapped: Vec<Pss> =
                components.iter().map(|component| incr_first(component).expect("entries are small")).collect();
            assert_eq!(shifted_components, mapped, "P and IncrFirst do not commute on `{}`", sample.display());
        }
    }

    #[test]
    fn trunk_and_branch_invariants_hold_for_every_small_monomial() {
        let mut checked = 0usize;
        for sample in enumerate(4, 2) {
            if !is_monomial(&sample) {
                continue;
            }
            let trunk = tr_max(&sample).expect("monomial terms have a trunk");
            assert!(trunk < sample.columns.len(), "`{}` has TrMax outside the term", sample.display());
            assert!(admissible(&sample, trunk), "TrMax of `{}` is not admissible", sample.display());
            let branches = br(&sample).expect("monomial terms have branches");
            let nodes = first_nodes(&sample).expect("first nodes are defined");
            let joints = joints(&sample).expect("joints are defined");
            assert_eq!(nodes.len(), branches.len() + 1);
            assert_eq!(joints.len(), branches.len());
            assert_eq!(*nodes.last().expect("FirstNodes is non-empty"), sample.columns.len());
            if !branches.is_empty() {
                assert_eq!(nodes[0], trunk + 1);
            }
            for index in 0..branches.len() {
                assert_eq!(
                    &sample.columns[nodes[index]..nodes[index + 1]],
                    branches[index].columns.as_slice(),
                    "Br slices disagree on `{}`",
                    sample.display()
                );
                assert!(
                    joints[index] <= trunk && trunk < nodes[index],
                    "Joints/TrMax/FirstNodes bound fails on `{}` at {index}",
                    sample.display()
                );
            }
            for index in 0..branches.len().saturating_sub(1) {
                assert!(nodes[index] <= nodes[index + 1], "FirstNodes is not monotone on `{}`", sample.display());
                assert!(joints[index] >= joints[index + 1], "Joints is not monotone on `{}`", sample.display());
                assert!(
                    sample.columns[nodes[index]][0] >= sample.columns[nodes[index + 1]][0],
                    "row-0 entries at FirstNodes are not monotone on `{}`",
                    sample.display()
                );
                for row in 0..2 {
                    // The source states this clause with a strict inequality,
                    // but the joint indices can coincide for degenerate terms
                    // such as `(0,0)(1,0)(1,0)`. Only the non-increasing form
                    // holds, and only that form is used by the later maps.
                    assert!(
                        sample.columns[joints[index]][row] >= sample.columns[joints[index + 1]][row],
                        "row {row} entries at Joints are not monotone on `{}`",
                        sample.display()
                    );
                }
            }
            checked += 1;
        }
        assert!(checked > 500, "too few monomial terms checked: {checked}");
    }

    #[test]
    fn admissible_values_stay_within_the_term() {
        for sample in enumerate(4, 2) {
            for index in 0..=sample.columns.len() + 1 {
                let admitted = adm(&sample, index);
                assert!(admitted <= index);
                assert!(admissible(&sample, admitted), "Adm of `{}` at {index} is not admissible", sample.display());
                if admissible(&sample, index) {
                    assert_eq!(admitted, index);
                }
            }
        }
    }

    fn enumerate(max_length: usize, max_entry: u32) -> Vec<Pss> {
        let mut out = Vec::new();
        for length in 1..=max_length {
            let mut columns = vec![[0u32; 2]; length];
            fill(&mut columns, 0, max_entry, &mut out);
        }
        out
    }

    fn fill(columns: &mut [[u32; 2]], position: usize, max_entry: u32, out: &mut Vec<Pss>) {
        if position == columns.len() {
            out.push(Pss { columns: columns.to_vec() });
            return;
        }
        for row0 in 0..=max_entry {
            for row1 in 0..=max_entry {
                columns[position] = [row0, row1];
                fill(columns, position + 1, max_entry, out);
            }
        }
    }
}
