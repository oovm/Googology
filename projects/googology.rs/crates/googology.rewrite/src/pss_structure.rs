//! 两行配对序列形式化的结构映射。
//!
//! 定义遵循 p進大好きbot (2024) 的 "ペア数列の停止性" 第 6.2–6.4 节：
//! 零项、单单项与多单项的分类、
//! `Pred`、`Derp`、`IncrFirst`、`P` 分解、`IdxSum`、`TrMax`、
//! `Br`、`FirstNodes` 与 `Joints`。
//!
//! 这些映射纯粹是结构性的：它们都不分配序数。它们
//! 对所有配对序列都有定义，包括出现在归约项
//! 内部的非归约切片。`TrMax`、`Br`、`FirstNodes` 与 `Joints`
//! 只在单单项配对序列上有定义，否则报告 `pss/out-of-domain`。

use googology_types::error::{ErrorCode, GogError, Result};

use crate::pss::{Pss, le0};

/// 第 6.2 节的三种形态。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    /// 零项：第 1 行条目为零的单列。
    Zero,
    /// 单单项：非零，且 `(0,0) <=_M (0, j1)`。
    Monomial,
    /// 多单项：非零且非单单项。
    Multiterm,
}

/// 按第 6.2 节的形态定义对配对序列分类。
pub fn shape(term: &Pss) -> Shape {
    if is_zero_term(term) {
        Shape::Zero
    }
    else if is_monomial(term) {
        Shape::Monomial
    }
    else {
        Shape::Multiterm
    }
}

/// `term` 是否为零项：单列且第 1 行条目为零。
pub fn is_zero_term(term: &Pss) -> bool {
    term.columns.len() == 1 && term.columns[0][1] == 0
}

/// `term` 是否为单单项。
///
/// 当项非零且 `(0,0) <=_M (0, j1)` 时它是单单项；对于
/// 单个非零列，链是单元素链，因此该条件
/// 平凡成立。
pub fn is_monomial(term: &Pss) -> bool {
    let Some(&first) = term.columns.first()
    else {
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

/// `term` 是否为多单项。
pub fn is_multiterm(term: &Pss) -> bool {
    !is_zero_term(term) && !is_monomial(term)
}

/// `Pred(M)`：移除最后一列后的项，或当项只有
/// 一列时的项本身（第 5.2 节）。
pub fn pred(term: &Pss) -> Pss {
    let length = term.columns.len();
    if length <= 1 {
        return term.clone();
    }
    Pss { columns: term.columns[..length - 1].to_vec() }
}

/// `Derp(M)`：移除首列后的项；对单列项
/// 为空（第 5.2 节）。
pub fn derp(term: &Pss) -> Vec<[u32; 2]> {
    if term.columns.len() <= 1 {
        return Vec::new();
    }
    term.columns[1..].to_vec()
}

/// `IncrFirst(M)`：将每个第 0 行条目递增一（第 6.1 节）。
///
/// 来源在 `N` 上工作；位于 `u32::MAX` 的条目会报告为
/// `pss/too-large`，因为此表示无法容纳后继。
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

/// `P(M)`：分解为零或单单项分量（第 6.2 节）。
///
/// 结果永不为空。对于零项或单单项，它就是该项
/// 本身；对于多单项，拆分列是满足
/// `0 < j <= j1` 且 `(0,j) <=_M (0,j1)` 的最小 `j`。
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

/// `IdxSum(Q)`：分量列表的 `len(Q) + 1` 个累积列计数。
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

/// 第 5.1 节的第 0 行 `<Next_M`。
///
/// 在 `(0, later)` 之前的列中它唯一的前驱：条目严格
/// 更小，且两者之间没有严格更小的条目。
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

/// 第 5.1 节的第 1 行 `<Next_M`。
///
/// 主导者必须是目标的第 0 行祖先，且其后的第 0 行
/// 祖先不得携带更小的第 1 行条目。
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

/// 第 6.3 节：当 `j` 位于长度之后或严格处于两个连续的
/// 第 1 行 `<Next_M` 链接之间时，它非 `M` 可容许。
pub fn admissible(term: &Pss, index: usize) -> bool {
    if index > term.columns.len() {
        return false;
    }
    let left = index > 0 && next1(term, index - 1, index);
    let right = next1(term, index, index + 1);
    !(left && right)
}

/// `Adm_M(j)`：不超过 `j` 的最大 `M` 可容许索引（第 6.3 节）。
pub fn adm(term: &Pss, index: usize) -> usize {
    if admissible(term, index) { index } else { (0..index).rev().find(|&j| admissible(term, j)).unwrap_or(0) }
}

/// `TrMax(M)`：第 1 行 `<Next_M` 链接起始连续段的长度。
///
/// 来源将其写作满足“每个 `j' < j` 都有
/// `(1,j') <Next_M (1,j'+1)`”的最大 `j`；该条件是一个前缀性质，因此该最大值
/// 就是连续链接的数量。
pub fn tr_max(term: &Pss) -> Result<usize> {
    require_monomial(term)?;
    let mut trunk = 0usize;
    while next1(term, trunk, trunk + 1) {
        trunk += 1;
    }
    Ok(trunk)
}

/// `Br(M)`：主干之后各列的 `P` 分解（第 6.4 节）。
pub fn br(term: &Pss) -> Result<Vec<Pss>> {
    let trunk = tr_max(term)?;
    let end = last_index(term)?;
    if trunk == end {
        return Ok(Vec::new());
    }
    p_components(&Pss { columns: term.columns[trunk + 1..].to_vec() })
}

/// `FirstNodes(M)`：每个分支的首列，加上项长度。
pub fn first_nodes(term: &Pss) -> Result<Vec<usize>> {
    let trunk = tr_max(term)?;
    let starts = idx_sum(&br(term)?);
    Ok(starts.into_iter().map(|start| trunk + 1 + start).collect())
}

/// `Joints(M)`：每个 `FirstNodes` 列的第 0 行 `<Next_M` 前驱。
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
                    // 来源用严格不等式陈述该子句，
                    // 但对于退化项（如 `(0,0)(1,0)(1,0)`），
                    // 接合索引可能重合。只有非递增形式
                    // 成立，且后续映射只使用该形式。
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
