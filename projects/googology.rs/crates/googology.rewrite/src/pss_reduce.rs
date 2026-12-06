//! The reduction map `Red` of section 6.5.
//!
//! `Red` normalizes an arbitrary pair sequence of `TPS` into the reduced
//! fragment characterized by conditions (A) and (B) of section 6.6. The
//! recursive clauses below follow the source definition: the zero term, the
//! monomial cases split by the first column, and the multi-term case built from
//! the `P` decomposition. The auxiliary maps `TrMax`, `Br`, `FirstNodes`,
//! `Joints`, `P`, `Derp` and the iterated `IncrFirst` come from section 6.2 to
//! 6.4.
//!
//! The map is total on `TPS`, preserves the length and zero-ness of a term, is
//! invariant under `IncrFirst`, and commutes with `Pred`. On the reduced
//! fragment it is the identity; equivalently its fixed points are exactly the
//! terms satisfying conditions (A) and (B) of section 6.6.
//!
//! The source also states that `Red` is idempotent and that its image is
//! exactly the reduced terms for every `M` in `TPS`. The literal recursion
//! does not satisfy those two claims on degenerate terms: see
//! [`tests::the_source_idempotence_claim_fails_on_a_degenerate_term`]. The
//! reference implementation published with the paper reproduces the same
//! behaviour, so this module implements the recursion as stated rather than
//! silently strengthening it.

use googology_types::error::{ErrorCode, GogError, Result};

use crate::pss::{Pss, parent1};
use crate::pss_structure::{br, derp, first_nodes, is_monomial, is_zero_term, joints, p_components, tr_max};

/// `Red: TPS -> TPS`: the reduction of a pair sequence (section 6.5).
///
/// The map is defined for every nonempty pair sequence and preserves the
/// length. It is the identity on reduced terms; on non-standard terms the
/// result need not satisfy the reduced-form conditions (see the module
/// documentation).
pub fn red(term: &Pss) -> Result<Pss> {
    if term.columns.is_empty() {
        return Err(GogError::new(ErrorCode::PssOutOfDomain, "the reduction map is defined on nonempty pair sequences"));
    }
    reduce(term)
}

fn reduce(term: &Pss) -> Result<Pss> {
    if is_zero_term(term) {
        return Ok(Pss::zero());
    }
    if is_monomial(term) {
        return reduce_monomial(term);
    }

    // Multi-term: reduce every component of the P decomposition and join them.
    let mut components = Vec::new();
    for component in p_components(term)? {
        components.extend(reduce(&component)?.columns);
    }
    Ok(Pss { columns: components })
}

fn reduce_monomial(term: &Pss) -> Result<Pss> {
    let columns = &term.columns;
    let last = columns.len() - 1;

    if columns[0] != [0, 0] {
        return reduce_shifted_monomial(term);
    }

    let trunk = tr_max(term)?;
    if trunk == last {
        // Red(M) := ((j, j))_{j = M_{1,0}}^{M_{1,0} + j1}; here M_{1,0} = 0.
        return diagonal(u64::from(columns[0][1]), last);
    }

    // Red(M) := ((j, j))_{j=0}^{TrMax} followed by the reduced branches.
    let branches = br(term)?;
    let nodes = first_nodes(term)?;
    let joints = joints(term)?;
    let mut result = diagonal(0, trunk)?.columns;
    for (index, branch) in branches.iter().enumerate() {
        if index >= nodes.len() || index >= joints.len() {
            return Err(internal("the branch decomposition is inconsistent with FirstNodes and Joints"));
        }
        let target = nodes[index];
        // n_J is -1 when the branch starts with a zero row-1 entry; otherwise it
        // is the unique row-1 `<Next_M` predecessor of the branch head.
        let n = if branch.columns[0][1] == 0 {
            None
        } else {
            Some(
                parent1(columns, target)
                    .ok_or_else(|| internal("a branch with positive row-1 entry has no row-1 <Next predecessor"))?,
            )
        };
        let exponent = i64::try_from(joints[index]).map_err(|_| internal("a joint index does not fit i64"))?
            - n.map_or(-1, |value| value as i64);
        if exponent < 0 {
            return Err(internal("Joints(M)_J is smaller than n_J, so IncrFirst is not defined"));
        }

        // N_J starts with (M_{0,0} + Joints(M)_J + 1, M_{1,0} + n_J + 1).
        let row1 = n.map_or(0u64, |value| value as u64 + 1);
        let head = [add(columns[0][0], joints[index] as u64 + 1)?, add(columns[0][1], row1)?];
        let mut nj = Vec::with_capacity(branch.columns.len());
        nj.push(head);
        nj.extend_from_slice(&derp(branch));
        let reduced = reduce(&Pss { columns: nj })?;
        result.extend(incr_first_power(&reduced, exponent as u64)?.columns);
    }
    Ok(Pss { columns: result })
}

fn reduce_shifted_monomial(term: &Pss) -> Result<Pss> {
    let columns = &term.columns;
    if columns[0][1] == 0 {
        // M_{1,0} = 0: shift every row-0 entry down by M_{0,0}.
        let offset = u64::from(columns[0][0]);
        let shifted = columns.iter().map(|column| Ok([sub(column[0], offset)?, column[1]])).collect::<Result<Vec<_>>>()?;
        return reduce(&Pss { columns: shifted });
    }

    // M_{1,0} > 0: prepend the diagonal below the first row-1 entry, increment
    // the whole term, reduce, then inspect the suffix from index M_{1,0}.
    let shift = u64::from(columns[0][1]);
    let mut prefixed = diagonal(0, (shift - 1) as usize)?.columns;
    prefixed.extend(incr_first_power(term, shift)?.columns);
    let reduced = reduce(&Pss { columns: prefixed })?;
    let Some(last_reduced) = reduced.columns.len().checked_sub(1) else {
        return Err(internal("the reduction of a nonempty term is empty"));
    };
    let start = shift as usize;
    if start > last_reduced {
        // Clause 2.3.2.2.3: the suffix is empty, so Red(M) := M.
        return Ok(term.clone());
    }

    let suffix = Pss { columns: reduced.columns[start..].to_vec() };
    if !is_monomial(&suffix) {
        // Clause 2.3.2.2.2: the suffix is not monomial, so Red(M) := M.
        return Ok(term.clone());
    }

    let lower = reduced.columns[start][0];
    let upper = reduced.columns[start][1];
    let mut result = Vec::with_capacity(suffix.columns.len());
    for column in &suffix.columns {
        let base = u64::from(column[0])
            .checked_sub(u64::from(lower))
            .ok_or_else(|| internal("the reduced suffix is not ordered by row 0"))?;
        result.push([add_u32(base, u64::from(upper))?, column[1]]);
    }
    Ok(Pss { columns: result })
}

/// `IncrFirst^k`: applies the row-0 increment `k` times.
fn incr_first_power(term: &Pss, power: u64) -> Result<Pss> {
    let mut columns = Vec::with_capacity(term.columns.len());
    for column in &term.columns {
        columns.push([add(column[0], power)?, column[1]]);
    }
    Ok(Pss { columns })
}

/// `((j, j))_{j=start}^{end}`: a diagonal block, empty when `start > end`.
fn diagonal(start: u64, end: usize) -> Result<Pss> {
    let end = end as u64;
    if start > end {
        return Ok(Pss { columns: Vec::new() });
    }
    let length = usize::try_from(end - start + 1).map_err(|_| internal("a diagonal block is too long"))?;
    let mut columns = Vec::with_capacity(length);
    for offset in 0..length {
        let value = u32::try_from(start + offset as u64)
            .map_err(|_| GogError::new(ErrorCode::PssTooLarge, "a diagonal entry exceeds the u32 range"))?;
        columns.push([value, value]);
    }
    Ok(Pss { columns })
}

fn add(base: u32, delta: u64) -> Result<u32> {
    add_u32(u64::from(base), delta)
}

fn add_u32(base: u64, delta: u64) -> Result<u32> {
    let sum = base
        .checked_add(delta)
        .filter(|value| *value <= u64::from(u32::MAX))
        .ok_or_else(|| GogError::new(ErrorCode::PssTooLarge, "a reduced entry exceeds the u32 range"))?;
    u32::try_from(sum).map_err(|_| GogError::new(ErrorCode::PssTooLarge, "a reduced entry exceeds the u32 range"))
}

fn sub(base: u32, delta: u64) -> Result<u32> {
    let value =
        u64::from(base).checked_sub(delta).ok_or_else(|| internal("a reduction shift would make a row-0 entry negative"))?;
    u32::try_from(value).map_err(|_| internal("a shifted row-0 entry does not fit u32"))
}

fn internal(detail: impl Into<String>) -> GogError {
    GogError::new(ErrorCode::Internal, detail)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pss::{FsOutcome, expand};
    use crate::pss_structure::{incr_first, pred};
    use googology_types::budget::Budget;

    fn term(columns: &[[u32; 2]]) -> Pss {
        Pss { columns: columns.to_vec() }
    }

    fn reduced(text: &str) -> Pss {
        crate::pss::parse(text).expect("the sample must be a reduced pair sequence")
    }

    /// Every pair sequence of length `1..=max_len` with entries in `0..=max_entry`.
    fn all_terms(max_len: usize, max_entry: u32) -> Vec<Pss> {
        let alphabet: Vec<[u32; 2]> = (0..=max_entry).flat_map(|row0| (0..=max_entry).map(move |row1| [row0, row1])).collect();
        let mut terms = Vec::new();
        let mut level: Vec<Vec<[u32; 2]>> = vec![Vec::new()];
        for _ in 0..max_len {
            let mut next = Vec::new();
            for prefix in &level {
                for column in &alphabet {
                    let mut columns = prefix.clone();
                    columns.push(*column);
                    next.push(columns);
                }
            }
            terms.extend(next.iter().map(|columns| Pss { columns: columns.clone() }));
            level = next;
        }
        terms
    }

    #[test]
    fn zero_terms_are_normalized_to_the_zero_column() {
        assert_eq!(red(&term(&[[5, 0]])).expect("Red is total"), Pss::zero());
        assert_eq!(red(&term(&[[0, 0]])).expect("Red is total"), Pss::zero());
    }

    #[test]
    fn single_column_monomials_become_diagonals() {
        assert_eq!(red(&term(&[[0, 1]])).expect("Red is total"), term(&[[1, 1]]));
        assert_eq!(red(&term(&[[2, 3]])).expect("Red is total"), term(&[[3, 3]]));
    }

    #[test]
    fn a_branch_head_is_reduced_to_its_trunk_column() {
        assert_eq!(red(&term(&[[0, 0], [2, 0]])).expect("Red is total"), term(&[[0, 0], [1, 0]]));
    }

    #[test]
    fn reduced_terms_are_fixed_points() {
        for sample in ["(0,0)", "(0,0)(1,1)", "(0,0)(1,1)(2,2)", "(0,0)(1,1)(2,1)", "(0,0)(1,1)(0,0)"] {
            let parsed = reduced(sample);
            assert_eq!(red(&parsed).expect("Red is total"), parsed, "`{sample}` must be a fixed point");
        }
    }

    #[test]
    fn the_source_idempotence_claim_fails_on_a_degenerate_term() {
        // Section 6.5 states Red^2 = Red and Im(Red) = RTPS for every term of
        // TPS. The literal recursion does not achieve that on terms whose new
        // root column cannot be reached from the previous root: the first pass
        // keeps the row-0 jump, so the result is not reduced.
        let sample = term(&[[0, 0], [0, 2]]);
        let once = red(&sample).expect("Red is total");
        assert_eq!(once, term(&[[0, 0], [2, 2]]));
        assert!(!once.is_reduced());
        assert_eq!(red(&once).expect("Red is total"), term(&[[0, 0], [1, 1]]));
    }

    #[test]
    fn red_obeys_the_verified_invariants_on_small_terms() {
        for original in all_terms(4, 2) {
            let context = original.display();
            let reduced = red(&original).unwrap_or_else(|error| panic!("Red failed on `{context}`: {error}"));

            assert_eq!(
                reduced.columns.len(),
                original.columns.len(),
                "Lng is not preserved on `{context}`: got `{}`",
                reduced.display()
            );
            assert_eq!(is_zero_term(&reduced), is_zero_term(&original), "zero-ness changed on `{context}`");
            assert_eq!(
                red(&pred(&original)).expect("Red is total"),
                pred(&reduced),
                "Red does not commute with Pred on `{context}`"
            );
            assert_eq!(
                red(&incr_first(&original).expect("small entries are representable")).expect("Red is total"),
                reduced,
                "Red is not IncrFirst-invariant on `{context}`"
            );
            assert_eq!(
                reduced == original,
                original.is_reduced(),
                "the fixed points of Red must be exactly the reduced terms: `{context}` maps to `{}`",
                reduced.display()
            );

            // On the sampled domain one further application always reaches a
            // reduced fixed point. This is a finite observation, not a source
            // theorem: the idempotence claim above already fails in general.
            let mut current = original.clone();
            let mut steps = 0usize;
            while !current.is_reduced() {
                current = red(&current).expect("Red is total");
                steps += 1;
                assert!(steps <= 2, "iterated Red did not reach a reduced fixed point from `{context}`");
            }
            assert_eq!(red(&current).expect("Red is total"), current);
        }
    }

    #[test]
    fn the_fundamental_sequence_of_a_reduced_term_is_reduced() {
        for original in all_terms(4, 2) {
            if !original.is_reduced() {
                continue;
            }
            for index in 0..2u64 {
                let mut budget = Budget::new(1_000_000);
                let mut trace = Vec::new();
                if let FsOutcome::Expanded(next) =
                    expand(&original, index, &mut budget, &mut trace).expect("a pair sequence expands")
                {
                    assert!(next.is_reduced(), "`{}[{}]` is not reduced: `{}`", original.display(), index, next.display());
                }
            }
        }
    }
}
