import GoogologyProofs
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let targets : Array Name := #[
    ``Googology.VM.covers_iff_paths,
    ``Googology.VM.covers_iff_rank,
    ``Googology.VM.rank_le,
    ``Googology.Calibration.orderType,
    ``Googology.Cantor.orderType,
    ``Googology.Veblen.orderType,
    ``Googology.Madore.psi_zero,
    ``Googology.Growth.Nested.active_type,
    ``Googology.Growth.Conway.ordinal_bound,
    ``Googology.BM4.below_seed_iff,
    ``Googology.BM4.rowType_diagonal,
    ``Googology.BM4.rowType_strict,
    ``Googology.BM4.full_eq_sup,
    ``Googology.BM4.OneRow.reads_iff_rank,
    ``Googology.BM4.OneRow.diagonal_rank,
    ``Googology.BM4.OneRow.rowType_one,
    ``Googology.BM4.Room.start,
    ``Googology.BM4.smaller,
    ``Googology.BM4.terminates,
    ``Googology.BM4.comparable,
    ``Googology.BM4.rank_exact,
    ``Googology.BM4.diagonal_shape,
    ``Googology.BM4.diagonal_digit,
    ``Googology.BM4.digit_order,
    ``Googology.BM4.matrix_injective,
    ``Googology.BM4.Cuts.increasing,
    ``Googology.BM4.Cuts.limit,
    ``Googology.BM4.Cuts.point_digits,
    ``Googology.BM4.Cuts.strata,
    ``Googology.BM4.Cuts.fragment_iff,
    ``Googology.BM4.Cuts.fragment_type,
    ``Googology.Y.Zero.seed_word,
    ``Googology.Y.Zero.step_lt,
    ``Googology.Y.Zero.word_order,
    ``Googology.Y.Zero.faithful,
    ``Googology.Y.Zero.limit,
    ``Googology.Y.Zero.boundary_rank,
    ``Googology.Y.Zero.diagonal_limit,
    ``Googology.Y.Zero.isLimit,
    ``Googology.Y.Zero.epsilon_cut,
    ``Googology.Y.Flat.root_unique,
    ``Googology.Y.Flat.commute,
    ``Googology.Y.Flat.generated_iff,
    ``Googology.Y.Flat.terminates,
    ``Googology.Y.Flat.limit,
    ``Googology.Y.Exhaustion.wellFounded,
    ``Googology.Y.Exhaustion.terminates,
    ``Googology.Y.Exhaustion.limit,
    ``Googology.Y.Exhaustion.isLimit,
    ``Googology.Y.Flat.sound,
    ``Googology.Y.Lift.double_eq,
    ``Googology.Y.Lift.increasing,
    ``Googology.Y.Lift.flat_lt,
    ``Googology.Y.Lift.reflects,
    ``Googology.Y.Lift.segment_type,
    ``Googology.Y.Lift.reachable,
    ``Googology.Y.Lift.lower
  ]
  for decl in targets do
    let deps ← collectAxioms decl
    for dep in deps do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError m!"{decl} depends on unexpected axiom {dep}"
    logInfo m!"{decl}: {deps}"
  logInfo m!"Audited {targets.size} declarations"
