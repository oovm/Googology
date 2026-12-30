import GoogologyProofs.Fusible.LogBounds
import Lean.Util.CollectAxioms

open Googology.Fusible Googology.Fusible.LogBounds

open Lean in
run_cmd do
  let targets : Array Name := #[
    ``logRule_unique, ``LogBounds.f_rule, ``f_eq_logarithmic, ``LogBounds.f_zero, ``LogBounds.f_one,
     ``LogBounds.integer, ``atTwo, ``atThree,
    ``amp_form, ``lowerC, ``upperC, ``lExact, ``uExact, ``two, ``twoTowers,
    ``ar_eq, ``graham_eq, ``Run.sound, ``many, ``major, ``graham_lt, ``graham64,
    ``fall, ``ra, ``rv, ``Veq, ``batch, ``omegaBatch, ``rise, ``sharp,
    ``arLo, ``arHi, ``loInt, ``upperInt, ``flatBand, ``adjacent, ``threshold,
    ``f_threshold, ``f_adjacent, ``fixedArrows, ``plain
  ]
  for decl in targets do
    for dep in ← collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError m!"{decl} depends on unexpected axiom {dep}"
  logInfo m!"Audited {targets.size} logarithmic fusible declarations"

#check LogBounds.f_rule
#check LogBounds.f_zero
#check LogBounds.f_one
#check two
#check twoTowers
#check graham64
#check f_threshold
#check plain
