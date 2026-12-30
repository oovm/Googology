import GoogologyProofs.GrahamCube.Eight
import Lean.Util.CollectAxioms

open GoogologyProofs.GrahamCube.Grid

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
open Lean in
run_cmd do
  let targets : Array Name := #[
    ``four, ``grid, ``Match.aligned, ``transfer, ``budget_lt, ``minimum_lt,
    ``normalize, ``rectangle, ``symmetry, ``cases_of_masks, ``only_four,
    ``Tail.dir_card, ``Tail.read_eq, ``Tail.four, ``Tail.match191, ``Tail.short_diff,
    ``Tail.transfer191, ``Tail.B_lt, ``Tail.minimum191,
    ``Case4.excluded, ``nine_one, ``explicit_bound, ``bound191, ``eight
  ]
  for decl in targets do
    for dep in ← collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError m!"{decl} depends on unexpected axiom {dep}"
  logInfo m!"Audited {targets.size} asymmetric grid declarations"

#check nine_one
#check explicit_bound
#check bound191
#check eight
#print axioms bound191
#print axioms eight
