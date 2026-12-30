import GoogologyProofs.GrahamCube.Conditional109
import Lean.Util.CollectAxioms

open GoogologyProofs.GrahamCube.Grid

open Lean in
run_cmd do
  let targets : Array Name := #[
    ``Weights.support, ``Weights.contradiction, ``Weights.match109, ``force109, ``bound109
  ]
  for decl in targets do
    for dep in ← collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError m!"{decl} depends on unexpected axiom {dep}"
  logInfo m!"Audited {targets.size} conditional grid declarations"

#print ProfileBounds
#check bound109
#print axioms bound109
