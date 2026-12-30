import GoogologyProofs.GrahamCube
import Lean.Util.CollectAxioms

open GoogologyProofs.GrahamCube

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let targets : Array Name := #[
    ``Box.distinct, ``Box.coplanar, ``Coplanar.boxes, ``hasPlane_iff_boxes,
    ``Slice.resolve, ``Slice.seed, ``Slice.noAvoid, ``Slice.orbit_plane, ``Slice.valid_box,
    ``Slice.factor, ``Slice.local_ten, ``Slice.ten, ``three_swaps,
    ``nine_undirected, ``nine_invariant, ``schur_four, ``nine_avoids,
    ``translation_lower, ``seven, ``translation_threshold, ``direction_gap,
    ``Schur.five, ``Schur.nine_vertices, ``Schur.symmetric_ten, ``threshold, ``perm_threshold
  ]
  for decl in targets do
    for dep in ← collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError m!"{decl} depends on unexpected axiom {dep}"
  logInfo m!"Audited {targets.size} Graham cube declarations"

#print axioms Slice.noAvoid
#print axioms Schur.symmetric_ten
#print axioms threshold
#print axioms translation_threshold
#check translation_threshold
#check threshold
#check perm_threshold
#check Schur.nine_vertices
