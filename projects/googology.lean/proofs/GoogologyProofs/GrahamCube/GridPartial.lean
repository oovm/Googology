import GoogologyProofs.GrahamCube.GridCase2
import GoogologyProofs.GrahamCube.GridCase3
import GoogologyProofs.GrahamCube.GridSeeds
import GoogologyProofs.GrahamCube.GridMerge

namespace GoogologyProofs.GrahamCube.Grid

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM do
  closeCase 2
  closeCase 3

/-- In a maximal counterexample all four inner axes must have one colour. -/
theorem only_four (f : Paint) (h : Best f) : Axes (value f lookup) 4 := by
  rcases cases_of_masks (value f lookup) (Seed.c4944 f h) (Seed.c4943 f h)
      (Seed.c4942 f h) (Seed.c4756 f h) with a|a|a
  · exact False.elim (Case2.excluded f h a)
  · exact False.elim (Case3.excluded f h a)
  · exact a

end GoogologyProofs.GrahamCube.Grid
