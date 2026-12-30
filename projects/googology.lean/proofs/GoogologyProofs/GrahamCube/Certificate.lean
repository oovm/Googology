import GoogologyProofs.GrahamCube.Replay

/-! Adam Henriksson, Zenodo 25009523, v1. Slice.res is a conversion of the
rectangle witnesses and the reverse unit propagation trace into resolution.
The last theorem must have both masks zero. See README.md for the format. -/

namespace GoogologyProofs.GrahamCube.Slice

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <| replay (include_str "Slice.res")

theorem noAvoid (v : Nat → Bool) (h : Avoids v) : False :=
  empty v (Step.c9600 v h)

end GoogologyProofs.GrahamCube.Slice
