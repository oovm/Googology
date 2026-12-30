import GoogologyProofs.GrahamCube.GridPartial
import GoogologyProofs.GrahamCube.GridCase4
import GoogologyProofs.GrahamCube.SharpMinimum

/-! Graham's original two-colour problem. The only symmetry in Forces is
exchange of endpoints of each edge. The tower starts at T(0) = 1. -/
namespace GoogologyProofs.GrahamCube.Grid

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM <| closeCase 4

/-- Four identical internal tables, nine row matches and one column match. -/
theorem nine_one : NineOne := by
  intro f h
  by_contra no
  obtain ⟨d,b⟩ := normalize h no
  exact Case4.excluded d b (only_four d b)

theorem explicit_bound : ∀ c : Coloring (Tail.B 191), Undirected c → HasPlane c :=
  Tail.force191 nine_one

/-- The explicit recurrence from the 42+149 grid, with no enumeration of projections. -/
theorem bound191 : ∃ d, Forces d ∧ (∀ k, Forces k → d ≤ k) ∧ d ≤ Tail.B 191 ∧ Tail.B 191 < tower 8 :=
  Tail.minimum191 nine_one

/-- The least forcing dimension is strictly below 2 ↑↑ 8. -/
theorem eight : ∃ d, Forces d ∧ (∀ k, Forces k → d ≤ k) ∧ d < tower 8 := by
  obtain ⟨d,h,m,u,v⟩ := bound191
  exact ⟨d,h,m,lt_of_le_of_lt u v⟩

end GoogologyProofs.GrahamCube.Grid
