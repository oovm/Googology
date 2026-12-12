import GoogologyProofs.Y.One.Seeds
import GoogologyProofs.Y.Lift

namespace Googology.Y.One
open BM4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def middle := initial [1,2,4]

private theorem staircase_diagram : Zero.Same (middle.diagram 2) (grow (seed 2)) := by
  refine ⟨by rfl,?_⟩
  intro i hi
  change i < 3 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact ⟨by decide +kernel,fun r u => (Nat.not_lt_zero _ u).elim⟩
  · refine ⟨by decide +kernel,?_⟩
    intro r u
    change r < 1 at u
    rw [show r = 0 by omega];decide +kernel
  · refine ⟨by decide +kernel,?_⟩
    intro r u
    change r < 2 at u
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide +kernel

theorem stairs (d : ℕ) : instruction [1,2,4] d = some (Flat.stair (d+1)) := by
  have cap : ∀ i, i ≤ 2 → middle.roof i = 1 := by
    intro i l
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨_,mk⟩ := seed_marked 2
  obtain ⟨_,mu,live,_⟩ := grow_marked mk (by simp [seed])
  change (resolve middle 2 d).map (emit 2 d) = _
  rw [finish (j := 1) (k := 1) (by decide +kernel) (by decide +kernel) (by decide) cap,
    (staircase_diagram.expand mu live d).words]
  exact congrArg some (Flat.stair_word (d+1))

theorem lifted_branch (d : ℕ) : instruction [1,3] d = some (Lift.branch d) := by
  have f : Lift.double = fun i => 2^i := funext Lift.double_eq
  simpa [geometric,Lift.branch,f] using seed_instruction 1 d

theorem routes : Lift.Routes raw where
  lift d := ⟨by decide,lifted_branch d⟩
  stairs d := ⟨by decide,stairs d⟩
  flat := flat_step

/-- The embedding into the generated words does not require assuming
well-foundedness of the whole target order. -/
def fromSeed (x : Lift.Index) : Lift.State raw := ⟨Lift.display x,Lift.reachable routes x⟩

theorem fromSeed_lt (x : Lift.Index) : (fromSeed x).val < [1,3] := by
  cases x with
  | inl a => exact lt_trans (Lift.flat_lt a 0) (Lift.below 0)
  | inr n => exact Lift.below n

def suborder : Lift.OrderRel ↪r Lift.Before raw where
  toFun := fromSeed
  inj' := by
    intro a b eq
    have no : ¬ Lift.OrderRel a b := fun r =>
      (Lift.reflects.mpr r).ne (congrArg Subtype.val eq)
    have rev : ¬ Lift.OrderRel b a := fun r =>
      (Lift.reflects.mpr r).ne (congrArg Subtype.val eq.symm)
    exact (inferInstance : IsWellOrder _ Lift.OrderRel).trichotomous a b no rev
  map_rel_iff' := Lift.reflects

abbrev Selected := Set.range fromSeed
abbrev Earlier (x y : Selected) := Lift.Before raw x.val y.val

noncomputable def selectedIso : Lift.OrderRel ≃r Earlier where
  toEquiv := Equiv.ofInjective fromSeed suborder.injective
  map_rel_iff' := Lift.reflects

instance : IsWellOrder Selected Earlier where
  wf := by
    apply Subrelation.wf (r := InvImage Lift.OrderRel selectedIso.symm) _
      (InvImage.wf _ (inferInstance : IsWellOrder _ Lift.OrderRel).wf)
    intro x y h
    exact selectedIso.symm.map_rel_iff.mpr h
  trichotomous x y h k := Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt k) (le_of_not_gt h)))

theorem segment : Ordinal.type Earlier = Ordinal.epsilon 0 + Ordinal.omega0 :=
  (Ordinal.type_eq.mpr ⟨selectedIso.symm⟩).trans Lift.segment_type

end Googology.Y.One
