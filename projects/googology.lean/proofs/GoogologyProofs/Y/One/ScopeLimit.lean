import GoogologyProofs.Y.One.ScopeLevel

noncomputable section
namespace Googology.Y.One.Scope
open Nest Ribbon Prime Graft Triangle Double Ordinal

def head : State := ⟨Even.top,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 6 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> decide⟩

def node (d : ℕ) : State := ⟨Even.child d,large (legal Even.standard) head.property
  (n := 5) rfl (by decide) (Even.step d)⟩

def mark (d : ℕ) := (row_ranked d).choose

theorem holds (d B) : Holds B (odds d) (mark d) := (row_ranked d).choose_spec B

theorem raw_rank (d) : ∃ a : Acc program.Step (Even.child d),
    before a = H * weight (mark d) := by
  have f : Batch.Factor (block 0 (odds d)) (weight (mark d)) := (holds d native).2 0
  have e : word (node d) = [1,3] ++ block 0 (odds d) := by
    change [1,3] ++ Even.row d = _
    rw [row_eq]
  obtain ⟨b,g⟩ := f (p := Prime.seed 1) (z := node d) three_accessible e
  exact ⟨b,g.trans (congrArg (· * weight (mark d)) First.initial_type)⟩

theorem child_acc (d) : Acc program.Step (Even.child d) := (raw_rank d).choose

theorem accessible : Acc program.Step Even.top :=
  Even.criterion.mpr fun d => child_acc (d+2)

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,7]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = Even.top from Subtype.ext e];exact accessible

theorem rise (d) : mark d < mark (d+1) := by
  have h := Offset.rank_lt (child_acc d) (child_acc (d+1)) (Even.growing d)
  have a : before (child_acc d) = H * weight (mark d) := (raw_rank d).choose_spec
  have b : before (child_acc (d+1)) = H * weight (mark (d+1)) := (raw_rank (d+1)).choose_spec
  rw [a,b] at h
  by_contra! bad
  exact (not_lt_of_ge ((isNormal_mul_right Double.positive).monotone (Zeta.mono bad))) h

theorem rank_child (d) : before (child_acc (d+1)) = weight (mark (d+1)) := by
  have h : before (child_acc (d+1)) = H * weight (mark (d+1)) := (raw_rank (d+1)).choose_spec
  exact h.trans (Band.absorb (lt_add_of_pos_right _ (lt_of_le_of_lt bot_le (rise d))))

def height : Ordinal.{0} := ⨆ d, weight (mark (d+2))

theorem exact_rank : before accessible = height := by
  rw [Even.limit]
  exact congrArg iSup (funext fun d => rank_child (d+1))

theorem omega_fixed : ω ^ height = height := by
  unfold height
  have h : ω ^ (⨆ d, weight (mark (d+2))) = ⨆ d, ω ^ weight (mark (d+2)) :=
    (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
  simpa only [weight,omega0_opow_epsilon] using h

theorem exact_index : index head accessible = height := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  exact (power head accessible).symm.trans (exact_rank.trans omega_fixed.symm)

end Googology.Y.One.Scope
