import GoogologyProofs.Y.One.TrackRow

noncomputable section
namespace Googology.Y.One.Track
open Nest Ribbon Prime Graft Triangle Double Ordinal
open Slope (term quad point)

abbrev top := Ray.node 2 1

def head : State := ⟨top,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 6 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> decide⟩

def node (d : ℕ) : State := ⟨term d,large (legal top.property) head.property
  (n := 5) rfl (by decide) (Cascade.step 2 0 d)⟩

def mark (d : ℕ) := (ranked d).choose

theorem holds (d B) : Holds B (row 0 d) (mark d) := (ranked d).choose_spec B

theorem raw_rank (d) : ∃ a : Acc program.Step (term d),
    before a = H * weight (mark d) := by
  have f : Batch.Factor (block 0 (row 0 d)) (weight (mark d)) := (holds d native).2 0
  obtain ⟨b,g⟩ := f (p := Prime.seed 1) (z := node d) three_accessible (form d)
  exact ⟨b,g.trans (congrArg (· * weight (mark d)) First.initial_type)⟩

theorem child_acc (d) : Acc program.Step (term d) := (raw_rank d).choose

theorem accessible : Acc program.Step top :=
  (Cascade.criterion 2 0).mpr fun d => child_acc (d+1)

theorem lines (d r) : Acc program.Step (point d r) :=
  (Slope.cofinal_lines (fun _ => r)).mp accessible d

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,8]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = top from Subtype.ext e];exact accessible

theorem rise (d) : mark d < mark (d+1) := by
  have h := Offset.rank_lt (child_acc d) (child_acc (d+1)) (Cascade.rising 2 0 d)
  have a : before (child_acc d) = H * weight (mark d) := (raw_rank d).choose_spec
  have b : before (child_acc (d+1)) = H * weight (mark (d+1)) := (raw_rank (d+1)).choose_spec
  rw [a,b] at h
  by_contra! bad
  exact (not_lt_of_ge ((isNormal_mul_right Double.positive).monotone (Zeta.mono bad))) h

theorem rank_child (d) : before (child_acc (d+1)) = weight (mark (d+1)) := by
  have h : before (child_acc (d+1)) = H * weight (mark (d+1)) := (raw_rank (d+1)).choose_spec
  exact h.trans (Band.absorb (lt_add_of_pos_right _ (lt_of_le_of_lt bot_le (rise d))))

def height : Ordinal.{0} := ⨆ d, weight (mark (d+1))

theorem exact_rank : before accessible = height := by
  rw [Cascade.limit 2 0]
  exact congrArg iSup (funext fun d => rank_child d)

theorem envelope (f : ℕ → ℕ) : height = ⨆ d, before (lines d (f d)) :=
  exact_rank.symm.trans (Slope.envelope f accessible)

theorem omega_fixed : ω ^ height = height := by
  unfold height
  have h : ω ^ (⨆ d, weight (mark (d+1))) = ⨆ d, ω ^ weight (mark (d+1)) :=
    (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
  simpa only [weight,omega0_opow_epsilon] using h

theorem exact_index : index head accessible = height := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  exact (power head accessible).symm.trans (exact_rank.trans omega_fixed.symm)

end Googology.Y.One.Track
