import GoogologyProofs.Y.One.Stride

noncomputable section
namespace Googology.Y.One.Stride
open Ribbon Tower Prime Graft Triangle Ordinal Double

theorem limit (a : Acc program.Step top) :
    before a = ⨆ d, before (a.inv (show program.Step (child d) top from ⟨d,step d⟩)) := by
  let c (d) := a.inv (show program.Step (child d) top from ⟨d,step d⟩)
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,e⟩
    have id : y = child d := Offset.unique e (step d)
    subst y
    have h : WordLt (child d) (child (d+1)) := by
      change branch d < branch d ++ triple (d+1)
      have ext (w : List ℕ) : w < w ++ triple (d+1) := by
        induction w with
        | nil => exact List.Lex.nil
        | cons i w ih => exact List.Lex.cons ih
      exact ext _
    exact (Offset.rank_lt (c d) (c (d+1)) h).trans_le (Ordinal.le_iSup (fun j => before (c j)) (d+1))
  · exact Ordinal.iSup_le fun d => (Offset.rank_lt (c d) a (One.sound ⟨d,step d⟩)).le

theorem add_multiple : Adds [1,2,5,2] (H * ω) := by
  refine repeat_index (w := [1,2,5]) ?_ add_height
  intro k
  refine ⟨by omega,?_,fun i l h => ?_⟩
  · simp [Ribbon.moved];omega
  · change i < 3 at h
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> simp [Ribbon.moved] <;> omega

theorem standard_five : Standard [1,3,2,5,4,5,8,5] := by
  have h : Standard [1,3,2,5,4,5,8,7] := (child 1).property
  have u : Standard [1,3,2,5,4,5,8,6] := lower_last (w := [1,3,2,5,4,5,8]) h
  exact lower_last (w := [1,3,2,5,4,5,8]) u

def endpoint : State := ⟨⟨_,standard_five⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 8 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem rank : ∃ a : Acc program.Step endpoint.val, before a = epsilon (zeroIndex+H*ω) := by
  have c : Carries [1,2,5,2] (H*ω) := by simpa only [List.nil_append,zero_add] using add_multiple empty
  exact Band.apply_factor (c.2 0) (lt_add_of_pos_right _ (mul_pos Double.positive omega0_pos)) rfl

theorem accessible : Acc program.Step endpoint.val := rank.choose

theorem exact_rank : before accessible = epsilon (zeroIndex+H*ω) := rank.choose_spec

theorem exact_index : index endpoint accessible = epsilon (zeroIndex+H*ω) := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ index endpoint accessible = ω ^ epsilon (zeroIndex+H*ω)
  rw [← power endpoint accessible,exact_rank,omega0_opow_epsilon]

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,5,8,5]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = endpoint.val from Subtype.ext e];exact accessible

theorem lower_bound (wf : program.Terminates) :
    epsilon (zeroIndex+H*ω+1) ≤ One.limit wf := by
  let _ := ordered wf
  have eq : One.rank wf endpoint.val = epsilon (zeroIndex+H*ω) := by
    rw [One.exact_rank,← type_subrel];exact exact_rank
  have h : epsilon (zeroIndex+H*ω) < One.limit wf := by
    rw [← eq,One.exact_rank];exact typein_lt_type _ _
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  rw [← e] at h ⊢
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp h))

end Googology.Y.One.Stride
