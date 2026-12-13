import GoogologyProofs.Y.One.RibbonMultiply

noncomputable section
namespace Googology.Y.One.StridePower
open Ribbon Tower Prime Graft Triangle Ordinal Double

theorem standard : Standard [1,3,2,5,4,5,8,6] := by
  have h : Standard [1,3,2,5,4,5,8,7] := (Stride.child 1).property
  exact lower_last (w := [1,3,2,5,4,5,8]) h

def endpoint : State := ⟨⟨_,standard⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 8 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem rank : ∃ a : Acc program.Step endpoint.val, before a = epsilon (zeroIndex+H^ω) := by
  have c : Carries [1,2,5,3] (H^ω) := by simpa only [List.nil_append,zero_add] using add_power empty
  exact Band.apply_factor (c.2 0) (lt_add_of_pos_right _ (opow_pos ω Double.positive)) rfl

theorem accessible : Acc program.Step endpoint.val := rank.choose

theorem exact_rank : before accessible = epsilon (zeroIndex+H^ω) := rank.choose_spec

theorem exact_index : index endpoint accessible = epsilon (zeroIndex+H^ω) := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ index endpoint accessible = ω ^ epsilon (zeroIndex+H^ω)
  rw [← power endpoint accessible,exact_rank,omega0_opow_epsilon]

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,5,8,6]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = endpoint.val from Subtype.ext e];exact accessible

theorem lower_bound (wf : program.Terminates) :
    epsilon (zeroIndex+H^ω+1) ≤ One.limit wf := by
  let _ := ordered wf
  have eq : One.rank wf endpoint.val = epsilon (zeroIndex+H^ω) := by
    rw [One.exact_rank,← type_subrel];exact exact_rank
  have h : epsilon (zeroIndex+H^ω) < One.limit wf := by
    rw [← eq,One.exact_rank];exact typein_lt_type _ _
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  rw [← e] at h ⊢
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp h))

end Googology.Y.One.StridePower
