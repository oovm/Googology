import GoogologyProofs.Y.One.RibbonWord

noncomputable section
namespace Googology.Y.One.Ribbon
open Tower Prime Graft Triangle Ordinal Double

theorem lift_peak (v : List ℕ) (k) (p : List ℕ)
    (hw : Sequence.Legal (p ++ block k (v ++ [1,2,5]))) (d) :
    instruction (p ++ block k (v ++ [1,2,5])) d =
      some (p ++ block k (v ++ word (peak d))) := by
  have eq : moved k [1,2,5] = [k+4] ++ [k+2+3,k+2+6] := by
    simp [moved];omega
  rw [join,eq,← List.append_assoc] at hw ⊢
  rw [join,move_eq,← List.append_assoc]
  simpa only [List.append_assoc] using double_step (root k) (p ++ block k v) hw d

theorem add_height : Adds [1,2,5] H := by
  intro v α c
  have a : Positive [1,2,5] := by
    intro i l;change i < 3 at l
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide
  have pos := append_positive c.1 a
  refine ⟨pos,fun k => ?_⟩
  have len : (block k (v ++ [1,2,5])).length = v.length+4+1 := by simp [size]
  have big : 2 < (initial (block k (v ++ [1,2,5]))).value (v.length+4) :=
    lt_of_lt_of_le (by omega : 2 < k+4) (tall k pos _ (by omega) (by omega))
  rw [show H = ⨆ d, BM4.rowType d from Zero.Native.orderType,Ordinal.add_iSup,continuous]
  refine Acts.limit len big (fun d => block k (v ++ word (peak d))) _
    (fun p _ hw d => lift_peak v k p hw d) ?_
  intro d
  rw [← First.power_type d]
  exact (add_word (Return.below d) (First.power_acc (d+1)) c).2 k

end Googology.Y.One.Ribbon

namespace Googology.Y.One.Span
open Ribbon Tower Prime Graft Triangle Ordinal Double

def endpoint : State := ⟨⟨_,standard_eight⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 7 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem rank : ∃ a : Acc program.Step endpoint.val, before a = epsilon (zeroIndex+H) := by
  have c : Carries [1,2,5] H := by simpa only [List.nil_append,zero_add] using add_height empty
  exact Band.apply_factor (c.2 0) (lt_add_of_pos_right _ Double.positive) rfl

theorem accessible : Acc program.Step endpoint.val := rank.choose

theorem exact_rank : before accessible = epsilon (zeroIndex+H) := rank.choose_spec

theorem exact_index : index endpoint accessible = epsilon (zeroIndex+H) := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ index endpoint accessible = ω ^ epsilon (zeroIndex+H)
  rw [← power endpoint accessible,exact_rank,omega0_opow_epsilon]

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,5,8]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = endpoint.val from Subtype.ext e];exact accessible

theorem lower_bound (wf : program.Terminates) :
    epsilon (zeroIndex+H+1) ≤ One.limit wf := by
  let _ := ordered wf
  have eq : One.rank wf endpoint.val = epsilon (zeroIndex+H) := by
    rw [One.exact_rank,← type_subrel];exact exact_rank
  have h : epsilon (zeroIndex+H) < One.limit wf := by
    rw [← eq,One.exact_rank];exact typein_lt_type _ _
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  rw [← e] at h ⊢
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp h))

end Googology.Y.One.Span
