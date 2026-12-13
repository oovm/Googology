import GoogologyProofs.Y.One.ScopeBetween

noncomputable section
namespace Googology.Y.One.Scope
open Nest Ribbon Prime Graft Triangle Ordinal Double

theorem interleave (d : ℕ) :
    weight (mark (d+1)) ≤ Zeta.bound (mark (d+1)) ∧
      Zeta.bound (mark (d+1)) < weight (mark (d+2)) := by
  refine ⟨(Zeta.mono (Zeta.greater _).le).trans_eq (Zeta.weight_eq _),?_⟩
  obtain ⟨a,e⟩ := between_rank d
  exact e.symm.trans_lt ((Offset.rank_lt a (child_acc (d+2)) (lt_next d)).trans_eq (rank_child (d+1)))

theorem cofinal : height = ⨆ d, Zeta.bound (mark (d+1)) := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => (interleave (d+1)).1.trans
      (Ordinal.le_iSup (fun i => Zeta.bound (mark (i+1))) (d+1))
  · exact Ordinal.iSup_le fun d => (interleave d).2.le.trans
      (Ordinal.le_iSup (fun i => weight (mark (i+2))) d)

theorem fixed : epsilon height = height := by
  rw [cofinal]
  have h : epsilon (⨆ d, Zeta.bound (mark (d+1))) = ⨆ d, epsilon (Zeta.bound (mark (d+1))) :=
    normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
  simpa only [Zeta.fixed] using h

theorem strict : Zeta.limit < height := by
  have h : WordLt Zeta.endpoint.val Even.top := by
    change [1,3,2,5,4,6,5] < [1,3,2,5,4,7]
    decide
  exact Zeta.exact_rank.symm.trans_lt ((Offset.rank_lt _ accessible h).trans_eq exact_rank)

theorem lower_bound (wf : program.Terminates) : epsilon (height+1) ≤ One.limit wf := by
  let _ := ordered wf
  have eq : One.rank wf Even.top = height := by
    rw [One.exact_rank,← type_subrel];exact exact_rank
  have h : epsilon height < One.limit wf := by
    rw [fixed,← eq,One.exact_rank];exact typein_lt_type _ _
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  rw [← e] at h ⊢
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp h))

end Googology.Y.One.Scope
