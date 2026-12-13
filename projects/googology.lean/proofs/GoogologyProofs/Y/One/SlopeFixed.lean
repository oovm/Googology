import GoogologyProofs.Y.One.SlopeLimit

noncomputable section
namespace Googology.Y.One.Slope
open Nest Ribbon Prime Graft Triangle Ordinal Double

def tail (d) := [4] ++ copies [7] d

theorem split (d) : branch d = [1,3,2,5] ++ tail d := by
  rw [form,tail,← List.append_assoc];rfl

theorem duplicate (d) : Standard (branch d ++ tail d) := by
  have h : Standard (branch d ++ [7]) := by rw [← next];exact (child (d+1)).property
  have a := lower_last (w := branch d) (k := 4) (lower_last (w := branch d) (k := 5) h)
  have r : Batch.Rooted (tail d) 4 := by
    refine ⟨by decide,rfl,fun i l hi => ?_⟩
    cases i with
    | zero => omega
    | succ i =>
      simp [tail,sevens] at hi
      have e : i < (List.replicate (d+1) 7).length := by simp;omega
      simp [tail,sevens,List.getElem?_eq_getElem e]
  refine .next a ⟨1,by simp,?_⟩
  rw [split]
  simpa only [copies,List.append_assoc] using Batch.repeat_eq r [1,3,2,5] 1

theorem between_standard (d) : Standard (branch d ++ [4,6]) := by
  have a : Standard (branch d ++ [4] ++ [7]) := by
    apply prefix_standard (duplicate d)
    have sub : [7] <+: copies [7] d := by
      induction d with
      | zero => exact List.prefix_rfl
      | succ d _ => exact ⟨_,rfl⟩
    obtain ⟨v,e⟩ := sub
    exact ⟨v,by rw [tail,← e];simp only [List.append_assoc]⟩
  simpa [List.append_assoc] using lower_last (w := branch d ++ [4]) (k := 5) a

def between (d : ℕ) : State := ⟨⟨_,between_standard d⟩,by
  refine ⟨by simp,fun i l h => ?_⟩
  change i < (branch d ++ [4,6]).length at h
  change 1 < (branch d ++ [4,6])[i]?.getD 1
  by_cases e : i < (branch d).length
  · rw [List.getElem?_append_left e];exact (node d).property.2 _ l e
  rw [List.getElem?_append_right (le_of_not_gt e)]
  rw [List.length_append] at h
  change i < (branch d).length+2 at h
  rcases (show i-(branch d).length = 0 ∨ i-(branch d).length = 1 by omega) with u | u <;>
    rw [u] <;> decide⟩

theorem lt_next (d) : WordLt (between d).val (child (d+1)) := by
  change branch d ++ [4,6] < branch (d+1)
  rw [next]
  induction branch d with
  | nil => exact List.Lex.rel (by decide)
  | cons _ _ ih => exact List.Lex.cons ih

theorem between_rank (d) : ∃ a : Acc program.Step (between d).val,
    before a = Zeta.bound (mark d) := by
  have g : Batch.Factor (block 0 (row d ++ [1,3])) (weight (Zeta.bound (mark d))) :=
    (Zeta.advance (holds d) native).2 0
  have e : word (between d) = [1,3] ++ block 0 (row d ++ [1,3]) := by
    change ([1,3] ++ block 0 (row d)) ++ [4,6] = _
    rw [Ribbon.join,List.append_assoc];rfl
  rw [weight,Nest.absorb (Zeta.above _) (by
    have h := omega0_opow_epsilon (Zeta.bound (mark d));rwa [Zeta.fixed] at h)] at g
  simpa only [Zeta.fixed] using Band.apply_factor (z := between d) g (Nest.index_le.trans_lt (Zeta.above _)) e

theorem interleave (d : ℕ) :
    weight (mark d) ≤ Zeta.bound (mark d) ∧
      Zeta.bound (mark d) < weight (mark (d+1)) := by
  refine ⟨(Zeta.mono (Zeta.greater _).le).trans_eq (Zeta.weight_eq _),?_⟩
  obtain ⟨a,e⟩ := between_rank d
  exact e.symm.trans_lt ((Offset.rank_lt a (child_acc (d+1)) (lt_next d)).trans_eq (rank_child d))

theorem cofinal : height = ⨆ d, Zeta.bound (mark d) := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => (interleave (d+1)).1.trans
      (Ordinal.le_iSup (fun i => Zeta.bound (mark i)) (d+1))
  · exact Ordinal.iSup_le fun d => (interleave d).2.le.trans
      (Ordinal.le_iSup (fun i => weight (mark (i+1))) d)

theorem fixed : epsilon height = height := by
  rw [cofinal]
  have h : epsilon (⨆ d, Zeta.bound (mark d)) = ⨆ d, epsilon (Zeta.bound (mark d)) :=
    normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
  simpa only [Zeta.fixed] using h

theorem strict : Scope.height < height := by
  have h : WordLt Even.top top := by
    change [1,3,2,5,4,7] < [1,3,2,5,4,7,8]
    decide
  exact Scope.exact_rank.symm.trans_lt ((Offset.rank_lt _ accessible h).trans_eq exact_rank)

theorem lower_bound (wf : program.Terminates) : epsilon (height+1) ≤ One.limit wf := by
  let _ := ordered wf
  have eq : One.rank wf top = height := by
    rw [One.exact_rank,← type_subrel];exact exact_rank
  have h : epsilon height < One.limit wf := by
    rw [fixed,← eq,One.exact_rank];exact typein_lt_type _ _
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  rw [← e] at h ⊢
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp h))

end Googology.Y.One.Slope
