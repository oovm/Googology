import GoogologyProofs.Y.One.ScopeLimit

noncomputable section
namespace Googology.Y.One.Scope
open Nest Ribbon Prime Graft Triangle Ordinal Double

def suffix4 (d) := (List.range (d+1)).map (fun i => 4+2*i)

theorem split_row (d) : Even.branch d = [1,3,2,5] ++ suffix4 d := rfl

theorem to_five (d) : Standard (Even.branch d ++ [5]) := by
  have h : Standard (Even.branch d ++ [6+2*d]) := by
    have a : Standard (Even.branch (d+1)) := (Even.child (d+1)).property
    rwa [Even.branch,Even.next,← List.append_assoc,show 4+2*(d+1) = 6+2*d by omega] at a
  have go (n) (g : Standard (Even.branch d ++ [5+n])) : Standard (Even.branch d ++ [5]) := by
    induction n with
    | zero => exact g
    | succ n ih =>
      apply ih
      rw [show 5+n = 4+n+1 by omega]
      exact lower_last (w := Even.branch d) (k := 4+n) (by rw [show 4+n+2 = 5+(n+1) by omega];exact g)
  exact go (1+2*d) (by rw [show 5+(1+2*d) = 6+2*d by omega];exact h)

theorem duplicate (d) : Standard (Even.branch d ++ suffix4 d) := by
  have r : Batch.Rooted (suffix4 d) 4 := by
    refine ⟨by decide,by simp [suffix4,List.range_succ_eq_map],fun i l h => ?_⟩
    simp only [suffix4,List.length_map,List.length_range] at h
    simp [suffix4,List.getElem?_range h];omega
  refine .next (to_five d) ⟨1,by simp,?_⟩
  rw [split_row]
  simpa only [copies,List.append_assoc] using Batch.repeat_eq r [1,3,2,5] 1

theorem between_standard (d) : Standard (Even.branch (d+1) ++ [4,6]) := by
  apply prefix_standard (duplicate (d+1))
  have f : [4,6] <+: suffix4 (d+1) := by
    unfold suffix4
    rw [show d+1+1 = 2+d by omega,List.range_add,List.map_append]
    exact ⟨_,rfl⟩
  obtain ⟨v,e⟩ := f
  exact ⟨v,by rw [List.append_assoc,e]⟩

def between (d : ℕ) : State := ⟨⟨_,between_standard d⟩,by
  refine ⟨by simp,fun i l h => ?_⟩
  change i < (Even.branch (d+1) ++ [4,6]).length at h
  change 1 < (Even.branch (d+1) ++ [4,6])[i]?.getD 1
  by_cases e : i < (Even.branch (d+1)).length
  · rw [List.getElem?_append_left e];exact (node (d+1)).property.2 _ l e
  rw [List.getElem?_append_right (le_of_not_gt e)]
  rw [List.length_append] at h
  change i < (Even.branch (d+1)).length+2 at h
  rcases (show i-(Even.branch (d+1)).length = 0 ∨ i-(Even.branch (d+1)).length = 1 by omega) with u | u <;>
    rw [u] <;> decide⟩

theorem lt_next (d) : WordLt (between d).val (Even.child (d+2)) := by
  change Even.branch (d+1) ++ [4,6] < [1,3] ++ Even.row (d+1+1)
  rw [Even.next,← List.append_assoc]
  change Even.branch (d+1) ++ [4,6] < Even.branch (d+1) ++ [4+2*(d+1+1)]
  induction Even.branch (d+1) with
  | nil => exact List.Lex.rel (by omega)
  | cons _ _ ih => exact List.Lex.cons ih

theorem between_rank (d) : ∃ a : Acc program.Step (between d).val,
    before a = Zeta.bound (mark (d+1)) := by
  have g : Batch.Factor (block 0 (odds (d+1) ++ [1,3])) (weight (Zeta.bound (mark (d+1)))) :=
    (Zeta.advance (holds (d+1)) native).2 0
  have e : word (between d) = [1,3] ++ block 0 (odds (d+1) ++ [1,3]) := by
    change ([1,3] ++ Even.row (d+1)) ++ [4,6] = _
    rw [row_eq,Ribbon.join,List.append_assoc];rfl
  rw [weight,Nest.absorb (Zeta.above _) (by
    have h := omega0_opow_epsilon (Zeta.bound (mark (d+1)));rwa [Zeta.fixed] at h)] at g
  simpa only [Zeta.fixed] using Band.apply_factor (z := between d) g (Nest.index_le.trans_lt (Zeta.above _)) e

end Googology.Y.One.Scope
