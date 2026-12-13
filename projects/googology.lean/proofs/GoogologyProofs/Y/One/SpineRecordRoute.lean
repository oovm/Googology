import GoogologyProofs.Y.One.SpineBranchTo

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l n h : ℕ} {p q v : Word}

theorem Trace.steps_to (t : Trace x i r) (le : n ≤ h) (last : machine.Step v (x h)) :
    machine.Steps v (x n) := by
  induction le using Nat.decreasingInduction with
  | self => exact .single last
  | of_succ j _ ih => exact ih.tail (t.step j)

/-- The next permanent choice can be reached before the very next
outer visit. Only the final instruction differs from the critical run.
Inserting the intervening history then restores the exact critical state. -/
theorem Consecutive.route (pair : Consecutive i time tail k l)
    (cut : Cut x i r) (chain : TailChain x a time tail)
    (old : AtContext x time tail a (k+1) p) (new : AtContext x time tail a (l+1) q) :
    ∃ w : Word, ∃ h j, w.length+1 = offset i time tail l ∧
      StablePrefix tail (w ++ [r (time l)-1]) ∧
      time k < h ∧ h < time (k+1) ∧
      (j < i h ∨ (j = i h ∧ r (time l) < r h)) ∧
      machine.exec (x h) (j,r (time l)) (p ++ (a :: w) ++ [r (time l)]) ∧
      machine.Steps (p ++ (a :: w) ++ [r (time l)]) (x (time k+1)) ∧
      Ready (p ++ (a :: w) ++ [r (time l)]) ∧
      x (time l+1) = q ++ (a :: w) ++ [r (time l)] := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have h := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at h;omega
  have pos := Nat.zero_lt_of_lt lo
  obtain ⟨w,pre,size,out⟩ := new.outgoing chain cut.trace seed pos pair.last
  obtain ⟨s,_,len,beginAt⟩ := old.outgoing chain cut.trace seed pos pair.first
  obtain ⟨z,y,sz,sub,_,_,_,fixed⟩ := chain.final_digit cut.trace seed pos pair.last
  have eq := (shorter_prefix ((show z <+: z ++ [y] from ⟨_,rfl⟩).trans sub) pre
    (by omega)).eq_of_length (by omega)
  subst z
  obtain ⟨f,first⟩ := chain.context 0
  have base := (chain.padding cut.trace seed lo first old).1.shrink (Nat.zero_le _)
  have ok := pair.right_choice chain cut.trace seed lo old base
  obtain ⟨_,_,id,ne,_⟩ := base
  have single := old.single cut.trace seed (by rw [id];simp [ne])
  obtain ⟨_,ready⟩ := ok.start cut chain old pair.later pair.last single pre size
  rw [← List.cons_append,← List.append_assoc] at ready out
  have start : (x (time k+1)).dropLast.length < (p ++ a :: w).length := by
    rw [beginAt,← List.cons_append,← List.append_assoc,List.dropLast_concat]
    have := pair.first _ pair.later
    simp only [List.length_append,List.length_cons];omega
  have last : p ++ a :: w <+: (x (time (k+1))).dropLast := by
    obtain ⟨u,eu⟩ := pair.prefix chain cut.trace seed pos pre size
    rw [show x (time (k+1)) = _ from old,List.dropLast_concat]
    exact ⟨u,by simp [eu]⟩
  have large := cut.final_gap chain pair.last
  obtain ⟨h,j,after,before,lt,op⟩ := cut.branch_to
    (chain.rises (Nat.lt_succ_self k)) start last (by omega) ready
  exact ⟨w,h,j,size,⟨l+1,fixed⟩,after,before,lt,op,cut.trace.steps_to after ⟨_,op⟩,ready,out⟩

end Googology.Y.One.Spine
