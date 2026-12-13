import GoogologyProofs.Y.One.SpineForkUniform

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {f : Word} {a : ℕ}

/-- The choice of the plan precedes both the old visit and the
choice of a source generating the limiting stream there. -/
def SharedProbes (x : ℕ → Word) (a : ℕ) (time : ℕ → ℕ) (tail : ℕ → Word) (f : Word) : Prop :=
  ∃ q < f.length, ∃ d row, 0 < d+row ∧ (initial f).value q + d + row + 1 ≤ a ∧
    ∀ k p, AtContext x time tail a k p → ∀ w, Node w →
      FollowsStream (p ++ [a]) tail w → ProbePlan w q d row

theorem UniformRestarts.probes (h : UniformRestarts x a time tail f) :
    SharedProbes x a time tail f := by
  obtain ⟨q,left,d,row,cost,budget,rep⟩ := h
  refine ⟨q,left,d,row,cost,budget,fun k p ctx w g follows c => ?_⟩
  obtain ⟨z,b,t,len,_,st,_,all⟩ := rep (w.length+c)
  have stage := st.sub (show z ++ [b] <+: z ++ b :: t from ⟨t,by simp⟩)
  obtain ⟨j,pos,eq,size,digitEq⟩ := follows.digit_at g.std g.active stage
    (by rw [List.length_append];omega)
  rw [List.length_append] at size
  obtain ⟨leg,plan⟩ := all k p ctx
  refine ⟨j,by omega,?_,?_,?_⟩
  · rw [eq,digitEq];simpa using leg
  · exact fun valid => (Nat.lt_succ_self _).not_ge (maximal g.std g.active pos valid)
  · rw [eq,digitEq];simpa using plan

def ForkCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  ParentCandidate x i r ∧ ∀ a time tail, TailChain x a time tail →
    ∀ f, AtContext x time tail a 0 f →
      UniformRestarts x a time tail f ∧ SharedProbes x a time tail f

theorem Cut.fork_candidate (cut : Cut x i r) : ForkCandidate x i r := by
  refine ⟨cut.shield_candidate.parents,fun _ _ _ chain _ first => ?_⟩
  have u := cut.uniform_restarts chain first
  exact ⟨u,u.probes⟩

theorem fork_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ ForkCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => parent_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.fork_candidate⟩

theorem fork_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ ForkCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => parent_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
      fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.fork_candidate⟩

end Googology.Y.One.Spine
