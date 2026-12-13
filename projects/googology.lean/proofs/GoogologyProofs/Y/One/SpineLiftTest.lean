import GoogologyProofs.Y.One.SpineLiftChain

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ}

def LiftPassCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  ReplayCandidate x i r ∧ ∀ time tail, TailChain x 3 time tail → LiftChain x i r time tail

theorem Cut.lift_pass_candidate (c : Cut x i r) : LiftPassCandidate x i r :=
  ⟨c.replay_candidate,fun _ _ => c.lift_chain⟩

theorem lift_pass_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ LiftPassCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => replay_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.lift_pass_candidate⟩

theorem lift_pass_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ LiftPassCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => replay_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
      fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.lift_pass_candidate⟩

end Googology.Y.One.Spine
