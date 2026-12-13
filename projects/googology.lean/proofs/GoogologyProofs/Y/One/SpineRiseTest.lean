import GoogologyProofs.Y.One.SpineRisePeriod

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ}

/-- One sequence of consecutive visits must meet the restrictions
on all its stable prefixes and on every possible following stream. -/
def RiseCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  TransferCandidate x i r ∧
    ∀ a time tail, TailChain x a time tail →
      StableRises tail ∧ ¬PeriodicLimit tail ∧
        ∀ p w, FollowsStream p tail w → Standard w → Active w → ¬Plain w

theorem Cut.rise_candidate (c : Cut x i r) : RiseCandidate x i r := by
  obtain ⟨_,z⟩ := c.seed
  refine ⟨c.offset_candidate.transfers z,fun _ _ _ chain => ?_⟩
  have h := c.stable_rises chain
  exact ⟨h,h.aperiodic,fun _ _ => h.nonplain⟩

theorem rise_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ RiseCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => transfer_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.rise_candidate⟩

theorem rise_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ RiseCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => transfer_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
     fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.rise_candidate⟩

end Googology.Y.One.Spine
