import GoogologyProofs.Y.One.SpineReplayChain

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a m : ℕ}

/-- The ordered failures have to occur on the same trace as the
fixed barriers, including for the closest supported missing level. -/
theorem Cut.nearest_passage (c : Cut x i r) (missing : Missing x a m)
    (lo : 2 < a) (many : Often (Settles x (a+1))) :
    ∃ time tail, m ≤ time 0 ∧ TailChain x (a+1) time tail ∧
      PassageLaw x i r time tail (a+1) ∧ BlockEcho tail (a+1) ∧ HighExcursions tail ∧
      ∀ k p, AtContext x time tail (a+1) k p → ∃ u y l, Barrier (p ++ [a+1]) tail u y l := by
  obtain ⟨time,tail,late,chain,echo,rise,fixed⟩ := c.nearest_echo missing lo many
  obtain ⟨p,first⟩ := chain.context 0
  have anchor := c.frontier_anchor chain first (missing _ late).1 lo
  exact ⟨time,tail,late,chain,c.passage_law chain first anchor,echo,rise,fixed⟩

def ReplayCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  SeamCandidate x i r ∧ ∀ a time tail, TailChain x a time tail →
    ∀ f, AtContext x time tail a 0 f → NearAnchor f a → PassageLaw x i r time tail a

theorem Cut.replay_candidate (c : Cut x i r) : ReplayCandidate x i r :=
  ⟨c.seam_candidate,fun _ _ _ chain _ first anchor => c.passage_law chain first anchor⟩

theorem replay_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ ReplayCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => seam_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.replay_candidate⟩

theorem replay_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ ReplayCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => seam_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
      fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.replay_candidate⟩

end Googology.Y.One.Spine
