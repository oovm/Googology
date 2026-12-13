import GoogologyProofs.Y.One.SpineProbeFrontier

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a m : ℕ}

/-- The chain is obtained from recurrence on the original trace.
There is no hypothesis about the limiting stream. -/
theorem Cut.nearest_chain (cut : Cut x i r) (missing : Missing x a m)
    (lo : 2 < a) (many : Often (Settles x (a+1))) :
    ∃ time tail, m ≤ time 0 ∧ TailChain x (a+1) time tail ∧
      ∀ k p, AtContext x time tail (a+1) k p → ∃ u y l, Barrier (p ++ [a+1]) tail u y l := by
  obtain ⟨time,tail,late,chain,_⟩ := cut.floor_chain (Nat.succ_pos a) missing.floor many
  exact ⟨time,tail,late,chain,fun _ _ => cut.nearest_fixed chain missing late lo⟩

def ProbeCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  ForkCandidate x i r ∧ ∀ a time tail, TailChain x a time tail →
    ∀ f, AtContext x time tail a 0 f → NearAnchor f a →
      (∀ k p, AtContext x time tail a k p → ∃ u y l, Barrier (p ++ [a]) tail u y l) ∧
      (∀ p w, Node w → ¬FollowsStream p tail w) ∧
      ∀ c : ℕ, ∃ z : Word, ∃ b : ℕ, ∃ t : Word, c ≤ z.length ∧ c ≤ t.length ∧
        StablePrefix tail (z ++ b :: t) ∧ (∀ y ∈ t, b < y) ∧ ¬Permanent tail z b

theorem Cut.probe_candidate (cut : Cut x i r) : ProbeCandidate x i r :=
  ⟨cut.fork_candidate,fun _ _ _ chain _ first anchor =>
    ⟨fun _ _ => cut.near_barrier chain first anchor,
     fun _ _ g => cut.no_near_stream chain first anchor g,
     cut.late_dips chain first anchor⟩⟩

theorem probe_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ ProbeCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => fork_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.probe_candidate⟩

theorem probe_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ ProbeCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => fork_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
      fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.probe_candidate⟩

end Googology.Y.One.Spine
