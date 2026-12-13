import GoogologyProofs.Y.One.SpineShieldGrowth

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ}

def ShieldCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  CopyCandidate x i r ∧ ∀ a time tail, TailChain x a time tail →
    ShieldLaw a tail ∧
    (∀ w, StablePrefix tail w → ∀ y ∈ w, a+1 < y) ∧
    (∀ k, FinalChange i time tail k → a+2 < r (time k)) ∧
    ∀ k p, AtContext x time tail a k p →
      (∃ u y m, Barrier (p ++ [a]) tail u y m) ∨ SpacedStream (p ++ [a]) i r time tail

theorem Cut.shield_candidate (c : Cut x i r) : ShieldCandidate x i r := by
  refine ⟨c.copy_candidate,fun _ _ _ chain => ?_⟩
  have law := c.shield_law chain
  exact ⟨law,fun _ => law.floor_gap chain,fun _ => c.final_gap chain,
    fun _ _ => c.spaced_stream chain⟩

theorem shield_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ ShieldCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => copy_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.shield_candidate⟩

theorem shield_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ ShieldCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => copy_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
     fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.shield_candidate⟩

end Googology.Y.One.Spine
