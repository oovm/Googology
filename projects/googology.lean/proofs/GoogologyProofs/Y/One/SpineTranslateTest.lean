import GoogologyProofs.Y.One.SpineTranslateRise

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a m : ℕ}

/-- The fixed rejections, translations and excursions all belong
to the same chain of consecutive visits. -/
theorem Cut.nearest_echo (cut : Cut x i r) (missing : Missing x a m)
    (lo : 2 < a) (many : Often (Settles x (a+1))) :
    ∃ time tail, m ≤ time 0 ∧ TailChain x (a+1) time tail ∧
      BlockEcho tail (a+1) ∧ HighExcursions tail ∧
      ∀ k p, AtContext x time tail (a+1) k p → ∃ u y l, Barrier (p ++ [a+1]) tail u y l := by
  obtain ⟨time,tail,late,chain,fixed⟩ := cut.nearest_chain missing lo many
  obtain ⟨f,first⟩ := chain.context 0
  have anchor := cut.frontier_anchor chain first (missing _ late).1 lo
  have echo := cut.block_echo chain first anchor
  exact ⟨time,tail,late,chain,echo,echo.excursions chain,fixed⟩

def TranslateCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  ProbeCandidate x i r ∧ ∀ a time tail, TailChain x a time tail →
    ∀ f, AtContext x time tail a 0 f → NearAnchor f a →
      BlockEcho tail a ∧ HighExcursions tail

theorem Cut.translate_candidate (cut : Cut x i r) : TranslateCandidate x i r := by
  refine ⟨cut.probe_candidate,fun _ _ _ chain _ first anchor => ?_⟩
  have echo := cut.block_echo chain first anchor
  exact ⟨echo,echo.excursions chain⟩

theorem translate_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ TranslateCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => probe_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.translate_candidate⟩

theorem translate_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ TranslateCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => probe_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
      fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.translate_candidate⟩

end Googology.Y.One.Spine
