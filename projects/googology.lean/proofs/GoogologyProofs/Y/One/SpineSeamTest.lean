import GoogologyProofs.Y.One.SpineSeamBarrier

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p f u : Word} {a k M : ℕ}

/-- The old context must still accept every stable prefix up to the
bound, independently of the point where the prefix stabilizes. -/
theorem Cut.accepts_prefix (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (anchor : NearAnchor f a)
    (old : AtContext x time tail a k p) (minimum : FutureMinimum i time tail k M)
    (st : StablePrefix tail u) (le : u.length ≤ p.length-f.length + 2*M) :
    Standard (p ++ a :: u) := by
  obtain ⟨n,seed⟩ := cut.seed
  have std := prefix_standard (old.head cut.trace seed)
    (show p ++ [a] <+: p ++ a :: tail k from ⟨tail k,by simp⟩)
  by_contra no
  obtain ⟨v,b,pre,valid,bad⟩ := first_rejection std (v := u) (by simpa using no)
  obtain ⟨h,fix⟩ := st
  have pos := chain.high h b ((pre.trans (fix h le_rfl)).mem (by simp))
  have bar : Barrier (p ++ [a]) tail v b h :=
    ⟨valid,fun d good => lt_of_not_ge fun bd =>
      bad (Fan.lower_to good (Nat.zero_lt_of_lt pos) bd),fun l hl => pre.trans (fix l hl)⟩
  have lower := cut.barrier_length chain first anchor old bar minimum
  have size := pre.length_le
  rw [List.length_append,List.length_singleton] at size
  omega

def SeamCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  TranslateCandidate x i r ∧ ∀ a time tail, TailChain x a time tail →
    ∀ f, AtContext x time tail a 0 f → NearAnchor f a →
    ∀ k p, AtContext x time tail a k p →
      (∀ v b h, Barrier (p ++ [a]) tail v b h → ∃ m ≥ k, ∃ z, SplitAt x i time tail a m f z v) ∧
      ∀ M, FutureMinimum i time tail k M → ∀ u, StablePrefix tail u →
        u.length ≤ p.length-f.length + 2*M → Standard (p ++ a :: u)

theorem Cut.seam_candidate (cut : Cut x i r) : SeamCandidate x i r :=
  ⟨cut.translate_candidate,fun _ _ _ chain _ first anchor _ _ old =>
    ⟨fun _ _ _ => cut.split_at_barrier chain first anchor old,
      fun _ minimum _ => cut.accepts_prefix chain first anchor old minimum⟩⟩

theorem seam_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ SeamCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => translate_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.seam_candidate⟩

theorem seam_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ SeamCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => translate_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
      fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.seam_candidate⟩

end Googology.Y.One.Spine
