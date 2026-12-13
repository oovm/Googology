import GoogologyProofs.Y.One.SpineFloorTrace

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a n m : ℕ}

/-- Recurring bounded tips suffice; there is no bound on all tips,
the number of full copies, or the reads of nonperiodic steps. -/
theorem Trace.no_bounded_offsets (t : Trace x i r) (seed : x 0 = [1,n+3])
    (low : ∃ b, Often (fun k => tip (x k) ≤ b))
    (bounds : ∀ a ≥ 2, ∃ b m, ∀ k ≥ m, ∀ s, AtFloor (x k) a s → i k % (s.length+1) ≤ b) :
    False := by
  obtain ⟨b,rep⟩ := low
  obtain ⟨l,high⟩ := (t.drift_iff seed).mp (t.offset_bounds_drift seed bounds) b
  obtain ⟨k,le,small⟩ := rep l
  exact small.not_gt (high k le)

/-- Both branches refer to the very same sequence of consecutive
visits. The moving branch fixes the offset and the digit separately. -/
def OffsetLaw (x : ℕ → Word) (i r : ℕ → ℕ) (a m : ℕ) : Prop :=
  ∃ time tail, m ≤ time 0 ∧ TailChain x a time tail ∧ Residues i time tail ∧
    Often (FinalChange i time tail) ∧
    ∀ l (p : Word), x (time l) = p ++ (a :: tail l) ++ [a+1] →
      (∃ u b h, Barrier (p ++ [a]) tail u b h) ∨
      ∃ h w, Standard w ∧ Active w ∧ FollowsStream (p ++ [a]) tail w ∧
        ∀ k ≥ h, ∃ u b d, Overflow (p ++ [a]) tail k u b d ∧
          FutureMinimum i time tail k (u.length+1) ∧
          (FinalChange i time tail k → d+1 = r (time k) ∧
            ∃ j > 0, read w j = p ++ [a] ++ u ∧ digit w j = d)

theorem Cut.offset_law (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (many : Often (Settles x a)) : OffsetLaw x i r a m := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨time,tail,lo,chain,_⟩ := c.floor_chain pos f many
  have far := chain.residues c.trace z pos
  refine ⟨time,tail,lo,chain,far,far.final_changes,fun l p form => ?_⟩
  have g := c.critical (time l)
  rw [form] at g
  have ready : Ready (p ++ [a] ++ tail l) := by simpa using g.left
  have std := prefix_standard ready.choose
    (show p ++ [a] <+: p ++ [a] ++ tail l from ⟨_,rfl⟩)
  rcases chain.barrier_or_prefixes std with bar|good
  · exact .inl bar
  obtain ⟨h,_,w,ceiling⟩ := chain.ceiling ready
  have follows := (ceiling.follows_iff chain.falls).mpr good
  refine .inr ⟨h,w,ceiling.ready.choose,ceiling.active,follows,fun k hk => ?_⟩
  obtain ⟨u,b,d,ov⟩ := chain.overflow ceiling.gap std good hk
  refine ⟨u,b,d,ov,chain.overflow_minimum c.trace z pos ceiling.gap hk ov,fun last => ?_⟩
  obtain ⟨v,y,_,_,other,j,jp,e,val⟩ := chain.record_overflow c.trace z pos ceiling follows hk last
  obtain ⟨same,_,digit_eq⟩ := chain.synchronized c.trace z pos ceiling.gap hk ov ceiling.gap hk other
  have big := (c.trace (time k)).2.1
  refine ⟨by omega,j,jp,by rw [same,e],by omega⟩

def OffsetCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  WindowCandidate x i r ∧
    ∀ a m, 0 < a → AboveFrom x a m → Often (Settles x a) → OffsetLaw x i r a m

theorem Cut.offset_candidate (c : Cut x i r) : OffsetCandidate x i r :=
  ⟨c.window_candidate,fun _ _ => c.offset_law⟩

theorem offset_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ OffsetCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => window_test.mp wf ⟨n,x,i,r,z,t.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.offset_candidate⟩

theorem offset_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ OffsetCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => window_four.mp wf ⟨x,i,r,z,t.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
     fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.offset_candidate⟩

end Googology.Y.One.Spine
