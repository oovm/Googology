import GoogologyProofs.Y.One.SpineTailCross

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {a m : ℕ}

/-- The same descending tails must escape every earlier floor context.
Each earlier context may have its own active source and threshold. -/
def TailLaw (x : ℕ → Word) (a m : ℕ) : Prop :=
  ∃ (time : ℕ → ℕ) (tail : ℕ → Word), m ≤ time 0 ∧ TailChain x a time tail ∧
    ∀ n (p : Word), x (time n) = p ++ (a :: tail n) ++ [a+1] →
      Crossing x time tail (p ++ [a]) a

theorem Cut.tail_law (c : Cut x i r) (pos : 0 < a)
    (f : AboveFrom x a m) (many : Often (Settles x a)) : TailLaw x a m := by
  obtain ⟨time,tail,lo,chain,_⟩ := c.floor_chain pos f many
  refine ⟨time,tail,lo,chain,fun n p form => ?_⟩
  have g := c.critical (time n)
  rw [form] at g
  exact c.crossing chain pos (n := n) (by simpa using g.left :
    Ready (p ++ [a] ++ tail n))

def TailCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  TipCandidate x i r ∧ SearchLaws x ∧
    ∀ a m, 0 < a → AboveFrom x a m → Often (Settles x a) → TailLaw x a m

theorem Cut.tail_candidate (c : Cut x i r) : TailCandidate x i r :=
  ⟨c.tip_candidate,c.search_laws,fun _ _ => c.tail_law⟩

theorem tail_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ TailCandidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,t⟩ => depth_test.mp wf ⟨n,x,i,r,z,t.1,t.2.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.tail_candidate⟩

theorem tail_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ TailCandidate x i r := by
  refine ⟨fun wf ⟨x,i,r,z,t⟩ => depth_four.mp wf ⟨x,i,r,z,t.1,t.2.1⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
     fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.tail_candidate⟩

end Googology.Y.One.Spine
