import GoogologyProofs.Y.One.SpineLiftPass

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {a m : ℕ}

/-- Every visit uses its actual offset. A longer read can still cause
several failures at once; their indices, unlike the times, are distinct. -/
def LiftChain (x : ℕ → Word) (i r time : ℕ → ℕ) (tail : ℕ → Word) : Prop :=
  ∃ j fail : ℕ → ℕ, StrictMono j ∧ Monotone fail ∧
    ∀ k p, AtContext x time tail 3 k p →
      LiftPass x i r p (tail k) (time k) (fail k) (j k)

theorem Cut.lift_chain (c : Cut x i r) (chain : TailChain x 3 time tail) :
    LiftChain x i r time tail := by
  obtain ⟨n,seed⟩ := c.seed
  have floor := chain.above_start c.trace seed
  have each (k : ℕ) : ∃ j fail, ∀ p, AtContext x time tail 3 k p →
      LiftPass x i r p (tail k) (time k) fail j := by
    obtain ⟨p,ctx⟩ := chain.context k
    obtain ⟨fail,j,pass⟩ := c.lift_pass (chain.high k) ctx
      (floor.later ((chain.rises.monotone (Nat.zero_le k)).trans (Nat.le_succ _)))
    exact ⟨j,fail,fun y cy => by rw [cy.unique ctx];exact pass⟩
  choose j fail hit using each
  have inc : StrictMono j := by
    intro k l kl
    obtain ⟨p,old⟩ := chain.context k
    obtain ⟨v,later⟩ := chain.context l
    have sub := (chain.earlier_block c.trace seed (by decide) old later kl).length_le
    rw [List.length_append,List.length_cons] at sub
    rw [(hit k _ old).index,(hit l _ later).index]
    have rem : i (time k) % ((tail k).length+1) < (tail k).length+1 :=
      Nat.mod_lt _ (by omega)
    omega
  refine ⟨j,fail,inc,?_,hit⟩
  intro k l kl
  rcases kl.eq_or_lt with rfl|lt
  · exact le_rfl
  obtain ⟨p,old⟩ := chain.context k
  obtain ⟨v,later⟩ := chain.context l
  exact (hit k _ old).ordered (hit l _ later) (chain.rises lt) (inc lt)

/-- The closest recurrent level has ordered failures also when
the anchor is the initial one, where a unit difference is unavailable. -/
theorem Cut.nearest_ordered (c : Cut x i r) (missing : Missing x a m)
    (lo : 2 ≤ a) (many : Often (Settles x (a+1))) :
    ∃ time tail, m ≤ time 0 ∧ TailChain x (a+1) time tail ∧
      ((a = 2 ∧ LiftChain x i r time tail) ∨
       (2 < a ∧ PassageLaw x i r time tail (a+1))) := by
  obtain ⟨time,tail,late,chain,_⟩ := c.floor_chain (Nat.succ_pos a) missing.floor many
  refine ⟨time,tail,late,chain,?_⟩
  rcases lo.eq_or_lt with eq|lt
  · subst a
    exact .inl ⟨rfl,c.lift_chain chain⟩
  obtain ⟨p,first⟩ := chain.context 0
  exact .inr ⟨lt,c.passage_law chain first
    (c.frontier_anchor chain first (missing _ late).1 lt)⟩

end Googology.Y.One.Spine
