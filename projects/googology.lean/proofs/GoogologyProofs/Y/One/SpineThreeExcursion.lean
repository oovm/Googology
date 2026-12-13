import GoogologyProofs.Y.One.SpineClosedExcursion

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {k l m n h j : ℕ} {p u f w : Word}

/-- The entire old block, including the closing three, is read before
the first differing column. Its two new endpoints are equal. -/
theorem IntervalFault.closed_return
    (event : IntervalFault x i r time tail p u 3 m l h j 0 1 0)
    (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (pre : f ++ ((3 :: w) ++ [3]) <+: p) (pos : 0 < f.length) (le : p.length ≤ j)
    (high : ∀ y ∈ w, 3 < y) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, offset i time tail m ≤ z.length+1 ∧ t.length = w.length ∧
      StablePrefix tail (z ++ b :: (t ++ [b])) ∧ (∀ y ∈ t, b < y) ∧
      (z ++ b :: (t ++ [b])).length < offset i time tail l :=
  event.block_return cut chain pre pos le high

/-- Each earlier tail gives a stable excursion with the same width
and a return to the starting digit, at arbitrarily late positions. -/
theorem Cut.three_excursion (cut : Cut x i r) (chain : TailChain x 3 time tail) (k c : ℕ) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, c ≤ z.length ∧ t.length = (tail k).length ∧
      StablePrefix tail (z ++ b :: (t ++ [b])) ∧ ∀ y ∈ t, b < y :=
  cut.closed_excursion chain k c

/-- Arbitrarily long closed excursions are incompatible with the
strict suffix minima at successive heads of a fixed nonplain stream. -/
theorem Cut.no_three_stream (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (g : Node w) (follows : FollowsStream p tail w) : False :=
  cut.no_fixed_stream chain g follows

theorem Cut.three_barrier (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (ctx : AtContext x time tail 3 k p) :
    ∃ u y m, Barrier (p ++ [3]) tail u y m :=
  cut.fixed_barrier chain ctx

/-- The initial one and the supported noninitial anchors now have
the same conclusion for the nearest recurrent marker. -/
theorem Cut.nearest_barriers (cut : Cut x i r) {a : ℕ} (missing : Missing x a m)
    (lo : 2 ≤ a) (many : Often (Settles x (a+1))) :
    ∃ time tail, m ≤ time 0 ∧ TailChain x (a+1) time tail ∧
      ∀ k p, AtContext x time tail (a+1) k p → ∃ u y l, Barrier (p ++ [a+1]) tail u y l := by
  rcases lo.eq_or_lt with rfl|lt
  · obtain ⟨time,tail,late,chain,_⟩ := cut.floor_chain (Nat.succ_pos 2) missing.floor many
    exact ⟨time,tail,late,chain,fun _ _ ctx => cut.three_barrier chain ctx⟩
  exact cut.nearest_chain missing lt many

end Googology.Y.One.Spine
