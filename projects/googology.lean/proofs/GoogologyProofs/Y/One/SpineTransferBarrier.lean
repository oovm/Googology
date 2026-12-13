import GoogologyProofs.Y.One.SpineTransferBound

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l n b j m y d : ℕ} {p q u : Word}

theorem future_minimum (i time : ℕ → ℕ) (tail : ℕ → Word) (k : ℕ) :
    ∃ j, FutureMinimum i time tail k j := by
  classical
  have ex : ∃ j, ∃ l ≥ k, offset i time tail l = j := ⟨_,k,le_rfl,rfl⟩
  exact ⟨_,fun l kl => Nat.find_min' ex ⟨l,kl,rfl⟩,Nat.find_spec ex⟩

theorem TailChain.fixed_bound (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (f : FutureMinimum i time tail k j)
    (bar : Barrier (p ++ [a]) tail u y m) : j+b < u.length+1 := by
  have pre := bar.fixed (max k m) (le_max_right _ _)
  have bad : ¬Standard (p ++ a :: (u ++ [y])) :=
    fun g => (lt_irrefl y) (bar.ceiling y (by simpa using g))
  simpa using chain.rejection t seed lo old pad (le_max_left k m) pre bad f.1

theorem TailChain.moving_bound (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (f : FutureMinimum i time tail k j) (kl : k ≤ l)
    (ov : Overflow (p ++ [a]) tail l u y d) : j+b < u.length+1 := by
  have bad : ¬Standard (p ++ a :: (u ++ [y])) :=
    fun g => ov.smaller.not_ge (ov.maximum y (by simpa using g))
  simpa using chain.rejection t seed lo old pad kl ov.actual bad f.1

/-- The moment the old context enters a gap, every later offset
exceeds the old minimum by more than the entire intervening pad. -/
theorem TailChain.gap_bound (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (f : FutureMinimum i time tail k j)
    (g : ConeGap (p ++ [a]) tail m) (kl : k ≤ l) (ml : m ≤ l) :
    j+b < offset i time tail l := by
  have full := chain.rejection t seed lo old pad kl (List.prefix_refl (tail l))
    (fun h => g.no_standard chain.falls ml (by simpa using h)) f.1
  let w := (tail l).take (j+b)
  have size : w.length = j+b := by simp [w, Nat.min_eq_left full.le]
  have sub : w <+: tail l := List.take_prefix _ _
  have ok : Standard (p ++ a :: w) := by
    by_contra bad
    have := chain.rejection t seed lo old pad kl sub bad f.1
    omega
  have right := g.shared chain.falls ml (Nat.le_succ l) sub (by simpa using ok)
  rw [← size]
  exact (chain.pivot t seed (Nat.zero_lt_of_lt lo) l).shared sub right

/-- A failed transfer at the very next visit requires fresh columns
after the copy. Extra complete copies at the visit cannot pay for them. -/
theorem TailChain.next_growth (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (bad : ¬Standard (p ++ a :: tail (k+1))) :
    b+1 < (x (time (k+1))).length - (x (time k+1)).length := by
  obtain ⟨v,pre,post,len⟩ := (chain.pivot t seed (Nat.zero_lt_of_lt lo) k).prefix
  have size := chain.balance t seed (Nat.zero_lt_of_lt lo) k
  exact lt_of_not_ge fun h => bad (chain.project_common t seed lo old pad (Nat.le_succ k)
    (List.prefix_refl _) pre post (by omega))

end Googology.Y.One.Spine
