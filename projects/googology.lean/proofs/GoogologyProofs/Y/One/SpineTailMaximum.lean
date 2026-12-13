import GoogologyProofs.Y.One.SpineTailBarrier

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {a n b k : ℕ} {p u v : Word}

/-- The rejected digit can decrease later. If it eventually becomes valid,
it must land exactly on the greatest allowed digit, not below it. -/
theorem ConeGap.maximum (g : ConeGap p tail n) (fall : StrictAnti tail) (nk : n ≤ k)
    (pre : u ++ [b] <+: tail k) (bad : ¬Standard (p ++ u ++ [b]))
    (pos : 0 < b) {d : ℕ} (good : Standard (p ++ u ++ [d]))
    (fixed : StablePrefix tail (u ++ [d])) :
    d < b ∧ ∀ y, Standard (p ++ u ++ [y]) → y ≤ d := by
  have below {y} (h : Standard (p ++ u ++ [y])) : y < b :=
    lt_of_not_ge fun le => bad (Fan.lower_to h pos le)
  refine ⟨below good,fun y sy => le_of_not_gt fun dy => ?_⟩
  obtain ⟨m,st⟩ := fixed
  obtain ⟨s,hs⟩ := st (max m k) (le_max_left _ _)
  obtain ⟨t,ht⟩ := pre
  have low : p ++ u ++ [y] < p ++ tail k := by
    rw [← ht,← List.append_assoc p,← List.append_assoc p,List.append_assoc (p ++ u)]
    exact at_digit (below sy)
  have high : p ++ tail (max m k) < p ++ u ++ [y] := by
    rw [← hs,← List.append_assoc p,← List.append_assoc p,List.append_assoc (p ++ u)]
    exact at_digit dy
  have bound : p ++ tail k ≤ p ++ tail n := by
    rcases nk.eq_or_lt with rfl|lt
    · exact le_rfl
    exact le_of_lt (List.Lex.append_left (· < ·) (fall lt) p)
  exact high.not_ge (g _ (nk.trans (le_max_right _ _)) _ sy (low.le.trans bound))

/-- An overflow goes from a fixed earlier context to a larger actual
digit. The earlier context realizes the exact limiting digit. -/
structure Overflow (p : Word) (tail : ℕ → Word) (k : ℕ) (u : Word) (b d : ℕ) : Prop where
  actual : u ++ [b] <+: tail k
  settles : StablePrefix tail (u ++ [d])
  smaller : d < b
  valid : Standard (p ++ u ++ [d])
  maximum : ∀ y, Standard (p ++ u ++ [y]) → y ≤ d

theorem TailChain.overflow (c : TailChain x a time tail) (g : ConeGap p tail n)
    (std : Standard p) (good : ∀ v, StablePrefix tail v → Standard (p ++ v))
    (nk : n ≤ k) : ∃ u b d, Overflow p tail k u b d := by
  obtain ⟨u,b,pre,ok,bad⟩ := first_rejection std (g.no_standard c.falls nk)
  have sub : u <+: tail k := (show u <+: u ++ [b] from ⟨_,rfl⟩).trans pre
  have keep : ∀ l ≥ k, u <+: tail l := fun _ kl => g.shared c.falls nk kl sub ok
  obtain ⟨m,_,d,fix⟩ := stabilize_digit c.falls keep
  have st : StablePrefix tail (u ++ [d]) := ⟨m,fix⟩
  have valid : Standard (p ++ u ++ [d]) := by rw [List.append_assoc];exact good _ st
  obtain ⟨_,_,high⟩ := c.visits k
  have pos := Nat.zero_lt_of_lt (high b (pre.mem (by simp)))
  obtain ⟨small,max⟩ := g.maximum c.falls nk pre bad pos valid st
  exact ⟨u,b,d,pre,st,small,valid,max⟩

theorem Overflow.beyond {d : ℕ} (h : Overflow p tail k u b d) (pre : v <+: tail k)
    (ok : Standard (p ++ v)) : v.length ≤ u.length := by
  by_contra! lt
  have sub := shorter_prefix h.actual pre (by simp;omega)
  obtain ⟨w,e⟩ := sub
  have sg : Standard (p ++ u ++ [b]) := by
    apply prefix_standard ok
    exact ⟨w,by simp [← e]⟩
  exact h.smaller.not_ge (h.maximum b sg)

end Googology.Y.One.Spine
