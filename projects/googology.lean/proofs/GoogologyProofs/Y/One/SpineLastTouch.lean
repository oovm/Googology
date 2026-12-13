import GoogologyProofs.Y.One.SpineMarkerClock

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a n b h j k : ℕ} {u v p : Word}

/-- The last visit touching any of the first j positions is a permanent
change, even when its actual offset is strictly smaller than j. -/
theorem Residues.last_touch (res : Residues i time tail)
    (seen : offset i time tail h ≤ j) :
    ∃ k ≥ h, offset i time tail k ≤ j ∧ ∀ l > k, j < offset i time tail l := by
  classical
  obtain ⟨N,large⟩ := res j
  let P := fun m => offset i time tail m ≤ j
  have low : h ≤ N := le_of_not_ge fun nh => seen.not_gt (large h nh)
  let k := Nat.findGreatest P N
  have le : h ≤ k := Nat.le_findGreatest low seen
  have ok : P k := Nat.findGreatest_spec low seen
  refine ⟨k,le,ok,fun l kl => ?_⟩
  by_contra! small
  have bound : l ≤ N := le_of_not_ge fun nl => small.not_gt (large l nl)
  exact kl.not_ge (Nat.le_findGreatest bound (show P l from small))

theorem StablePrefix.le_tail (st : StablePrefix tail v) (fall : StrictAnti tail) (k : ℕ) :
    v ≤ tail k := by
  obtain ⟨l,fix⟩ := st
  exact (prefix_le (fix (max k l) (le_max_right _ _))).trans (fall.antitone (le_max_left _ _))

/-- Immediately after the last touch, the prefix is already the stable
one. Its continuation bounds the limiting continuation lexicographically. -/
theorem TailChain.touch_prefix (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (st : StablePrefix tail v)
    (last : ∀ l > k, v.length < offset i time tail l) : v <+: tail (k+1) := by
  have large := last (k+1) (Nat.lt_succ_self k)
  have bounded : offset i time tail (k+1) < (tail (k+1)).length+1 :=
    Nat.mod_lt _ (Nat.succ_pos _)
  let w := (tail (k+1)).take v.length
  have len : w.length = v.length := by simp [w,Nat.min_eq_left (by omega : v.length ≤ (tail (k+1)).length)]
  have pre : w <+: tail (k+1) := List.take_prefix _ _
  have keep := chain.keep_prefix t seed pos pre (fun l kl => by rw [len];exact last _ kl)
  obtain ⟨N,fix⟩ := st
  have same := (shorter_prefix (keep (max (k+1) N) (le_max_left _ _))
    (fix _ (le_max_right _ _)) len.le).eq_of_length len
  exact same ▸ pre

end Googology.Y.One.Spine
