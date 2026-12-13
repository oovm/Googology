import GoogologyProofs.Y.One.SpineFloorOverflow

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a n k h b d : ℕ} {p u : Word}

def FutureMinimum (i time : ℕ → ℕ) (tail : ℕ → Word) (k j : ℕ) : Prop :=
  (∀ l ≥ k, j ≤ offset i time tail l) ∧ ∃ l ≥ k, offset i time tail l = j

theorem FutureMinimum.unique {j e : ℕ} (f : FutureMinimum i time tail k j)
    (g : FutureMinimum i time tail k e) : j = e := by
  obtain ⟨l,kl,eq⟩ := f.2
  obtain ⟨m,km,em⟩ := g.2
  exact le_antisymm ((f.1 m km).trans_eq em) ((g.1 l kl).trans_eq eq)

theorem TailChain.keep_prefix (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (pre : u <+: tail k)
    (before : ∀ l ≥ k, u.length < offset i time tail l) :
    ∀ l ≥ k, u <+: tail l := by
  intro l kl
  induction kl with
  | refl => exact pre
  | @step l kl ih =>
    obtain ⟨v,left,right,len⟩ := (chain.pivot t seed pos l).prefix
    have lt : u.length < i (time l) % ((tail l).length+1) := before l kl
    exact (shorter_prefix ih left (by omega)).trans right

/-- A moving overflow is located by future choices alone. Every valid
preceding digit persists, while the excessive digit must change. -/
theorem TailChain.overflow_minimum (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (g : ConeGap p tail h) (hk : h ≤ k)
    (ov : Overflow p tail k u b d) : FutureMinimum i time tail k (u.length+1) := by
  have pre := (show u <+: u ++ [b] from ⟨_,rfl⟩).trans ov.actual
  have ok := prefix_standard ov.valid (show p ++ u <+: p ++ u ++ [d] from ⟨_,rfl⟩)
  have stable (l) (kl : k ≤ l) := g.shared chain.falls hk kl pre ok
  have low (l) (kl : k ≤ l) : u.length+1 ≤ offset i time tail l :=
    (chain.pivot t seed pos l).shared (stable l kl) (stable (l+1) (by omega))
  refine ⟨low,?_⟩
  by_contra! miss
  have far (l) (kl : k ≤ l) : (u ++ [b]).length < offset i time tail l := by
    rw [List.length_append,List.length_singleton]
    exact lt_of_le_of_ne (low l kl) (Ne.symm (miss l kl))
  obtain ⟨m,fix⟩ := ov.settles
  have old := chain.keep_prefix t seed pos ov.actual far (max m k) (le_max_right _ _)
  have new := fix (max m k) (le_max_left _ _)
  have eq := (shorter_prefix old new (by simp)).eq_of_length (by simp)
  exact ov.smaller.ne (List.singleton_inj.mp (List.append_cancel_left eq)).symm

/-- The first excess and its limiting digit are identical in any
two old contexts, even if their ceilings and time thresholds differ. -/
theorem TailChain.synchronized (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (g : ConeGap p tail h) (hk : h ≤ k)
    (ov : Overflow p tail k u b d) {q v : Word} {f c e : ℕ}
    (g' : ConeGap q tail f) (fk : f ≤ k) (ov' : Overflow q tail k v c e) :
    u = v ∧ b = c ∧ d = e := by
  have same := (chain.overflow_minimum t seed pos g hk ov).unique
    (chain.overflow_minimum t seed pos g' fk ov')
  have size : (u ++ [b]).length = (v ++ [c]).length := by simpa using same
  have eq := (shorter_prefix ov.actual ov'.actual size.le).eq_of_length size
  obtain ⟨rfl,rfl⟩ := List.append_inj eq (Nat.succ.inj same) |>.imp_right List.singleton_inj.mp
  obtain ⟨m,left⟩ := ov.settles
  obtain ⟨l,right⟩ := ov'.settles
  have one := left (max m l) (le_max_left _ _)
  have two := right (max m l) (le_max_right _ _)
  have final := (shorter_prefix one two (by simp)).eq_of_length (by simp)
  exact ⟨rfl,rfl,List.singleton_inj.mp (List.append_cancel_left final)⟩

end Googology.Y.One.Spine
