import GoogologyProofs.Y.One.SpineSeamTest

namespace Googology.Y.One.Spine
open Prime (copies)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {p s u : Word} {a n l k : ℕ}

/-- The lowered word is monotone even if the later instant is exactly
the start of a replay. -/
theorem Trace.lowered_prefix (t : Trace x i r) (seed : x 0 = [1,n+3]) (lk : l ≤ k) :
    (x l).dropLast ++ [tip (x l)-1] <+: (x k).dropLast ++ [tip (x k)-1] := by
  rcases lk.eq_or_lt with rfl|lt
  · exact List.prefix_refl _
  exact (((t.node seed l).settle (t.step l)).trans (t.keep seed lt)).trans ⟨_,rfl⟩

/-- Locate the actual last marker of the emitted word. Dropping the
completed copies leaves a prefix of the old block with a possibly
lowered final choice, hence an accessible starting state. -/
theorem Cut.replay_origin (c : Cut x i r) (pos : 0 < a) (hi : ∀ y ∈ s, a < y)
    (start : x l = p ++ (a :: s) ++ [a+1]) (floor : AboveFrom x a (l+1)) :
    ∃ d : ℕ, ∃ w : Word, ∃ y : ℕ, let u := copies (a :: s) d
      w ++ [y] <+: s ∧ a < r l ∧ r l ≤ y ∧ i l % (s.length+1) = w.length+1 ∧
      x (l+1) = p ++ u ++ a :: (w ++ [r l]) ∧ (∀ z ∈ u, a ≤ z) ∧
      Node (p ++ a :: (w ++ [r l])) ∧ Ready (p ++ a :: (w ++ [r l])) ∧
      ∀ k ≥ l+1, ∃ v : Word, x k = p ++ u ++ a :: v ∧ v ≠ [] ∧ ∀ y ∈ v, a ≤ y := by
  have curr := c.critical l
  have run : machine.exec (x l) (i l,r l) (x (l+1)) := c.trace l
  rw [start] at curr run
  have large := (floor _ le_rfl).1
  rw [(c.trace l).2.2.2,tip_end] at large
  obtain ⟨d,w,y,sub,le,_,idx,out⟩ := floor_offset pos hi curr.toNode run large
  have high : ∀ b ∈ w, a < b := fun _ hy => hi _ (sub.mem (by simp [hy]))
  have upper : p ++ (a :: w) ++ [y] <+: p ++ a :: s := by
    obtain ⟨v,e⟩ := sub
    exact ⟨v,by simp [← e]⟩
  have good := prefix_standard curr.left.choose upper
  have std : Standard (p ++ a :: (w ++ [r l])) := by
    rw [← List.cons_append,← List.append_assoc]
    exact Fan.lower_to good (by omega) le
  have ready : Ready (p ++ a :: (w ++ [r l])) := by
    apply ready_le curr.left std
    rw [← List.cons_append,← List.append_assoc]
    apply le_trans _ (prefix_le upper)
    rcases le.eq_or_lt with eq|lt
    · rw [eq]
    exact le_of_lt (at_digit lt)
  have single : Prime.Single (p ++ a :: (w ++ [r l])) := by
    have aux : Prime.Single (p ++ (a :: s)) := single_prefix curr.single (by simp) ⟨_,rfl⟩
    have pre : p ++ [a] <+: p ++ a :: s := ⟨s,by simp⟩
    rw [← List.cons_append,← List.append_assoc]
    apply single_append _ (by have := (c.trace l).2.1;omega)
    rw [show p ++ a :: w = p ++ [a] ++ w by simp]
    exact single_extend (single_prefix aux (by simp) pre) fun z hz => by have := high z hz;omega
  have top : High (p ++ a :: (w ++ [r l])) := by
    rw [← List.cons_append,← List.append_assoc];exact high_append (c.trace l).2.1
  have ins : ∀ z ∈ copies (a :: s) d, a ≤ z := by
    have base : ∀ y ∈ a :: s, a-1 < y := List.forall_mem_cons.mpr
      ⟨by omega,fun y hy => by have := hi y hy;omega⟩
    exact fun z hz => by have := many_above base d z hz;omega
  exact ⟨d,w,y,sub,large,le,idx,out,ins,⟨std,single,top⟩,ready,
    floor.band c out fun z hz => (high z hz).le⟩

end Googology.Y.One.Spine
