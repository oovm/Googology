import GoogologyProofs.Y.One.SpineShield

namespace Googology.Y.One.Spine

variable {p u v w s z : Word} {a b j n c d : ℕ}

theorem PairedRead.shield_transfer (h : Runway p u a n) (src : PairedRead p u a s j)
    (pos : 0 < j) (early : w.length+j ≤ s.length) (sh : Shield a w b)
    (form : s = w ++ z) (high : ∀ y ∈ z, b < y) (above : ∀ y ∈ s, a < y)
    (hi : ∀ y ∈ v, b < y) (ab : a ≤ b)
    (long : Standard (p ++ u ++ a :: (s ++ v))) : Standard (p ++ a :: (s ++ v)) := by
  induction v generalizing s j z with
  | nil => simpa using src.standard
  | cons y v ih =>
    rw [List.forall_mem_cons] at hi
    obtain ⟨d,upper,down,pair⟩ := src.shield_digit h pos early sh form high
    have le := upper y (prefix_standard long ⟨v,by simp⟩)
    have bound : ∃ l, 0 < l ∧ w.length+l ≤ (s ++ [y]).length ∧ PairedRead p u a (s ++ [y]) l := by
      rcases le.eq_or_lt with rfl|lt
      · exact ⟨j+1,by omega,by simp;omega,pair⟩
      have left := down (y+1) (by omega) lt
      have right : Standard (p ++ u ++ (a :: s) ++ [d]) := by simpa using pair.longer
      exact ⟨1,by decide,by simp;omega,h.restart (fun _ hy => (above _ hy).le)
        (ab.trans_lt hi.1) left (Fan.lower_to right (by omega) lt)⟩
    obtain ⟨l,lp,lc,nxt⟩ := bound
    have hh : ∀ x ∈ z ++ [y], b < x := List.forall_mem_append.mpr ⟨high,by simpa using hi.1⟩
    have hh' : ∀ x ∈ s ++ [y], a < x :=
      List.forall_mem_append.mpr ⟨above,by simpa using ab.trans_lt hi.1⟩
    simpa using ih nxt lp lc (by rw [form,List.append_assoc]) hh hh' hi.2 (by simpa using long)

theorem Runway.shield_cone (h : Runway p u a n) (left : Standard (p ++ a :: s))
    (right : Standard (p ++ u ++ a :: s)) (small : v ≤ s)
    (ss : w <+: s) (sh : Shield a w b) (ab : a ≤ b)
    (high : ∀ y ∈ v, a < y) (form : v = w ++ z) (hi : ∀ y ∈ z, b < y)
    (long : Standard (p ++ u ++ a :: v)) : Standard (p ++ a :: v) := by
  by_cases sub : v <+: s
  · obtain ⟨t,rfl⟩ := sub
    exact prefix_standard left ⟨t,by simp⟩
  obtain ⟨q,d,c,t,rfl,⟨rest,eq⟩,lt,span⟩ := first_lower small (show w <+: v from ⟨_,form.symm⟩) ss sub
  have qw := shorter_prefix (show w <+: q ++ d :: t from ⟨_,form.symm⟩)
    (show q <+: q ++ d :: t from ⟨_,rfl⟩) span
  obtain ⟨x,rfl⟩ := qw
  rw [List.append_assoc] at form
  rw [← List.append_cancel_left form,List.forall_mem_append,List.forall_mem_cons] at hi
  rw [List.forall_mem_append,List.forall_mem_cons] at high
  have down {q : Word} (g : Standard (q ++ a :: s)) :
      Standard (q ++ (a :: (w ++ x)) ++ [d+1]) := by
    have pre : q ++ (a :: (w ++ x)) ++ [c] <+: q ++ a :: s := ⟨rest,by simp [← eq]⟩
    exact Fan.lower_to (prefix_standard g pre) (Nat.succ_pos _) lt
  have start := h.restart (fun _ hy => (high.1 _ hy).le) high.2.1 (down left) (down right)
  have hh : ∀ y ∈ x ++ [d], b < y := List.forall_mem_append.mpr ⟨hi.1,by simpa using hi.2.1⟩
  have ah : ∀ y ∈ (w ++ x) ++ [d], a < y :=
    List.forall_mem_append.mpr ⟨high.1,by simpa using high.2.1⟩
  simpa using start.shield_transfer h (by decide) (by simp) sh (List.append_assoc _ _ _)
    hh ah hi.2.2 ab (by simpa using long)

end Googology.Y.One.Spine
