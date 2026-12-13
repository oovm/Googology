import GoogologyProofs.Y.One.SpineRiseBlock

namespace Googology.Y.One.Spine

variable {p u v w s : Word} {a b j n c : ℕ}

/-- A rejection concerns the last digit. Only the part *before* that
digit needs a restriction on the length of strict rises. -/
def FlatBefore (w : Word) (c n : ℕ) : Prop :=
  ∀ z : Word, ∀ d, z ++ [d] <+: w → ¬RiseBlock z c n

theorem PairedRead.longer (src : PairedRead p u a s j) : Standard (p ++ u ++ a :: s) := by
  obtain ⟨_,_,_,_,g,_,e⟩ := src.source
  rw [← e]
  exact Spine.standard g.std g.active _

theorem PairedRead.flat_transfer (h : Runway p u a n) (src : PairedRead p u a s j)
    (pos : 0 < j) (early : c+j ≤ s.length) (high : ∀ y ∈ s, a < y)
    (hi : ∀ y ∈ v, a < y) (flat : FlatBefore (s ++ v) c n)
    (long : Standard (p ++ u ++ a :: (s ++ v))) : Standard (p ++ a :: (s ++ v)) := by
  induction v generalizing s j with
  | nil => simpa using src.standard
  | cons b v ih =>
    rw [List.forall_mem_cons] at hi
    have pre : s ++ [b] <+: s ++ b :: v := ⟨v,by simp⟩
    obtain ⟨d,upper,down,pair⟩ := src.common_digit h pos early high (flat _ _ pre)
    have le := upper b (prefix_standard long ⟨v,by simp⟩)
    have bound : ∃ l, 0 < l ∧ c+l ≤ (s ++ [b]).length ∧ PairedRead p u a (s ++ [b]) l := by
      rcases le.eq_or_lt with rfl|lt
      · exact ⟨j+1,by omega,by simp;omega,pair⟩
      have left := down (b+1) (by omega) lt
      have right : Standard (p ++ u ++ (a :: s) ++ [d]) := by simpa using pair.longer
      exact ⟨1,by decide,by simp;omega,h.restart (fun _ hy => (high _ hy).le) hi.1 left
        (Fan.lower_to right (by omega) lt)⟩
    obtain ⟨l,lp,lc,next⟩ := bound
    have hh : ∀ y ∈ s ++ [b], a < y := List.forall_mem_append.mpr ⟨high,by simpa using hi.1⟩
    simpa using ih next lp lc hh hi.2 (by simpa using flat) (by simpa using long)

theorem Runway.flat_below (h : Runway p u a n)
    (left : Standard (p ++ (a :: s) ++ [b+1]))
    (right : Standard (p ++ u ++ (a :: s) ++ [b+1]))
    (big : a < b) (high : ∀ y ∈ s, a < y) (hi : ∀ y ∈ v, a < y)
    (early : c ≤ s.length) (flat : FlatBefore (s ++ b :: v) c n)
    (long : Standard (p ++ u ++ a :: (s ++ b :: v))) :
    Standard (p ++ a :: (s ++ b :: v)) := by
  have start := h.restart (fun _ hy => (high _ hy).le) big left right
  have hh : ∀ y ∈ s ++ [b], a < y := List.forall_mem_append.mpr ⟨high,by simpa using big⟩
  simpa using start.flat_transfer h (by omega) (c := c) (v := v) (by simpa using early)
    hh hi (by simpa using flat) (by simpa using long)

end Googology.Y.One.Spine
