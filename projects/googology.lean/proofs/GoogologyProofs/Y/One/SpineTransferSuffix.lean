import GoogologyProofs.Y.One.SpineTransferRead

namespace Googology.Y.One.Spine

variable {p u s v w : Word} {a b j n : ℕ}

theorem PairedRead.standard (src : PairedRead p u a s j) : Standard (p ++ a :: s) := by
  obtain ⟨_,_,_,g,_,e,_⟩ := src.source
  rw [← e]
  exact Spine.standard g.std g.active _

/-- Taking the maximum continues the same read. A smaller choice
starts a fresh read and renews the entire common window. -/
theorem PairedRead.advance (h : Runway p u a n) (src : PairedRead p u a s j)
    (pos : 0 < j) (lim : j ≤ n) (high : ∀ y ∈ s, a < y) (big : a < b)
    (long : Standard (p ++ u ++ (a :: s) ++ [b])) :
    ∃ l, 0 < l ∧ l ≤ j+1 ∧ PairedRead p u a (s ++ [b]) l := by
  obtain ⟨v,ne,hi,g,f,e,k⟩ := src.source
  have eq := h.digit_eq hi g f ne lim
  rw [← k] at long
  have bound := maximal f.std f.active pos long
  rcases bound.eq_or_lt with same|lower
  · refine ⟨j+1,by omega,le_rfl,v,ne,hi,g,f,?_,?_⟩
    · rw [next g.std g.active,e,eq,← same,List.append_assoc,List.cons_append]
    · rw [next f.std f.active,k,← same,List.append_assoc (p ++ u),List.cons_append]
  have left := contains g.std g.active (Nat.succ_pos b) (by rw [eq];exact lower)
  have right := contains f.std f.active (Nat.succ_pos b) lower
  rw [e] at left
  rw [k] at right
  exact ⟨1,by omega,by omega,h.restart (fun _ hy => (high _ hy).le) big left right⟩

theorem PairedRead.transfer (h : Runway p u a n) (src : PairedRead p u a s j)
    (pos : 0 < j) (lim : j+v.length ≤ n+1)
    (high : ∀ y ∈ s, a < y) (hi : ∀ y ∈ v, a < y)
    (long : Standard (p ++ u ++ a :: (s ++ v))) :
    Standard (p ++ a :: (s ++ v)) := by
  induction v generalizing s j with
  | nil => simpa using src.standard
  | cons b v ih =>
    rw [List.length_cons] at lim
    rw [List.forall_mem_cons] at hi
    have pre : p ++ u ++ (a :: s) ++ [b] <+: p ++ u ++ a :: (s ++ b :: v) :=
      ⟨v,by simp⟩
    obtain ⟨l,lp,le,pair⟩ := src.advance h pos (by omega) high hi.1 (prefix_standard long pre)
    have hh : ∀ y ∈ s ++ [b], a < y := List.forall_mem_append.mpr ⟨high,by simpa using hi.1⟩
    simpa using ih pair lp (by omega) hh hi.2 (by simpa using long)

/-- The two marker contexts admit a common upper tail. Any smaller
standard tail transfers if the part after the first decrease fits. -/
theorem Runway.below (h : Runway p u a n)
    (left : Standard (p ++ (a :: s) ++ [b+1]))
    (right : Standard (p ++ u ++ (a :: s) ++ [b+1]))
    (big : a < b) (high : ∀ y ∈ s, a < y) (hi : ∀ y ∈ v, a < y)
    (lim : v.length ≤ n) (long : Standard (p ++ u ++ a :: (s ++ b :: v))) :
    Standard (p ++ a :: (s ++ b :: v)) := by
  have start := h.restart (fun _ hy => (high _ hy).le) big left right
  have hh : ∀ y ∈ s ++ [b], a < y := List.forall_mem_append.mpr ⟨high,by simpa using big⟩
  simpa using start.transfer h (by omega) (v := v) (by omega) hh hi (by simpa using long)

end Googology.Y.One.Spine
