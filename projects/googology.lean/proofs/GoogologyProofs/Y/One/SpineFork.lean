import GoogologyProofs.Y.One.SpineParentTest

namespace Googology.Y.One.Spine

variable {p u s v w : Word} {a b j n c : ℕ}

/-- A common restart no earlier than c, with the first unequal
next-digit bounds at a proper prefix of the word under test. -/
def Fork (p u : Word) (a c : ℕ) (w : Word) : Prop :=
  ∃ v s : Word, ∃ j, v ≠ [] ∧ (∀ y ∈ v, a ≤ y) ∧
    Node (p ++ a :: v) ∧ Node (p ++ u ++ a :: v) ∧
    0 < j ∧ c+j ≤ s.length ∧ s <+: w ∧ s.length < w.length ∧
    read (p ++ a :: v) j = p ++ a :: s ∧ read (p ++ u ++ a :: v) j = p ++ u ++ a :: s ∧
    digit (p ++ a :: v) j ≠ digit (p ++ u ++ a :: v) j

theorem PairedRead.fork (h : Runway p u a n) (src : PairedRead p u a s j)
    (pos : 0 < j) (early : c+j ≤ s.length) (high : ∀ y ∈ s, a < y)
    (hi : ∀ y ∈ v, a < y) (long : Standard (p ++ u ++ a :: (s ++ v)))
    (bad : ¬Standard (p ++ a :: (s ++ v))) : Fork p u a c (s ++ v) := by
  induction v generalizing j s with
  | nil => exact (bad (by simpa using src.standard)).elim
  | cons y v ih =>
    obtain ⟨z,ne,hz,g,l,e,f⟩ := src.source
    by_cases eq : digit (p ++ a :: z) j = digit (p ++ u ++ a :: z) j
    · rw [List.forall_mem_cons] at hi
      have pre : Standard (p ++ u ++ (a :: s) ++ [y]) :=
        prefix_standard long ⟨v,by simp⟩
      have le := maximal l.std l.active pos (b := y) (by rw [f];exact pre)
      have pair : ∃ k, 0 < k ∧ c+k ≤ (s ++ [y]).length ∧ PairedRead p u a (s ++ [y]) k := by
        rcases le.eq_or_lt with same|lt
        · refine ⟨j+1,by omega,by simp;omega,z,ne,hz,g,l,?_,?_⟩
          · rw [next g.std g.active,e,eq,← same,List.append_assoc,List.cons_append]
          · rw [next l.std l.active,f,← same,List.append_assoc (p ++ u),List.cons_append]
        have left := contains g.std g.active (Nat.succ_pos y) (by rw [eq];exact lt)
        have right := contains l.std l.active (Nat.succ_pos y) lt
        rw [e] at left
        rw [f] at right
        exact ⟨1,by decide,by simp;omega,h.restart (fun _ hy => (high _ hy).le) hi.1 left right⟩
      obtain ⟨k,hk,ec,nxt⟩ := pair
      have hh : ∀ b ∈ s ++ [y], a < b :=
        List.forall_mem_append.mpr ⟨high,by simpa using hi.1⟩
      simpa using ih nxt hk ec hh hi.2 (by simpa using long) (by simpa using bad)
    exact ⟨z,s,j,ne,hz,g,l,pos,early,⟨_,rfl⟩,by simp,e,f,eq⟩

theorem Runway.fork (h : Runway p u a n) (left : Standard (p ++ a :: s))
    (right : Standard (p ++ u ++ a :: s)) (small : v ≤ s) (high : ∀ y ∈ v, a < y)
    (vs : w <+: v) (ss : w <+: s) (long : Standard (p ++ u ++ a :: v))
    (bad : ¬Standard (p ++ a :: v)) : Fork p u a w.length v := by
  have sub : ¬v <+: s := by
    rintro ⟨t,rfl⟩
    exact bad (prefix_standard left ⟨t,by simp⟩)
  obtain ⟨z,b,d,t,rfl,⟨rest,eq⟩,lt,span⟩ := first_lower small vs ss sub
  rw [List.forall_mem_append,List.forall_mem_cons] at high
  have down {q : Word} (g : Standard (q ++ a :: s)) :
      Standard (q ++ (a :: z) ++ [b+1]) := by
    have pre : q ++ (a :: z) ++ [d] <+: q ++ a :: s := ⟨rest,by simp [← eq]⟩
    exact Fan.lower_to (prefix_standard g pre) (Nat.succ_pos _) lt
  have src := h.restart (fun _ hy => (high.1 _ hy).le) high.2.1 (down left) (down right)
  have hh : ∀ y ∈ z ++ [b], a < y :=
    List.forall_mem_append.mpr ⟨high.1,by simpa using high.2.1⟩
  simpa using src.fork h (c := w.length) (v := t) (by decide) (by simpa using span)
    hh high.2.2 (by simpa using long) (by simpa using bad)

end Googology.Y.One.Spine
