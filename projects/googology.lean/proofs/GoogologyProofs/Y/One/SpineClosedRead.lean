import GoogologyProofs.Y.One.SpineClosedDigits

namespace Googology.Y.One.Spine

variable {w p s : Word} {q a : ℕ}

/-- A closed block strictly beyond the chosen root is read as a
closed block of equal width, independently of extraction depth. -/
theorem Node.closed_read (g : Node w) (root : RowScan.root w = some q)
    (pre : p ++ ((a :: s) ++ [a]) <+: w.dropLast) (left : q < p.length)
    (high : ∀ y ∈ s, a < y) :
    ∃ b : ℕ, ∃ t : Word,
      read w (p.length-q+1+s.length+1) = read w (p.length-q) ++ b :: (t ++ [b]) ∧
      t.length = s.length ∧ ∀ y ∈ t, b < y := by
  let e := p.length+1+s.length
  have len := pre.length_le
  simp only [List.length_dropLast,List.length_append,List.length_cons,List.length_nil] at len
  have stop : e < w.length-1 := by unfold e;omega
  have part := pre.trans (List.dropLast_prefix _)
  have start : (initial w).value p.length = a := by
    rw [prefix_value_eq part (by simp)]
    simp [initial]
  have last : (initial w).value e = a := by
    rw [prefix_value_eq part (by simp [e];omega)]
    rw [← List.append_assoc,show e = (p ++ a :: s).length by simp [e];omega]
    simp [initial]
  have above (i) (l : p.length < i) (r : i < e) :
      (initial w).value p.length < (initial w).value i := by
    have sub : p ++ a :: s <+: w :=
      (show p ++ a :: s <+: p ++ ((a :: s) ++ [a]) from ⟨[a],by simp⟩).trans part
    have inside : i < (p ++ a :: s).length := by simp;unfold e at r;omega
    rw [start,prefix_value_eq sub inside]
    exact Insert.above high l inside
  obtain ⟨same,cmp⟩ := g.closed_digits root left (by unfold e;omega) stop
    (start.trans last.symm) above
  have rise (k) (lo : p.length-q+1 ≤ k) (hi : k < p.length-q+1+s.length) :
      digit w (p.length-q) < digit w k := by
    have gt := cmp (q+k) (by omega) (by unfold e;omega)
    rwa [Nat.add_sub_cancel_left] at gt
  obtain ⟨t,eq,size,hi⟩ := g.read_segment (n := s.length) rise
  refine ⟨_,t,?_,size,hi⟩
  rw [next g.std g.active,eq,next g.std g.active,
    show p.length-q+1+s.length = e-q by unfold e;omega,← same]
  simp

end Googology.Y.One.Spine
