import GoogologyProofs.Y.One.SpineSeamHead

namespace Googology.Y.One.Spine

variable {p z w u v : Word} {q j i b y : ℕ}

/-- Read a column from the word ending in the lowered tip. The last
allowed index is the second head, so this includes equality at the width. -/
theorem Node.lowered_digit (g : Node w) (plan : Profile w q 0 1)
    (unit : (initial w).next.value q = 1) (form : w = p ++ [b+1])
    (sub : z ++ [y] <+: p ++ [b]) (left : q ≤ z.length) :
    digit w (z.length-q) + (initial w).value q = y + b := by
  have len : w.length-1 = p.length := by rw [form];simp
  have tipEq : tip w-1 = b := by rw [form,tip_end,Nat.add_sub_cancel]
  have le : z.length ≤ p.length := by simpa using sub.length_le
  rcases le.eq_or_lt with eq|lt
  · have same := sub.eq_of_length (by simp [eq])
    have val := List.singleton_inj.mp (List.append_inj same eq).2
    rw [eq,← len,g.second_head plan unit,tipEq,val]
  have pre := shorter_prefix sub (show p <+: p ++ [b] from ⟨_,rfl⟩) (by simp;omega)
  have hx : z ++ [y] <+: w := pre.trans (by rw [form];exact ⟨_,rfl⟩)
  rw [g.translated_digit plan unit (by omega),Nat.add_sub_of_le left,tipEq,
    prefix_value_eq hx (by simp)]
  simp [initial]

/-- Equality of the two output suffixes implies equality of every
earlier pair of digits. -/
theorem Matched.before {a : ℕ} (g : Node (p ++ a :: v)) (l : Node (p ++ u ++ a :: v))
    (ne : v ≠ []) (pair : Matched p u a v j) (lt : i < j) :
    digit (p ++ a :: v) i = digit (p ++ u ++ a :: v) i := by
  obtain ⟨s,e,f⟩ := pair
  have same (t : Word) (h : Node (t ++ a :: v)) (eq : read (t ++ a :: v) j = t ++ a :: s) :
      digit (t ++ a :: v) i = s[v.length-1+i]?.getD 0 := by
    have pos := List.length_pos_iff.mpr ne
    have pre := nested h.std h.active (show i+1 ≤ j from lt)
    have ix : (t ++ a :: v).length-1+i < (read (t ++ a :: v) (i+1)).length := by
      rw [length h.std h.active];omega
    have hit := List.prefix_iff_getElem?.mp pre _ ix
    rw [← List.getElem?_eq_getElem ix,eq] at hit
    rw [digit,← hit,show (t ++ a :: v).length-1+i = t.length+(v.length-1+i+1) by
      simp only [List.length_append,List.length_cons];omega]
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      List.getElem?_cons_succ]
  exact (same _ g e).trans (same _ l f).symm

end Googology.Y.One.Spine
