import GoogologyProofs.Y.One.SpineSeamPivot

namespace Googology.Y.One.Spine

variable {p v u w z : Word} {b q lo hi j : ℕ}

private theorem before_tip (h : u ++ [lo] <+: p ++ [b]) :
    u <+: p := by
  have len : u.length ≤ p.length := by simpa using h.length_le
  exact shorter_prefix ((show u <+: u ++ [lo] from ⟨_,rfl⟩).trans h) ⟨_,rfl⟩ len

/-- Two direct searches with the same root and lowered tip translate
the first unequal pair by the same amount, including at the copy boundary. -/
theorem Node.compare_lowered (g : Node w) (l : Node z)
    (form : w = p ++ [b+1]) (long : z = v ++ [b+1])
    (plan : Profile w q 0 1) (other : Profile z q 0 1)
    (unit : (initial w).next.value q = 1) (left : q < u.length)
    (small : u ++ [lo] <+: p ++ [b]) (big : u ++ [hi] <+: v ++ [b])
    (lt : lo < hi) (early : ∀ i < j, digit w i = digit z i)
    (diff : digit w j ≠ digit z j) :
    j = u.length-q ∧ digit w j + hi = digit z j + lo ∧ digit w j < digit z j := by
  have pw : u <+: w := (before_tip small).trans (by rw [form];exact ⟨_,rfl⟩)
  have pz : u <+: z := (before_tip big).trans (by rw [long];exact ⟨_,rfl⟩)
  have right : (initial z).next.value q = 1 := by
    rw [prefix_difference pz left,← prefix_difference pw left,unit]
  have one := g.lowered_digit plan unit form small left.le
  have two := l.lowered_digit other right long big left.le
  rw [prefix_value_eq pw left] at one
  rw [prefix_value_eq pz left] at two
  have lower : digit w (u.length-q) < digit z (u.length-q) := by omega
  have bound : j ≤ u.length-q := le_of_not_gt fun h => lower.ne (early _ h)
  have eq : j = u.length-q := by
    by_contra! ne
    have ij : q+j < u.length := by omega
    have wp := (before_tip small).length_le
    have zp := (before_tip big).length_le
    have wn : w.length = p.length+1 := by simp [form]
    have zn : z.length = v.length+1 := by simp [long]
    have a := g.translated_digit (i := j) plan unit (by omega)
    have c := l.translated_digit (i := j) other right (by omega)
    rw [prefix_value_eq pw left,prefix_value_eq pw ij,form,tip_end] at a
    rw [prefix_value_eq pz left,prefix_value_eq pz ij,long,tip_end] at c
    apply diff
    rw [form,long]
    omega
  exact ⟨eq,by rw [eq];omega,eq.symm ▸ lower⟩

end Googology.Y.One.Spine
