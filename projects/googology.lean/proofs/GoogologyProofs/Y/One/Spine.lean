import GoogologyProofs.Y.One.FanReduction

namespace Googology.Y.One.Spine

abbrev Word := List ℕ

/-- Read n new entries after the common prefix. One copy supplies at
least one entry, irrespective of the width selected by the instruction. -/
def read (w : Word) (n : ℕ) : Word :=
  ((instruction w n).getD []).take (w.length - 1 + n)

def Active (w : Word) : Prop := 1 < (initial w).value (w.length-1)

variable {w y : Word} {m n d : ℕ}

theorem live (h : Active w) : w ≠ [] := by
  rintro rfl
  simp [Active,initial] at h

theorem enough (g : Standard w) (h : Active w) (e : instruction w d = some y) :
    w.length-1+d ≤ y.length := by
  let j := w.length-1
  have len : w.length = j+1 := by have := List.length_pos_iff.mpr (live h);omega
  have high : 1 < (initial w).value j := h
  obtain ⟨o,k,l⟩ := resolve_ok d (anchored (legal g) len) high
  change (if (initial w).value j = 1 then _ else (resolve (initial w) j d).map _) = _ at e
  rw [ite_eq_right (by omega),k,Option.map_some] at e
  rw [← Option.some.inj e]
  simp only [emit,List.length_map,List.length_range]
  have t := Nat.mul_le_mul_left d (show 1 ≤ j-o.root by omega)
  dsimp [j] at t
  omega

theorem observed (g : Standard w) (h : Active w) (n : ℕ) :
    ∃ z, raw.exec w n z ∧ read w n <+: z ∧ (read w n).length = w.length-1+n := by
  obtain ⟨z,e⟩ := progress (legal g) (live h) n
  have t := enough g h e.2
  refine ⟨z,e,?_,?_⟩ <;> simp only [read,e.2,Option.getD_some]
  · exact List.take_prefix _ _
  · rw [List.length_take,min_eq_left t]

theorem length (g : Standard w) (h : Active w) (n : ℕ) :
    (read w n).length = w.length-1+n := by
  obtain ⟨_,_,_,l⟩ := observed g h n
  exact l

theorem standard (g : Standard w) (h : Active w) (n : ℕ) : Standard (read w n) := by
  obtain ⟨z,e,p,_⟩ := observed g h n
  exact prefix_standard (.next g ⟨_,e⟩) p

theorem agree (g : Standard w) (h : Active w) (e : instruction w d = some y)
    (l : w.length-1+n ≤ y.length) : read w n = y.take (w.length-1+n) := by
  obtain ⟨z,r,_,_⟩ := observed g h n
  rw [read,r.2,Option.getD_some]
  have same {a b : Word} {j} (p : a <+: b) (u : j ≤ a.length) :
      a.take j = b.take j := by
    obtain ⟨s,rfl⟩ := p
    rw [List.take_append_of_le_length u]
  rcases le_total n d with u|u
  · exact same (branches u r.2 e) (enough g h r.2)
  · exact (same (branches u e r.2) l).symm

theorem nested (g : Standard w) (h : Active w) (l : m ≤ n) :
    read w m <+: read w n := by
  obtain ⟨z,r,_,_⟩ := observed g h n
  have t := enough g h r.2
  rw [agree g h r.2 (by omega : w.length-1+m ≤ z.length),read,r.2,Option.getD_some]
  have p := List.take_prefix (w.length-1+m) (z.take (w.length-1+n))
  rwa [List.take_take,min_eq_left (by omega)] at p

theorem zero (g : Standard w) (h : Active w) : read w 0 = w.dropLast := by
  rw [read,One.zero (legal g) (live h),Option.getD_some,Nat.add_zero,
    List.take_of_length_le (by rw [List.length_dropLast])]

theorem one {a} (g : Standard (w ++ [a+1])) (pos : 0 < a) :
    read (w ++ [a+1]) 1 = w ++ [a] := by
  have h : Active (w ++ [a+1]) := by simp [Active,initial,pos]
  obtain ⟨z,r,p,l⟩ := observed g h 1
  have u : w.length < z.length := by
    have := enough g h r.2
    simpa using this
  obtain ⟨_,_,pre,k⟩ := shape (legal g) (n := w.length) (by simp) r.2
  apply List.ext_getElem
  · simpa using l
  intro i hi hj
  have t := List.prefix_iff_getElem?.mp p i hi
  simp only [List.length_append,List.length_singleton] at hj
  rcases (Nat.le_of_lt_succ hj).lt_or_eq with b|rfl
  · rw [pre i b,List.getElem?_append_left b,List.getElem?_eq_getElem b] at t
    rw [List.getElem_append_left b];exact (Option.some.inj t).symm
  · specialize k u
    rw [t] at k
    simp at k
    simpa using k

theorem descends (g : Standard w) (h : Active w) (n) : read w n < w := by
  obtain ⟨z,e,p,_⟩ := observed g h n
  exact lt_of_le_of_lt (below_iff (x := ⟨_,standard g h n⟩) (y := ⟨z,.next g ⟨_,e⟩⟩) |>.mpr
    (reach_prefix (legal (.next g ⟨_,e⟩)) p)) (step_lt (legal g) ⟨_,e⟩)

theorem original (g : Standard w) (h : Active w) (e : instruction w d = some y) :
    read w (y.length - (w.length-1)) = y := by
  have := enough g h e
  rw [agree g h e (by omega),Nat.add_sub_of_le (by omega),List.take_length]

end Googology.Y.One.Spine
