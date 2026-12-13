import GoogologyProofs.Y.One.SpineLiftReturn

namespace Googology.Y.One.Spine

variable {m : Layer} {i j q r : ℕ}

/-- Coincident values and parent addresses in one layer. The columns
need not be adjacent and need not have the same immediate predecessor. -/
structure Siblings (m : Layer) (i j : ℕ) : Prop where
  val : m.value i = m.value j
  par : m.parent i = m.parent j

theorem siblings_of_prior (val : m.value i = m.value j)
    (eq : m.prior i = m.prior j) (left : m.prior i < i) (right : m.prior j < j) :
    Siblings m i j := by
  refine ⟨val,?_⟩
  rw [Layer.parent,Layer.parent,Layer.seek,Layer.seek.eq_1 m j,
    dite_eq_left left,dite_eq_left right,val,eq]

theorem Siblings.next (h : Siblings m i j) : Siblings m.next i j := by
  have val : m.next.value i = m.next.value j := by simp only [Layer.next,h.par,h.val]
  cases e : m.parent j with
  | none =>
    have z : m.next.value j = 0 := by simp [Layer.next,e]
    exact ⟨val,by rw [Layer.stop (show m.next.value i ≤ 1 by omega),Layer.stop (by omega)]⟩
  | some p =>
    have left := h.par.trans e
    exact siblings_of_prior val (by simp [Layer.next,e,left])
      (by simpa [Layer.next,left] using (Layer.hit left).1)
      (by simpa [Layer.next,e] using (Layer.hit e).1)

theorem Siblings.summit {m : Layer} (h : Siblings m i j) : m.climb i = m.climb j := by
  rw [Layer.climb,Layer.climb.eq_1 m j]
  cases e : m.parent i with
  | none => rw [h.par.symm.trans e,h.val]
  | some p =>
    have rest := summit h.next
    rw [h.par.symm.trans e,rest]
termination_by m.value i
decreasing_by exact (Layer.decreases e).2

theorem Siblings.column (h : Siblings m i j) : m.col i = m.col j :=
  congrArg Layer.Summit.tower h.summit

theorem Siblings.roof (h : Siblings m i j) : m.roof i = m.roof j :=
  congrArg Layer.Summit.top h.summit

theorem Siblings.extract (h : Siblings m i j) : Siblings m.extract i j := by
  have val : m.extract.value i = m.extract.value j := h.roof
  cases ht : (m.col i).height with
  | zero =>
    have a : m.extract.prior i = i := by
      change (match (m.col i).height with | 0 => i | r+1 => ancestor m.col r i) = i
      rw [ht]
    have b : m.extract.prior j = j := by
      change (match (m.col j).height with | 0 => j | r+1 => ancestor m.col r j) = j
      rw [← h.column,ht]
    refine ⟨val,?_⟩
    rw [Layer.parent,Layer.parent,Layer.seek,Layer.seek.eq_1 m.extract j,
      dite_eq_right (by omega),dite_eq_right (by omega)]
  | succ r =>
    have a : m.extract.prior i = ancestor m.col r i := by
      change (match (m.col i).height with | 0 => i | t+1 => ancestor m.col t i) = _
      rw [ht]
    have b : m.extract.prior j = ancestor m.col r j := by
      change (match (m.col j).height with | 0 => j | t+1 => ancestor m.col t j) = _
      rw [← h.column,ht]
    have li : link m.col r i < i := by
      rw [link,ite_eq_left (by omega)];exact m.backward _ _ (by omega)
    have lj : link m.col r j < j := by
      have lt : r < (m.col j).height := by rw [← h.column];omega
      rw [link,ite_eq_left lt];exact m.backward _ _ lt
    have same : link m.col r i = link m.col r j := by
      simp only [link,← h.column,ite_eq_left (show r < (m.col i).height by omega)]
    rw [ancestor,dite_eq_left li] at a
    rw [ancestor,dite_eq_left lj] at b
    exact siblings_of_prior val (by rw [a,b,same])
      (a.trans_le (ancestor_le _ _ _ ) |>.trans_lt li)
      (b.trans_le (ancestor_le _ _ _ ) |>.trans_lt lj)

theorem Siblings.ascend (h : Siblings m i j) (left : q < i) (right : q < j) (r : ℕ) :
    ascends m r q i = ascends m r q j := by
  rw [ascends,ascends.eq_1 m r q j,ite_eq_right left.not_ge,ite_eq_right right.not_ge]
  by_cases hi : r < (m.col i).height
  · have hj : r < (m.col j).height := by rwa [← h.column]
    simp only [link,ite_eq_left hi,ite_eq_left hj,dite_eq_left (m.backward i r hi),
      dite_eq_left (m.backward j r hj)]
    rw [h.column]
  · simp only [link,← h.column,ite_eq_right hi,dite_eq_right (lt_irrefl _)]

end Googology.Y.One.Spine
