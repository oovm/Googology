import GoogologyProofs.Y.One.Unit

namespace Googology.Y.One.Offset
open BM4

structure Moved (k : ℕ) (c b : Column) : Prop where
  ht : b.height = c.height
  par : ∀ r, r < c.height → b.parent r = k + c.parent r

structure Aligned (k : ℕ) (m t : Layer) : Prop where
  val : ∀ a, t.value (k+a) = m.value a
  parent : ∀ a, t.parent (k+a) = (m.parent a).map (k+·)

variable {m t : Layer} {k : ℕ}

theorem start (u w : List ℕ) (one : w.head? = some 1) :
    Aligned u.length (initial w) (initial (u ++ w)) := by
  let s := initial w
  let b := initial (u ++ w)
  let l := u.length
  have v (a) : b.value (l+a) = s.value a := by
    simp [s,b,l,initial,List.getElem?_append_right]
  have z : s.value 0 = 1 := by simp [s,initial,← List.head?_eq_getElem?,one]
  have shift (a y : ℕ) (hy : 1 < y) (ha : 0 < a) :
      b.seek (l+a) y = (s.seek a y).map (l+·) := by
    induction a with
    | zero => omega
    | succ a ih =>
      have p : b.prior (l+(a+1)) = l+a := by change l+(a+1)-1 = l+a;omega
      have q : s.prior (a+1) = a := rfl
      rw [Layer.seek,Layer.seek.eq_1 s,p,q,dite_eq_left (by omega),dite_eq_left (by omega),v]
      split
      · rfl
      next no =>
        apply ih
        by_contra! h
        exact no (by rw [show a = 0 by omega,z];omega)
  refine ⟨v,fun i => ?_⟩
  change b.parent (l+i) = (s.parent i).map (l+·)
  by_cases h : s.value i ≤ 1
  · rw [Layer.stop h,Layer.stop ((v i).trans_le h)];rfl
  unfold Layer.parent
  rw [v]
  exact shift i _ (by omega) (by by_contra! he;rw [show i = 0 by omega,z] at h;omega)

namespace Aligned
theorem of_prior (v : ∀ i, t.value (k+i) = m.value i)
    (p : ∀ i, t.prior (k+i) = k + m.prior i) : Aligned k m t := by
  refine ⟨v,fun i => ?_⟩
  unfold Layer.parent
  rw [v]
  generalize m.value i = y
  induction i using Nat.strongRecOn with
  | ind a ih =>
    rw [Layer.seek,Layer.seek.eq_1 m,p,v]
    by_cases g : m.prior a < a
    · rw [dite_eq_left (by omega),dite_eq_left g]
      split
      · rfl
      · exact ih _ g
    · rw [dite_eq_right (by omega),dite_eq_right g];rfl

variable (h : Aligned k m t)
include h

theorem next : Aligned k m.next t.next := by
  have v (i) : t.next.value (k+i) = m.next.value i := by
    simp only [Layer.next,h.parent,h.val]
    cases m.parent i <;> simp [h.val]
  have p (i) : t.next.prior (k+i) = k + m.next.prior i := by
    simp only [Layer.next,h.parent]
    cases m.parent i <;> rfl
  exact of_prior v p

omit h in
theorem summit {m t : Layer} (a : Aligned k m t) (i) : t.roof (k+i) = m.roof i ∧ Moved k (m.col i) (t.col (k+i)) := by
  unfold Layer.roof Layer.col
  rw [Layer.climb,Layer.climb.eq_1 m,a.parent]
  cases e : m.parent i with
  | none => exact ⟨a.val i,rfl,fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
  | some p =>
    obtain ⟨v,c⟩ := summit a.next i
    refine ⟨v,congrArg Nat.succ c.ht,?_⟩
    intro r hr
    cases r with
    | zero => rfl
    | succ r => exact c.par r (Nat.lt_of_succ_lt_succ hr)
termination_by m.value i
decreasing_by exact (Layer.decreases e).2

theorem edge (r i) : link t.col r (k+i) = k + link m.col r i := by
  have a := (h.summit i).2
  unfold link
  rw [a.ht]
  split
  next g => exact a.par _ g
  · rfl

theorem root (r i) : ancestor t.col r (k+i) = k + ancestor m.col r i := by
  induction i using Nat.strongRecOn with
  | ind a ih =>
    rw [ancestor,ancestor.eq_1 m.col,h.edge]
    by_cases g : link m.col r a < a
    · rw [dite_eq_left (by omega),dite_eq_left g,ih _ g]
    · rw [dite_eq_right (by omega),dite_eq_right g]

theorem extract : Aligned k m.extract t.extract := by
  have p (i) : t.extract.prior (k+i) = k + m.extract.prior i := by
    change (match (t.col (k+i)).height with
      | 0 => k+i | r+1 => ancestor t.col r (k+i)) =
      k + (match (m.col i).height with | 0 => i | r+1 => ancestor m.col r i)
    rw [(h.summit i).2.ht]
    cases (m.col i).height with
    | zero => rfl
    | succ r => exact h.root r i
  have v (i) : t.extract.value (k+i) = m.extract.value i := (h.summit i).1
  exact of_prior v p

end Aligned
end Googology.Y.One.Offset
