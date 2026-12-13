import GoogologyProofs.Y.One.SumCopy

namespace Googology.Y.One.SumRow
open BM4

variable {m t : Layer} {n i j : ℕ}

structure First (m t : Layer) (n : ℕ) : Prop where
  edge : ∀ i, i ≤ n → t.parent (1+i) = some i
  diff : ∀ i, i ≤ n → t.next.value (1+i) = m.value i
  prior : ∀ i, 0 < i → i ≤ n → m.prior i = i-1
  one : m.value 0 = 1
  out : ∀ i, ¬i ≤ n → m.parent i = none ∧ t.next.parent (1+i) = none

structure Match (m t : Layer) (n : ℕ) : Prop where
  col : ∀ i, i ≤ n → Over i (m.col i) (t.col (1+i))
  roof : ∀ i, i ≤ n → t.roof (1+i) = m.roof i

theorem First.parent (h : First m t n) (b : i ≤ n) :
    t.next.parent (1+i) = (m.parent i).map (1+·) := by
  have seek (k z : ℕ) (p : 0 < k) (u : k ≤ n) (g : 1 < z) :
      t.next.seek (1+k) z = (m.seek k z).map (1+·) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have e : t.next.prior (1+(k+1)) = 1+k := by simp [Layer.next,h.edge _ u,Nat.add_comm]
      rw [Layer.seek,Layer.seek.eq_1 m,e,h.prior _ p u,Nat.add_sub_cancel,dite_eq_left (by omega),
        dite_eq_left (by omega),h.diff k (by omega)]
      split
      · rfl
      next no =>
        exact ih (by by_contra! hz;rw [show k = 0 by omega,h.one] at no;omega) (by omega)
  by_cases u : m.value i ≤ 1
  · rw [Layer.stop ((h.diff _ b).trans_le u),Layer.stop u];rfl
  rw [Layer.parent,Layer.parent,h.diff _ b]
  exact seek i _ (by by_contra! z;rw [show i = 0 by omega,h.one] at u;omega) b (by omega)

theorem First.matching (h : First m t n) : Match m t n := by
  have upper (k) (u : k ≤ n) : t.next.roof (1+k) = m.roof k ∧
      Offset.Moved 1 (m.col k) (t.next.col (1+k)) := by
    have a : Offset.Aligned 1 m.next t.next.next := by
      apply Offset.Aligned.of_prior
      · intro i
        change (match t.next.parent (1+i) with
          | none => 0 | some j => t.next.value (1+i) - t.next.value j) =
          (match m.parent i with | none => 0 | some j => m.value i - m.value j)
        by_cases b : i ≤ n
        · simp only [h.parent b,h.diff _ b]
          cases f : m.parent i with
          | none => rfl
          | some j => simp [h.diff _ ((Layer.hit f).1.le.trans b)]
        · simp [(h.out i b).1,(h.out i b).2]
      · intro i
        change (t.next.parent (1+i)).getD (1+i) = 1+(m.parent i).getD i
        by_cases b : i ≤ n
        · simp only [h.parent b]
          cases m.parent i <;> rfl
        · simp [(h.out i b).1,(h.out i b).2]
    unfold Layer.roof Layer.col
    rw [Layer.climb,Layer.climb.eq_1 m,h.parent u]
    cases e : m.parent k with
    | none => exact ⟨h.diff k u,rfl,fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    | some p =>
      obtain ⟨v,c⟩ := a.summit k
      refine ⟨v,congrArg Nat.succ c.ht,?_⟩
      intro r hr
      cases r with
      | zero => rfl
      | succ r => exact c.par r (Nat.lt_of_succ_lt_succ hr)
  constructor
  · intro k u
    obtain ⟨_,c⟩ := upper k u
    unfold Layer.col
    rw [Layer.climb.eq_1 t,h.edge k u]
    exact ⟨congrArg Nat.succ c.ht,rfl,fun r l => c.par _ l⟩
  · intro k u
    unfold Layer.roof
    rw [Layer.climb,h.edge k u]
    exact (upper k u).1

theorem Match.link_eq (h : Match m t n) (b : i ≤ n) (r) :
    link t.col (r+1) (1+i) = 1+link m.col r i := by
  simp only [link,(h.col i b).ht,Nat.add_lt_add_iff_right]
  split
  next l => exact (h.col _ b).par _ l
  · rfl

theorem Match.ancestor_eq (h : Match m t n) (b : i ≤ n) (r) :
    ancestor t.col (r+1) (1+i) = 1+ancestor m.col r i := by
  induction i using Nat.strongRecOn with
  | ind k ih =>
    rw [ancestor,ancestor.eq_1 m.col,h.link_eq b]
    by_cases g : link m.col r k < k
    · rw [dite_eq_left (by omega),dite_eq_left g,ih _ g (by omega)]
    · rw [dite_eq_right (by omega),dite_eq_right g]

theorem Match.ascends_eq (h : Match m t n) (b : i ≤ n) (r j) :
    ascends t (r+1) (1+j) (1+i) = ascends m r j i := by
  induction i using Nat.strongRecOn with
  | ind k ih =>
    rw [ascends,ascends.eq_1 m,h.link_eq b]
    by_cases g : link m.col r k < k
    · simp only [Nat.add_le_add_iff_left,Nat.add_left_cancel_iff,dite_eq_left g,
        dite_eq_left (show 1+link m.col r k < 1+k by omega),ih _ g (by omega)]
    · simp only [Nat.add_le_add_iff_left,Nat.add_left_cancel_iff,dite_eq_right g,
        dite_eq_right (show ¬ 1+link m.col r k < 1+k by omega)]

theorem Match.extract (h : Match m t n) (a : Anchored m n)
    (out : ∀ i, n < i → m.roof i = 1 ∧ t.roof (1+i) = 1) :
    Offset.Aligned 1 m.extract t.extract := by
  have val (i) : t.extract.value (1+i) = m.extract.value i := by
    by_cases b : i ≤ n
    · exact h.roof i b
    · exact (out i (by omega)).2.trans (out i (by omega)).1.symm
  have prior (i) (big : 1 < m.extract.value i) :
      t.extract.prior (1+i) = 1+m.extract.prior i := by
    change 1 < m.roof i at big
    have b : i ≤ n := by
      by_contra! l
      rw [(out i l).1] at big;omega
    have pos : 0 < (m.col i).height := a.active b (big.trans_le (m.climb_le i).1)
    change (match (t.col (1+i)).height with
      | 0 => 1+i | r+1 => ancestor t.col r (1+i)) =
      1 + (match (m.col i).height with | 0 => i | r+1 => ancestor m.col r i)
    rw [(h.col i b).ht]
    cases e : (m.col i).height with
    | zero => omega
    | succ r => exact h.ancestor_eq b r
  refine ⟨val,fun i => ?_⟩
  by_cases sm : m.extract.value i ≤ 1
  · rw [Layer.stop sm,Layer.stop ((val i).trans_le sm)];rfl
  have seek (k z : ℕ) (u : k ≤ n) (p : 1 < m.extract.value k) (g : 1 < z) :
      t.extract.seek (1+k) z = (m.extract.seek k z).map (1+·) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rw [Layer.seek,Layer.seek.eq_1 m.extract,prior k p,val]
      by_cases l : m.extract.prior k < k
      · rw [dite_eq_left (by omega),dite_eq_left l]
        split
        · rfl
        next no =>
          have pos := (m.climb_le _).2.2 (a.pos _ (l.le.trans u))
          change 0 < m.extract.value (m.extract.prior k) at pos
          exact ih _ l (l.le.trans u) (by omega)
      · rw [dite_eq_right (by omega),dite_eq_right l];rfl
  rw [Layer.parent,Layer.parent,val]
  apply seek _ _ _ (by omega) (by omega)
  by_contra! l
  change ¬m.roof i ≤ 1 at sm
  exact sm (out i l).1.le

end Googology.Y.One.SumRow
