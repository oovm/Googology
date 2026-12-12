import GoogologyProofs.Y.One.Taper

namespace Googology.Y.One
open BM4
theorem Layer.no_edge (m : Layer) (i : ℕ) : (m.atRow (m.col i).height).parent i = none := by
  unfold col
  rw [climb]
  split
  next e => exact e
  next p e =>
    have smaller := (decreases e).2
    change (m.atRow ((m.next.col i).height+1)).parent i = none
    rw [atRow,Function.iterate_succ_apply]
    exact m.next.no_edge i
termination_by m.value i
decreasing_by assumption

namespace Chart
variable {s : Tape} {r i : ℕ} (c : Chart s)

private def masked (s : Tape) (r i : ℕ) :=
  if r ≤ Zero.ht s i then Zero.read s i r else 0

private structure Match (s : Tape) (r : ℕ) (m : Layer) : Prop where
  val : ∀ i, i < s.length → m.value i = masked s r i
  prev : ∀ i, i < s.length → m.prior i = Zero.inherited s i r

/-- Removing a value cannot introduce an earlier hit. It is enough to know
that the successful dense search ended at a cell which was retained. -/
private theorem seek_agree {m : Layer} {d : Zero.Row} (a : Match s r m)
    (b : Zero.Matches d s r) {p z} (kept : r ≤ Zero.ht s p)
    (hi : i < s.length) (e : d.scan i z = some p) : m.seek i z = some p := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [Zero.Row.scan, b.prev i hi] at e
    rw [Layer.seek, a.prev i hi]
    split at e
    next h =>
      have l := h.trans hi
      rw [dite_eq_left h, a.val _ l,masked]
      rw [b.value _ l] at e
      split at e
      next u =>
        have eq := Option.some.inj e
        subst p
        rw [ite_eq_left kept,ite_eq_left ⟨Zero.positive _ _ _,u⟩]
      next u =>
        rw [ite_eq_right (by split <;> omega)]
        exact ih _ h l e
    · contradiction

include c

private theorem dense (r : ℕ) : Zero.Matches (Zero.row (Zero.word s) r) s r := by
  obtain ⟨_,m⟩ := c.marked
  induction r with
  | zero =>
    refine ⟨?_,fun _ _ => rfl⟩
    intro i hi
    change (Zero.word s)[i]?.getD 1 = _
    rw [List.getElem?_eq_getElem (by simpa using hi),Zero.word_get];rfl
  | succ r ih => exact ih.next m c.stack

private theorem parent {m : Layer} (a : Match s r m) (hi : i < s.length)
    (u : r < Zero.ht s i) : m.parent i = some (Zero.par s i r) := by
  obtain ⟨_,mk⟩ := c.marked
  have b := c.dense r
  have e := b.hit mk c.stack hi u
  rw [Zero.Row.parent,b.value _ hi] at e
  rw [Layer.parent,a.val _ hi,masked,ite_eq_left u.le]
  exact seek_agree a b (c.support _ hi r u) hi e

omit c in
private theorem absent {m : Layer} (a : Match s r m) (hi : i < s.length)
    (z : Zero.ht s i ≤ r) : m.parent i = none := by
  apply Layer.stop
  rw [a.val _ hi,masked,Zero.past z]
  split <;> omega

private theorem rows (r) : Match s r ((initial (Zero.word s)).atRow r) := by
  induction r with
  | zero =>
    refine ⟨?_,fun _ _ => rfl⟩
    intro i hi
    change (Zero.word s)[i]?.getD 1 = _
    rw [List.getElem?_eq_getElem (by simpa using hi),Zero.word_get,masked,ite_eq_left (Nat.zero_le _)]
    rfl
  | succ r ih =>
    have next : (initial (Zero.word s)).atRow (r+1) =
        ((initial (Zero.word s)).atRow r).next := Function.iterate_succ_apply' _ _ _
    rw [next]
    constructor
    · intro i hi
      by_cases u : r < Zero.ht s i
      · obtain ⟨_,mk⟩ := c.marked
        have back : Zero.par s i r < i := (mk.back i hi r u).1
        have kept : r ≤ Zero.ht s (Zero.par s i r) := c.support i hi r u
        simp only [Layer.next,c.parent ih hi u,ih.val _ hi,ih.val _ (back.trans hi),
          masked,ite_eq_left u.le,ite_eq_left kept,ite_eq_left (show r+1 ≤ Zero.ht s i from u)]
        rw [Zero.active mk hi u]
        exact Nat.add_sub_cancel _ _
      · simp [Layer.next,absent ih hi (le_of_not_gt u),masked,show ¬ r+1 ≤ Zero.ht s i by omega]
    · intro i hi
      by_cases u : r < Zero.ht s i
      · simp [Layer.next,c.parent ih hi u,Zero.inherited,u]
      · simp [Layer.next,absent ih hi (le_of_not_gt u),Zero.inherited,u]

theorem column (hi : i < s.length) :
    let m := initial (Zero.word s)
    Zero.SameColumn (m.col i) (cell s i) ∧ m.roof i = 1 := by
  let m := initial (Zero.word s)
  have height : (m.col i).height = Zero.ht s i := by
    apply le_antisymm
    · by_contra! lt
      have e := m.edge _ _ lt
      rw [absent (c.rows _) hi le_rfl] at e
      contradiction
    · by_contra! lt
      have e := c.parent (c.rows _) hi lt
      have no : (m.atRow (m.col i).height).parent i = none :=
        Layer.no_edge m i
      rw [no] at e
      contradiction
  refine ⟨⟨height,?_⟩,?_⟩
  · intro l hl
    have u : l < (m.col i).height := by rw [height];exact hl
    exact Option.some.inj ((m.edge i l u).symm.trans (c.parent (c.rows _) hi hl))
  · change m.roof i = 1
    rw [← m.cap,height,(c.rows _).val i hi,masked,ite_eq_left le_rfl,Zero.past le_rfl]

end Chart
end Googology.Y.One
