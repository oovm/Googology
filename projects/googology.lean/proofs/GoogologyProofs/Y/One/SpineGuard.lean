import GoogologyProofs.Y.One.SpineVisit

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {j n i r a b : ℕ}

/-- An inherited pointer may cross the boundary only at a unit.
A unit ends the search for any strictly larger positive value. -/
def Guard (m : Layer) (j n : ℕ) : Prop :=
  ∀ i, j ≤ i → i ≤ n → j ≤ m.prior i ∨ m.value i = 1

theorem Guard.search (g : Guard m j n) (lo : j ≤ i) (hi : i ≤ n)
    (nz : m.value i ≠ 1) (big : 1 < a) (e : m.seek i a = some b) : j ≤ b := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have l := (g i lo hi).resolve_right nz
    rw [Layer.seek] at e
    split at e
    next p =>
      split at e
      next => rwa [← Option.some.inj e]
      next miss => exact ih _ p l (p.le.trans hi) (by omega) e
    · contradiction

theorem Guard.parent (g : Guard m j n) (lo : j ≤ i) (hi : i ≤ n)
    (e : m.parent i = some b) : j ≤ b := by
  have lt : 1 < m.value i := lt_of_le_of_lt (Layer.hit e).2.1 (Layer.hit e).2.2
  exact g.search lo hi lt.ne' lt e

theorem Guard.next (g : Guard m j n) : Guard m.next j n := by
  intro i lo hi
  left
  simp only [Layer.next]
  cases e : m.parent i with
  | none => exact lo
  | some b => exact g.parent lo hi e

theorem Guard.row (g : Guard m j n) (r : ℕ) : Guard (m.atRow r) j n := by
  induction r with
  | zero => exact g
  | succ r ih =>
    rw [Layer.atRow,Function.iterate_succ_apply']
    exact ih.next

theorem Guard.edge (g : Guard m j n) (lo : j ≤ i) (hi : i ≤ n)
    (h : r < (m.col i).height) : j ≤ (m.col i).parent r :=
  (g.row r).parent lo hi (m.edge i r h)

theorem ancestor_floor (lo : j ≤ i) (hi : i ≤ n)
    (edge : ∀ x, j ≤ x → x ≤ n → r < (m.col x).height → j ≤ (m.col x).parent r) :
    j ≤ ancestor m.col r i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ancestor]
    split
    next lt =>
      refine ih _ lt ?_ (lt.le.trans hi)
      unfold link
      split
      · exact edge _ lo hi (by assumption)
      · exact lo
    · exact lo

theorem Guard.extract (g : Guard m j n) : Guard m.extract j n := by
  intro i lo hi
  left
  change j ≤ (match (m.col i).height with
    | 0 => i
    | r+1 => ancestor m.col r i)
  cases (m.col i).height with
  | zero => exact lo
  | succ r => exact ancestor_floor lo hi (fun _ h b l => g.edge h b l)

theorem Guard.resolve {m : Layer} (g : Guard m j n) (lo : j ≤ n) {d : ℕ} {o : Output}
    (e : One.resolve m n d = some o) : j ≤ o.root := by
  rw [One.resolve] at e
  split at e
  next h =>
    split at e
    next =>
      obtain rfl := Option.some.inj e
      exact g.edge lo le_rfl (by omega : (m.col n).height-1 < (m.col n).height)
    next =>
      obtain ⟨z,p,rfl⟩ := Option.map_eq_some_iff.mp e
      exact Guard.resolve (o := z) g.extract lo p
  · contradiction
termination_by m.value n
decreasing_by apply Layer.extract_lt;assumption

/-- The boundary column has a unit first difference. Only the bottom
row may point left of the boundary. -/
structure Wall (m : Layer) (j n : ℕ) : Prop where
  base : m.next.value j = 1
  edge : ∀ i, j < i → i ≤ n → 0 < (m.col i).height ∧ j ≤ (m.col i).parent 0

theorem Wall.guard (g : Wall m j n) : Guard m.next j n := by
  intro i lo hi
  rcases lo.eq_or_lt with rfl|l
  · exact .inr g.base
  have h := g.edge _ l hi
  have e : m.parent i = some ((m.col i).parent 0) := m.edge i 0 h.1
  left
  simpa only [Layer.next,e,Option.getD_some] using h.2

theorem Wall.high_edge (g : Wall m j n) (lo : j ≤ i) (hi : i ≤ n)
    (h : r+1 < (m.col i).height) : j ≤ (m.col i).parent (r+1) := by
  have e := m.edge i (r+1) h
  rw [Layer.atRow,Function.iterate_succ_apply] at e
  exact (g.guard.row r).parent lo hi e

theorem Wall.hit (g : Wall m j n) (lo : j ≤ i) (hi : i ≤ n)
    (big : 1 < a) (le : a ≤ m.next.value i) : ∃ p, m.next.seek i a = some p := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have l : j < i := lt_of_le_of_ne lo (by rintro rfl;have := g.base;omega)
    have h := g.edge _ l hi
    let b := (m.col i).parent 0
    have back : b < i := m.backward _ _ h.1
    have e : m.parent i = some b := m.edge i 0 h.1
    have prev : m.next.prior i = b := by simp [Layer.next,e]
    have pos : 0 < m.next.value b := by
      rcases (show j ≤ b from h.2).eq_or_lt with eq|lt
      · rw [← eq,g.base];decide
      · have eh := g.edge _ lt (back.le.trans hi)
        exact (Layer.decreases (m := m) (a := b) (m.edge b 0 eh.1)).1
    rw [Layer.seek,prev,dite_eq_left back]
    split
    · exact ⟨_,rfl⟩
    next miss => exact ih b back h.2 (back.le.trans hi) (by omega)

theorem Wall.unit (g : Wall m j n) (lo : j ≤ i) (hi : i ≤ n)
    (h : (m.col i).height = 1) (pos : 0 < m.roof i) : m.roof i = 1 := by
  by_contra ne
  have v : m.next.value i = m.roof i := by
    have eq := m.cap i
    rw [h] at eq
    exact eq
  obtain ⟨p,e⟩ := g.hit lo hi (a := m.next.value i) (by omega) le_rfl
  have step : m.next.parent i = some p := e
  have b : 1 < (m.col i).height := by
    have z : m.parent i = some ((m.col i).parent 0) := m.edge _ _ (by omega : 0 < (m.col i).height)
    unfold Layer.col
    rw [Layer.climb,z]
    simp only
    rw [Layer.climb,step]
    exact Nat.lt_succ_of_le (Nat.succ_pos _)
  omega

theorem Wall.extract (g : Wall m j n) (anc : Anchored m n) : Guard m.extract j n := by
  intro i lo hi
  by_cases unit : m.roof i = 1
  · exact .inr unit
  left
  change j ≤ (match (m.col i).height with
    | 0 => i
    | r+1 => ancestor m.col r i)
  cases h : (m.col i).height with
  | zero => exact lo
  | succ r =>
    cases r with
    | zero => exact (unit (g.unit lo hi h ((m.climb_le i).2.2 (anc.pos _ hi)))).elim
    | succ r => exact ancestor_floor lo hi (fun _ l u e => g.high_edge l u e)

end Googology.Y.One.Spine
