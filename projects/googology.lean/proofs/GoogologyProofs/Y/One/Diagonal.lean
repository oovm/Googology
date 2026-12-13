import GoogologyProofs.Y.One.Value

namespace Googology.Y.One.Diagonal

/-- At height r+1 move through the parent one row lower. Stop at a gap
or a peak; only an edge above the new position continues the walk. -/
def walk (m : Layer) (r i : ℕ) : ℕ :=
  if _h : r < (m.col i).height then
    let p := (m.col i).parent r
    if r+1 < (m.col p).height then walk m r p else p
  else i
termination_by i
decreasing_by exact m.backward i r _h

def sparse (m : Layer) : Layer where
  value := m.roof
  prior i := match (m.col i).height with
    | 0 => i
    | r+1 => walk m r i

theorem peak (m : Layer) (i : ℕ) :
    (m.atRow (m.col i).height).parent i = none := by
  unfold Layer.col
  rw [Layer.climb]
  split
  next e => exact e
  next p e =>
    have lt := (Layer.decreases e).2
    change (m.atRow ((m.next.col i).height+1)).parent i = none
    rw [Layer.atRow, Function.iterate_succ_apply]
    exact peak m.next i
termination_by m.value i
decreasing_by assumption

private theorem follow {m : Layer} {i r z : ℕ} (edge : r < (m.col i).height)
    (miss : (m.atRow (r+1)).seek i z = none) :
    let p := (m.col i).parent r
    (¬ (0 < (m.atRow (r+1)).value p ∧ (m.atRow (r+1)).value p < z)) ∧
    (m.atRow (r+1)).seek p z = none := by
  have prior : (m.atRow (r+1)).prior i = (m.col i).parent r := by
    rw [Layer.atRow, Function.iterate_succ_apply']
    change (m.atRow r).next.prior i = _
    simp [Layer.next, m.edge i r edge]
  rw [Layer.seek, prior, dite_eq_left (m.backward i r edge)] at miss
  split at miss
  · contradiction
  next h => exact ⟨h,miss⟩

private theorem ground {m : Layer} {r j : ℕ} (pos : 0 < (m.atRow r).value j) :
    0 < m.value j := by
  induction r generalizing m with
  | zero => exact pos
  | succ r ih =>
    rw [Layer.atRow, Function.iterate_succ_apply] at pos
    have p : 0 < m.next.value j := ih pos
    cases e : m.parent j with
    | none => simp [Layer.next,e] at p
    | some a => exact (Layer.hit e).2.1.trans (Layer.hit e).2.2

/-- A stop above a gap is already the compressed address. A stop on a
peak can be skipped for this threshold, and has the same compressed address. -/
theorem walk_spec {m : Layer} {i r z : ℕ} (edge : r < (m.col i).height)
    (miss : (m.atRow (r+1)).seek i z = none) :
    let p := walk m r i
    p < i ∧ 0 < m.value p ∧ (p = ancestor m.col r i ∨
      ((m.col p).height = r+1 ∧ z ≤ m.roof p ∧
        ancestor m.col r p = ancestor m.col r i)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let j := (m.col i).parent r
    have lt : j < i := m.backward i r edge
    have skip : ancestor m.col r i = ancestor m.col r j := by
      rw [ancestor, link, ite_eq_left edge, dite_eq_left lt]
    obtain ⟨bad,rest⟩ := follow edge miss
    dsimp only
    rw [walk, dite_eq_left edge, skip]
    dsimp only
    split
    next high =>
      change r+1 < (m.col j).height at high
      obtain ⟨left,pos,alt⟩ := ih j lt (by omega) rest
      exact ⟨left.trans lt,pos,alt⟩
    next low =>
      change ¬ r+1 < (m.col j).height at low
      have positive : 0 < m.value j := by
        have pos : 0 < (m.atRow r).value j := (Layer.hit (m.edge i r edge)).2.1
        exact ground pos
      refine ⟨lt,positive,?_⟩
      by_cases gap : ¬ r < (m.col j).height
      · left
        rw [ancestor, link, ite_eq_right gap, dite_eq_right (lt_irrefl _)]
      · have top : (m.col j).height = r+1 := by omega
        have pos : 0 < (m.atRow (r+1)).value j := by
          rw [show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
          exact (Layer.decreases (m.edge j r (by omega))).1
        have cap := m.cap j
        rw [top] at cap
        exact Or.inr ⟨top,by rw [← cap]; exact le_of_not_gt (fun h => bad ⟨pos,h⟩),rfl⟩

private theorem prior_succ {m : Layer} {i r : ℕ} (e : (m.col i).height = r+1) :
    m.extract.prior i = ancestor m.col r i := by
  change (match (m.col i).height with | 0 => i | s+1 => ancestor m.col s i) = _
  rw [e]

theorem seek (m : Layer) (i z : ℕ) (le : z ≤ m.roof i) :
    (sparse m).seek i z = m.extract.seek i z := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases e : (m.col i).height with
    | zero =>
      have a : (sparse m).prior i = i := by simp [sparse,e]
      have b : m.extract.prior i = i := by
        change (match (m.col i).height with | 0 => i | r+1 => ancestor m.col r i) = _
        rw [e]
      rw [Layer.seek, Layer.seek.eq_1 m.extract, a, b, dite_eq_right (lt_irrefl _),
        dite_eq_right (lt_irrefl _)]
    | succ r =>
      have miss := peak m i
      rw [e] at miss
      change (m.atRow (r+1)).seek i ((m.atRow (r+1)).value i) = none at miss
      have top := m.cap i
      rw [e] at top
      rw [top] at miss
      obtain ⟨lt,positive,alt⟩ := walk_spec (by omega : r < (m.col i).height) miss
      have a : (sparse m).prior i = walk m r i := by simp [sparse,e]
      rw [Layer.seek, a, dite_eq_left lt]
      rcases alt with eq | ⟨ph,ge,same⟩
      · rw [Layer.seek.eq_1 m.extract i z, prior_succ e, ← eq, dite_eq_left lt]
        have read : (sparse m).value = m.extract.value := rfl
        rw [read]
        split
        · rfl
        next bad =>
          have pos := (m.climb_le _).2.2 positive
          exact ih _ lt (le_of_not_gt (fun h => bad ⟨pos,h⟩))
      · have lower := le.trans ge
        have bad : ¬ (0 < (sparse m).value (walk m r i) ∧ (sparse m).value (walk m r i) < z) :=
          fun h => (not_lt_of_ge lower) h.2
        rw [ite_eq_right bad, ih _ lt lower]
        have b : m.extract.prior (walk m r i) = m.extract.prior i := by
          rw [prior_succ ph,prior_succ e,same]
        have left := Layer.extract_prior (m := m) (i := walk m r i) (by omega)
        rw [Layer.seek, dite_eq_left left, b, Layer.seek.eq_1 m.extract i z,
          dite_eq_left (Layer.extract_prior (m := m) (i := i) (by omega))]

theorem parent (m : Layer) (i : ℕ) :
    (sparse m).parent i = m.extract.parent i := seek m i _ le_rfl

theorem next (m : Layer) : (sparse m).next = m.extract.next := by
  have v : (sparse m).value = m.extract.value := rfl
  simp only [Layer.next,parent,v]

theorem diagram (m : Layer) (i : ℕ) :
    (sparse m).climb i = m.extract.climb i := by
  rw [Layer.climb, Layer.climb.eq_1 m.extract, parent, next]
  rfl

end Googology.Y.One.Diagonal
