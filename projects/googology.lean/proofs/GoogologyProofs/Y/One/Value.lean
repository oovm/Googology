import GoogologyProofs.Y.One.Progress

namespace Googology.Y.One
open BM4

namespace Layer

def atRow (m : Layer) (r : ℕ) := Layer.next^[r] m

theorem edge (m : Layer) (i r) (u : r < (m.col i).height) :
    (m.atRow r).parent i = some ((m.col i).parent r) := by
  induction r generalizing m with
  | zero =>
    unfold col at u ⊢
    rw [climb] at u ⊢
    split at u
    · exact (Nat.not_lt_zero _ u).elim
    next p e => exact e
  | succ r ih =>
    unfold col at u ⊢
    rw [climb] at u ⊢
    split at u
    · exact (Nat.not_lt_zero _ u).elim
    next p e =>
      rw [atRow,Function.iterate_succ_apply]
      exact ih m.next (Nat.lt_of_succ_lt_succ u)

theorem cap (m : Layer) (i) :
    (m.atRow (m.col i).height).value i = m.roof i := by
  unfold col roof
  rw [climb]
  split
  · rfl
  next p e =>
    have smaller := (decreases e).2
    change (m.atRow ((m.next.col i).height+1)).value i = m.next.roof i
    rw [atRow,Function.iterate_succ_apply]
    exact m.next.cap i
termination_by m.value i
decreasing_by assumption

theorem split_value (m : Layer) (i r) (u : r < (m.col i).height) :
    (m.atRow r).value i =
    (m.atRow (r+1)).value i + (m.atRow r).value ((m.col i).parent r) := by
  have e := m.edge i r u
  have := (hit e).2.2
  have nextRow : m.atRow (r+1) = (m.atRow r).next := Function.iterate_succ_apply' _ _ _
  rw [nextRow]
  simp only [next,e]
  omega

theorem parent_height (m : Layer) (i r) (u : r < (m.col i).height) :
    r ≤ (m.col ((m.col i).parent r)).height := by
  let a := (m.col i).parent r
  have pos : 0 < (m.atRow r).value a := (hit (m.edge i r u)).2.1
  suffices ∀ (d : Layer) (l : ℕ), 0 < (d.atRow l).value a → l ≤ (d.col a).height from
    this m r pos
  intro d l
  induction l generalizing d with
  | zero => exact fun _ => Nat.zero_le _
  | succ l ih =>
    intro lo
    have nz : d.parent a ≠ none := by
      intro z
      have empty (q) : (d.atRow (q+1)).value a = 0 := by
        induction q with
        | zero => change d.next.value a = 0; simp [next,z]
        | succ q h =>
          have e : (d.atRow (q+1)).parent a = none := stop (by omega)
          rw [show d.atRow (q+1+1) = (d.atRow (q+1)).next from
            Function.iterate_succ_apply' _ _ _]
          simp [next,e]
      exact (empty l).not_gt lo
    rw [atRow,Function.iterate_succ_apply] at lo
    unfold col
    rw [climb]
    split
    · contradiction
    · exact Nat.succ_le_succ (ih _ lo)

end Layer

theorem positive {s : Tape} {cap : ℕ → ℕ}
    (pos : ∀ i, i < s.length → 0 < cap i) {i} (hi : i < s.length) (r) :
    0 < integrate s cap i r := by
  rw [integrate]
  split
  · exact Nat.add_pos_left (positive pos hi (r+1)) _
  · exact pos i hi
termination_by (cell s i).height-r
decreasing_by omega

/-- A difference at row b propagates unchanged down the column if
all lower links and their left endpoints are unchanged. -/
theorem propagate {m : Layer} {s : Tape} {cap : ℕ → ℕ} {i b δ : ℕ}
    (old : ∀ a, a < i → ∀ r, r ≤ (m.col a).height →
      integrate s cap a r = (m.atRow r).value a)
    (bound : b ≤ (m.col i).height) (kept : b ≤ (cell s i).height)
    (same : ∀ r, r < b → (cell s i).parent r = (m.col i).parent r)
    (start : integrate s cap i b + δ = (m.atRow b).value i)
    {r} (hr : r ≤ b) : integrate s cap i r + δ = (m.atRow r).value i := by
  induction hr using Nat.decreasingInduction with
  | self => exact start
  | of_succ l lt ih =>
    have u := lt.trans_le bound
    have back := m.backward i l u
    rw [integrate,dite_eq_left ⟨lt.trans_le kept,by rwa [same l lt]⟩,same l lt,
      old _ back l (m.parent_height i l u),m.split_value i l u]
    omega

theorem prefix_value {m : Layer} {s : Tape} {cap : ℕ → ℕ} {n : ℕ}
    (cols : ∀ a, a < n → cell s a = m.col a)
    (ceiling : ∀ a, a < n → cap a = m.roof a)
    (i) (hi : i < n) (r) (hr : r ≤ (m.col i).height) :
    integrate s cap i r = (m.atRow r).value i := by
  induction i using Nat.strongRecOn generalizing r with
  | ind i ih =>
    have e := cols i hi
    apply propagate (s := s) (cap := cap) (m := m) (δ := 0)
      (fun a ha => ih a ha (ha.trans hi)) le_rfl (by rw [e]) (by simp [e]) _ hr
    rw [integrate,dite_eq_right (by rw [e];omega),ceiling i hi,Nat.add_zero,m.cap]

end Googology.Y.One
