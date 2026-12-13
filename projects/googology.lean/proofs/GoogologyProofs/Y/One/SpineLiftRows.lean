import GoogologyProofs.Y.One.SpineLiftCell

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {n i r : ℕ}

def liftValue (m : Layer) (n i r : ℕ) :=
  integrate (liftTape m n) (liftedTop m n).value (n+i) r

/-- At the start of the copy, the added height is precisely the
height of the pending column. The value there is the old root. -/
theorem ZeroLift.start_value (h : ZeroLift m n) :
    liftValue m n 0 (m.col n).height = m.value 0 := by
  have src := h.period (i := 0) (Nat.zero_le n)
  rw [ite_eq_right h.positive.ne,h.base] at src
  have eq := m.cap 0
  rw [h.start] at eq
  change m.value 0 = m.roof 0 at eq
  unfold liftValue
  rw [integrate,dite_eq_right (by rw [Nat.add_zero,h.head];omega),src,eq,h.base]

/-- At the old rows the entire first copy is recovered. The only
correction is the lowered tip at the head of the following copy. -/
theorem ZeroLift.upper_rows (h : ZeroLift m n) (bot : Bottom m 0 n)
    (inside : i ≤ n) (row : r ≤ (m.col i).height) :
    liftValue m n i ((m.col n).height+r) + (if i = n then 1 else 0) =
      (m.atRow r).value i := by
  induction i using Nat.strongRecOn generalizing r with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · rw [h.start] at row
      rw [Nat.eq_zero_of_le_zero row,ite_eq_right h.positive.ne,Nat.add_zero,Nat.add_zero]
      exact h.start_value
    have cellAt := h.cell_at bot pos inside
    induction row using Nat.decreasingInduction with
    | self =>
      unfold liftValue
      rw [integrate,dite_eq_right (by rw [cellAt];simp only [stretch];omega),
        h.period inside,m.cap]
      split
      next e => rw [e,h.peak]
      · omega
    | of_succ r lt next =>
      let p := (m.col i).parent r
      have back : p < i := m.backward i r lt
      have pred : (cell (liftTape m n) (n+i)).parent ((m.col n).height+r) = n+p := by
        rw [cellAt]
        simp [stretch,bump,p,Nat.add_comm]
      have same := ih p back (back.le.trans inside) (m.parent_height i r lt)
      rw [ite_eq_right (by omega : p ≠ n),Nat.add_zero] at same
      unfold liftValue at next same ⊢
      rw [integrate,dite_eq_left ⟨by rw [cellAt];simp only [stretch];omega,
        by rw [pred];omega⟩,pred,same,m.split_value _ _ lt]
      rw [← Nat.add_assoc] at next
      unfold p
      omega

end Googology.Y.One.Spine
