import GoogologyProofs.Y.One.SpineLiftZero

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {n i : ℕ}

/-- In a single block the entire bottom parent chain ends at zero. -/
theorem Bottom.to_zero (bot : Bottom m 0 n) (hi : i ≤ n) : ascends m 0 0 i = true := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ascends]
    split
    next le => simp [Nat.eq_zero_of_le_zero le]
    next pos =>
      obtain ⟨live,_,back⟩ := bot (by omega : 0 < i) hi
      rw [show link m.col 0 i = (m.col i).parent 0 by simp [link,live],dite_eq_left back]
      exact ih _ back (back.le.trans hi)

def liftTape (m : Layer) (n : ℕ) := tab (n+2*n) (lifted m n 0)

theorem ZeroLift.positive (h : ZeroLift m n) : 0 < n := by
  by_contra! z
  have live := h.live
  rw [Nat.eq_zero_of_le_zero z,h.start] at live
  omega

theorem ZeroLift.head (h : ZeroLift m n) : cell (liftTape m n) n = m.col n := by
  have pos := h.positive
  unfold liftTape
  rw [read_tab (by omega)]
  simp [lifted,origin,stretch,bump,h.start]

/-- The first interior columns and the second head all receive
the same extra bottom rows. The endpoint uses the old tip. -/
theorem ZeroLift.cell_at (h : ZeroLift m n) (bot : Bottom m 0 n)
    (pos : 0 < i) (hi : i ≤ n) :
    cell (liftTape m n) (n+i) = stretch (m.col i) 0 n 0 (m.col n).height := by
  unfold liftTape
  rw [read_tab (by omega)]
  rcases hi.eq_or_lt with rfl|lt
  · simp [lifted,origin,h.start,Nat.div_self pos]
  simp only [lifted,origin,ite_eq_right (show ¬n+i < n by omega),Nat.add_sub_cancel_left,
    Nat.sub_zero,Nat.zero_add,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,h.start,
    ite_eq_right pos.ne',bot.to_zero lt.le,ite_true,Nat.one_mul]

end Googology.Y.One.Spine
