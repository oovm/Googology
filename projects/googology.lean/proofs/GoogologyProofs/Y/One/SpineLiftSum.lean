import GoogologyProofs.Y.One.SpineLiftRows

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {w : Word} {n i r p : ℕ}

/-- Every added row repeats the bottom parent, so reconstruction is
successive summation along the original bottom parent chain. -/
theorem ZeroLift.sum (h : ZeroLift m n) (bot : Bottom m 0 n) (inside : i ≤ n)
    (low : r < (m.col n).height) (e : m.parent i = some p) :
    liftValue m n i r = liftValue m n i (r+1) + liftValue m n p r := by
  have back := (Layer.hit e).1
  have cellAt := h.cell_at bot (by omega : 0 < i) inside
  have live := (bot (by omega : 0 < i) inside).1
  have id : (m.col i).parent 0 = p := Option.some.inj ((m.edge i 0 live).symm.trans e)
  have pred : (cell (liftTape m n) (n+i)).parent r = n+p := by
    rw [cellAt]
    simp [stretch,bump,Nat.sub_eq_zero_of_le low.le,id,Nat.add_comm]
  unfold liftValue
  rw [integrate,dite_eq_left ⟨by rw [cellAt];simp only [stretch];omega,by rw [pred];omega⟩,pred]

theorem ZeroLift.original (h : ZeroLift m n) (bot : Bottom m 0 n) (inside : i ≤ n) :
    liftValue m n i (m.col n).height = m.value i - (if i = n then 1 else 0) := by
  have eq := h.upper_rows bot inside (Nat.zero_le _)
  rw [Nat.add_zero] at eq
  exact Nat.eq_sub_of_add_eq eq

theorem Node.lift_digit (g : Node w) (len : w.length = n+1) (h : ZeroLift (initial w) n)
    (inside : i ≤ n) : digit w i = liftValue (initial w) n i 0 := by
  have pos := h.positive
  have root : (rebuild (initial w) n 2 (liftedTop (initial w) n)).root = 0 := h.root
  rw [g.read_resolved len h.run (by rw [root];omega)]
  simp only [rebuild,h.root,Nat.sub_zero,liftValue,liftTape]

end Googology.Y.One.Spine
