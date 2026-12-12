import GoogologyProofs.Y.One.DoubleLimit

namespace Googology.Y.One.Cross
open BM4

def m := initial [1,3,3]
def up (d : ℕ) := terminal m.extract 2 d
def tape (d : ℕ) := tab (2+d*2) (lifted m 2 0)
def out (d : ℕ) := rebuild m 2 d (up d)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem lower : (m.col 0).height = 0 ∧ (m.col 1).height = 1 ∧
    (m.col 1).parent 0 = 0 ∧ (m.col 2).height = 1 ∧ (m.col 2).parent 0 = 0 ∧
    m.roof 2 = 2 ∧ ascends m 0 0 1 = true := by decide +kernel

theorem upper : (m.extract.col 2).height = 1 ∧
    (m.extract.col 2).parent 0 = 0 ∧ m.extract.roof 2 = 1 := by decide +kernel

theorem root (d) : (up d).root = 0 := by simp [up,terminal,upper.1,upper.2.1]

theorem run (d) : resolve m 2 d = some (out d) := by
  rw [resolve,dite_eq_left (by rw [lower.2.2.2.1];decide),
    ite_eq_right (by rw [lower.2.2.2.2.2.1];decide)]
  rw [resolve,dite_eq_left (by rw [upper.1];decide),ite_eq_left upper.2.2];rfl

theorem cap (d i : ℕ) (h : i ≤ d) :
    (up d).value (i*2) = 1 ∧ (up d).value (i*2+1) = 2 := by
  have f := Period.read (by decide : 0 < 2) upper.1 upper.2.1 d
  have a : origin 2 0 (i*2) = 0 := by unfold origin;split <;> omega
  have b : origin 2 0 (i*2+1) = 1 := by unfold origin;split <;> omega
  unfold up
  rw [f (i*2) (by omega),f (i*2+1) (by omega),a,b]
  decide +kernel

theorem even_col (d i : ℕ) (h : i ≤ d) :
    (cell (tape d) (i*2)).height = i ∧
    ∀ r, r < i → (cell (tape d) (i*2)).parent r = (i-1)*2 := by
  unfold tape
  rw [read_tab (by omega)]
  cases i with
  | zero => exact ⟨by decide +kernel,fun _ a => (Nat.not_lt_zero _ a).elim⟩
  | succ i =>
    have a : origin 2 0 ((i+1)*2) = 0 := by unfold origin;split <;> omega
    have b : ((i+1)*2-2)/2 = i := by omega
    simp only [lifted,ite_eq_right (show ¬ (i+1)*2 < 2 by omega),a,ite_true,Nat.sub_zero,
      b,lower.1,lower.2.2.2.1,mul_one,stretch]
    refine ⟨by omega,fun r g => ?_⟩
    simp [show r-i = 0 by omega,lower.2.2.2.2.1,bump]

theorem odd_col (d i : ℕ) (h : i ≤ d) :
    (cell (tape d) (i*2+1)).height = i+1 ∧
    ∀ r, r < i+1 → (cell (tape d) (i*2+1)).parent r = i*2 := by
  unfold tape
  rw [read_tab (by omega)]
  cases i with
  | zero =>
    refine ⟨by decide +kernel,fun r g => ?_⟩
    rw [show r = 0 by omega];decide +kernel
  | succ i =>
    have a : origin 2 0 ((i+1)*2+1) = 1 := by unfold origin;split <;> omega
    have b : ((i+1)*2+1-2)/2 = i := by omega
    simp only [lifted,ite_eq_right (show ¬ (i+1)*2+1 < 2 by omega),a,ite_eq_right (show (1:ℕ) ≠ 0 by decide),
      lower.2.2.2.2.2.2,ite_true,Nat.sub_zero,b,lower.1,lower.2.1,lower.2.2.2.1,mul_one,stretch]
    refine ⟨by omega,fun r g => ?_⟩
    simp [show r-(i+1) = 0 by omega,lower.2.2.1,bump]

end Googology.Y.One.Cross
