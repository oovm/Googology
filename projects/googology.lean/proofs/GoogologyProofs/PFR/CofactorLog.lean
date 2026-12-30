module
public import GoogologyProofs.PFR.SlotCofactor
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Googology.PFR

/-! ## An explicit gap below the seed exponent, without assuming a short graph -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem binaryRoom {l : ℕ} (hl : 16 ≤ l) : 32*(l+3)^2 < 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2 l,show (l+1+3)^2 = (l+3)^2+2*l+7 by ring]
    have he : 2*l+7 ≤ (l+3)^2 := by rw [show (l+3)^2 = l*l+6*l+9 by ring];omega
    omega

theorem cofactorLog {u t : ℕ} (hu : 65536 ≤ u) :
    Nat.log 2 (3^t*(2*u+6))+1 ≤ 2*t+(Nat.log 2 u+3) := by
  have h1 : 3^t ≤ 2^(2*t) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) t
  have h2 : 2*u+6 < 2^(Nat.log 2 u+3) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
    rw [show Nat.log 2 u+3 = (Nat.log 2 u).succ+2 by omega,pow_add];omega
  apply Nat.log_lt_of_lt_pow (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)).ne'
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ h1).trans_lt (Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos (by decide)))

end Googology.PFR
