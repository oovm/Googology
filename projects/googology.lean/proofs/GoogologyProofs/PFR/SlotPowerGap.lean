module
public import GoogologyProofs.PFR.ShortSlot

@[expose] public section

namespace Googology.PFR

/-! ## An integer separation between a short path bound and the first exponential factor -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem slotPowerGap {u d : ℕ} (hu : 3^(d+10) ≤ u) :
    (2*u+7)^(d+3) < 3^u := by
  let k := Nat.log 3 u
  have hpos : 0 < u := lt_of_lt_of_le (Nat.pow_pos (by decide)) hu
  have hk : d+10 ≤ k := Nat.le_log_of_pow_le (by decide) hu
  have h1 : k*k < u := by
    have hh := (squareRoom k (by omega)).trans (Nat.pow_log_le_self 3 hpos.ne')
    omega
  have h2 : 2*u+7 ≤ 3^(k+2) := by
    have hh : u < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide) u
    have hp := (Nat.pow_le_pow_right (show 0 < 3 by decide) (show 2 ≤ k+1 by omega))
    rw [pow_succ _ (k+1)]
    omega
  have h3 : (k+2)*(d+3) < u := by
    have hh := Nat.mul_le_mul_left (k+2) (show d+3+2 ≤ k by omega)
    rw [Nat.mul_add,Nat.add_mul k 2 k] at hh
    omega
  have hh := Nat.pow_le_pow_left h2 (d+3)
  rw [← pow_mul] at hh
  exact hh.trans_lt (Nat.pow_lt_pow_right (by decide) h3)

theorem seedPowerGap {u : ℕ} (hu : T (2*longHorizon+85) ≤ u) :
    (2*u+7)^(graham 1+1+3) < 3^u := by
  have hh := horizonRoom
  exact slotPowerGap ((Nat.pow_le_pow_right (show 0 < 3 by decide)
    (show graham 1+1+10 ≤ 2*longHorizon+85 by omega)).trans ((te _).trans hu))

end Googology.PFR
