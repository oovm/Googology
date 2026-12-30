module
public import GoogologyProofs.PFR.TraceWeight

@[expose] public section

namespace Googology.PFR

/-! ## A linear bound in terms of the available path length -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem marginAbsorbs {u t : ℕ} (hu : 65536 ≤ u) (ht : u < 9*t^2) :
    2 < t ∧ 2*u+6 < 3^t := by
  have hl : 16 ≤ Nat.log 2 u := Nat.le_log_of_pow_le (by decide) hu
  have hL := (binaryRoom hl).trans_le (Nat.pow_log_le_self 2 (by omega : u ≠ 0))
  have hh : Nat.log 2 u+3 < t := by
    by_contra! he
    have := Nat.pow_le_pow_left he 2
    omega
  have hu' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  have h1 : 2*u+6 < 2^(Nat.log 2 u+3) := by
    rw [show Nat.log 2 u+3 = (Nat.log 2 u).succ+2 by omega,pow_add];omega
  exact ⟨by omega,h1.trans_le ((Nat.pow_le_pow_right (by decide) hh.le).trans
    (Nat.pow_le_pow_left (by decide) _))⟩

theorem linearFromDepth {u z k d X b : ℕ} (hu : 65536 ≤ u) (hz : z < u)
    (hgap : u < 9*(u-z)^2) (hx : X < 3^(u-z)*(2*u+6)) (hk : k ≤ d)
    (hl : 3^z ≤ b+6) (hr : b+6 ≤ 6*(X+1)^k) : u < 2*(d+1)*(u-z) := by
  let t := u-z
  obtain ⟨ht,hm⟩ := marginAbsorbs hu hgap
  have h1 : X+1 ≤ 3^(2*t) := by
    rw [Nat.two_mul,pow_add]
    exact (show X+1 ≤ 3^t*(2*u+6) from hx).trans (Nat.mul_le_mul_left _ hm.le)
  have h2 := (hl.trans hr).trans (Nat.mul_le_mul (show 6 ≤ 3^2 by decide)
    ((Nat.pow_le_pow_left h1 k).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hk)))
  rw [← pow_mul,← pow_add] at h2
  have hv := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h2
  rw [show 2*(d+1)*(u-z) = 2*t*d+2*t by unfold t;ring]
  unfold t at *;omega

end Googology.PFR
