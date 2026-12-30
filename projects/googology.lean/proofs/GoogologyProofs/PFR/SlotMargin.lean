module
public import GoogologyProofs.PFR.CofactorLog

@[expose] public section

namespace Googology.PFR

/-! ## The loss on every path misses the first exponent by more than a third of its square root -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem ternaryMargin {u z t : ℕ} (hu : 65536 ≤ u) (ht : u = z+t)
    (hz : z ≤ 2+(Nat.log 2 (3^t*(2*u+6))+1)^2) : u < 9*t^2 := by
  let L := Nat.log 2 u+3
  have hl : 16 ≤ Nat.log 2 u := Nat.le_log_of_pow_le (by decide) hu
  have hL : 32*L^2 < u := (binaryRoom hl).trans_le (Nat.pow_log_le_self 2 (by omega : u ≠ 0))
  have h0 : 19 ≤ L := by unfold L;omega
  have hh : z ≤ 2+(2*t+L)^2 := hz.trans (Nat.add_le_add_left
    (Nat.pow_le_pow_left (cofactorLog hu) 2) _)
  have h2 : L+2 ≤ L^2 := by
    have hc := Nat.mul_le_mul_right L (show 2 ≤ L by omega);rw [pow_two];omega
  have h3 : L < t := by
    by_contra! he
    have h4 := Nat.pow_le_pow_left (show 2*t+L ≤ 3*L by omega) 2
    rw [mul_pow] at h4;omega
  have h4 := Nat.pow_le_pow_left (show 2*t+L+1 ≤ 3*t by omega) 2
  rw [show (2*t+L+1)^2 = (2*t+L)^2+4*t+2*L+1 by ring,mul_pow] at h4
  omega

theorem slotMargin {n w g b u z : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n)
    (hw : 0 < w) (he : n+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u) (hd : 3^z ∣ g*w) :
    z < u ∧ u < 9*(u-z)^2 := by
  let j := min u z
  have hj : 3^j ∣ g*w := Nat.pow_dvd_of_le_of_pow_dvd (min_le_right u z) hd
  have ht : u = j+(u-j) := by unfold j;omega
  have he' : n+6 = 3^j*(3^(u-j)*(2*u+6)) := by
    rw [he,← Nat.mul_assoc,← pow_add,← ht]
  have hh := ternaryMargin hu ht (slotQuadratic h hn hw he' hj)
  have hlt : z < u := by
    by_contra! hx
    rw [show j = u from min_eq_left hx,Nat.sub_self] at hh
    omega
  rw [show j = z from min_eq_right hlt.le] at hh
  exact ⟨hlt,hh⟩

end Googology.PFR
