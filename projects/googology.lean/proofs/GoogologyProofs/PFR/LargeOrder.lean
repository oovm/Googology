module
public import GoogologyProofs.PFR.SlotPowerGap

@[expose] public section

namespace Googology.PFR

/-! ## At most one large order can enter the same affine slot -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem slotCoefficient {n w g b f a X m d : ℕ} (hs : RootSlot n w g b)
    (hw : 1 < w) (ht : ¬ Tall d n) (hgf : a = g*f) (han : a ∣ n-b)
    (hnb : b ≤ n) (hx : 0 < X) (hxm : X ≤ m) (hm : 6 ≤ m) (hd : a ∣ X*(n+6)) :
    a ≤ (m+1)^(d+2) := by
  obtain ⟨k,l,hkl,_,hb⟩ := shortSlot hs ht hw
  have hg : g ∣ a := ⟨f,hgf⟩
  have hh := hb X m hx hxm (hg.trans hd)
  have hb' : a ∣ X*(b+6) := by
    rw [show n+6 = n-b+(b+6) by omega,Nat.mul_add] at hd
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right han X)).mp hd
  have h1 := Nat.le_of_dvd (Nat.mul_pos hx (Nat.succ_pos _)) hb'
  have h2 : b+6 ≤ (m+1)^(d+1) := by
    rw [pow_succ,Nat.mul_comm]
    exact hh.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [pow_succ,Nat.mul_comm]
  exact h1.trans (Nat.mul_le_mul (by omega) h2)

theorem twoLargeImpossible {n a i j u d : ℕ} (ha : 0 < a) (he : n+6 = 3^u*(2*u+6))
    (hp : a*(3^i*3^j) ≤ n) (hi : 3^u ∣ a*3^i) (hj : 3^u ∣ a*3^j)
    (hg : (2*u+7)^(d+3) < 3^u)
    (hc : ∀ X : ℕ, 0 < X → X ≤ 2*u+6 → a ∣ X*(n+6) → a ≤ (2*u+7)^(d+2)) : False := by
  obtain ⟨X,hX⟩ := hi
  have hx : 0 < X := by
    have h0 := Nat.mul_pos ha (Nat.pow_pos (n:=i) (show 0 < 3 by decide))
    rw [hX] at h0;exact Nat.pos_of_mul_pos_left h0
  have hm : X*3^j < 2*u+6 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^u)
    rw [← Nat.mul_assoc,← hX,Nat.mul_assoc,← he];omega
  have hxm := (Nat.le_mul_of_pos_right X (Nat.pow_pos (n:=j) (show 0 < 3 by decide))).trans hm.le
  have hjm := (Nat.le_mul_of_pos_left (3^j) hx).trans hm.le
  have hd : a ∣ X*(n+6) := by
    rw [he,← Nat.mul_assoc,Nat.mul_comm X,← hX]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hu := Nat.le_of_dvd (Nat.mul_pos ha (Nat.pow_pos (by decide))) hj
  have h1 := hu.trans (Nat.mul_le_mul (hc X hx hxm hd) (show 3^j ≤ 2*u+7 by omega))
  rw [← pow_succ] at h1
  exact not_lt.mpr h1 hg

end Googology.PFR
