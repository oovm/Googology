module
public import GoogologyProofs.PFR.ActualWindow
public import Mathlib.Data.Nat.Dist

@[expose] public section

namespace Googology.PFR

/-! ## An integer version of the relative separation bound for smooth numbers -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-- The sole external estimate in the argument. Its proof in the paper uses
Matveev, Corollary 2.3, for at most 56 logarithms over the rationals. -/
def SmoothSeparation : Prop :=
  ∀ T M x y : ℕ, 2^18 ≤ T → 0 < M → SmallSupport M → M ≤ 2^(T*T) →
    2 ≤ x → x ≤ T*T+shiftCap → 0 < y → SmallSupport y → y ≤ M*(x+shiftCap) →
    y ≠ M*x → M < 2^(2^504*(Nat.log 2 T+1)^2)*Nat.dist y (M*x)

theorem windowScale {T M x y : ℕ} (hw : ShiftWindow T M x y) :
    y ≤ M*(x+shiftCap) ∧ 2^T*Nat.dist y (M*x) ≤ shiftCap*M := by
  obtain ⟨h1,h2⟩ := hw
  rw [Nat.mul_add,Nat.mul_add M,Nat.mul_left_comm M (2^T),Nat.mul_comm M shiftCap] at h1
  rw [Nat.mul_left_comm M (2^T)] at h2
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos T)
    rw [Nat.mul_add M,Nat.mul_add,Nat.mul_comm M shiftCap]
    have := Nat.le_mul_of_pos_left (shiftCap*M) (Nat.two_pow_pos T);omega
  · rcases le_total (M*x) y with h|h
    · rw [Nat.dist_eq_sub_of_le_right h,Nat.mul_sub];omega
    · rw [Nat.dist_eq_sub_of_le h,Nat.mul_sub];omega

theorem separationThreshold {r : ℕ} (hr : 528 ≤ r) : 2^504*(r+1)^2+17 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have h : (r+1+1)^2 ≤ (r+1)^2*2 := by
      have ht := Nat.mul_le_mul_left r (show 2 ≤ r by omega)
      rw [show (r+1+1)^2 = r*r+4*r+4 by ring,show (r+1)^2 = r*r+2*r+1 by ring]
      omega
    have hh := Nat.mul_le_mul_left (2^504) h
    rw [← Nat.mul_assoc] at hh
    rw [pow_succ 2 r];omega

theorem impossibleWindow (sep : SmoothSeparation) {T M x y : ℕ}
    (ht : 2^528 ≤ T) (hw : SmoothWindow T M x y) : False := by
  obtain ⟨hm,hp,hM,hx,hx',hy,hs,hneq,h⟩ := hw
  obtain ⟨hu,hd⟩ := windowScale h
  have hg := sep T M x y (by omega) hm hp hM (by omega) hx' hy hs hu hneq
  have hr := Nat.le_log_of_pow_le (by decide : 1 < 2) ht
  have hl := (separationThreshold hr).trans (Nat.pow_log_le_self 2 (by omega : T ≠ 0))
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  rw [pow_add,Nat.mul_comm _ (2^17)] at hh
  have hb := (Nat.mul_le_mul_right (Nat.dist y (M*x)) hh).trans hd
  rw [Nat.mul_assoc] at hb
  exact (not_lt.mpr hb) (Nat.mul_lt_mul_of_pos_left hg (by decide : 0 < shiftCap))

end Googology.PFR
