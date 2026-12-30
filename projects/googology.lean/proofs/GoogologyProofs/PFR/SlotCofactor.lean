module
public import GoogologyProofs.PFR.BinaryDepth
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Googology.PFR

/-! ## A positive cofactor controls both the binary depth and the translated intercept -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem slotCofactor {n w g b z M : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n)
    (hw : 0 < w) (he : n+6 = 3^z*M) (hd : 3^z ∣ g*w) :
    ∃ X k : ℕ, 0 < X ∧ X < M ∧ g*w = 3^z*X ∧ 2^k ∣ 2*X ∧
      3^z ≤ b+6 ∧ b+6 ≤ 6*(X+1)^k := by
  obtain ⟨X,hX⟩ := hd
  have hg := (slotIdentity h).1
  have hn' := (slotIdentity h).2
  have hx : 0 < X := by
    have hh := Nat.mul_pos hg hw
    rw [hX] at hh;exact Nat.pos_of_mul_pos_left hh
  have hxm : X < M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^z)
    rw [← hX,← he];omega
  obtain ⟨k,hk,_,hb⟩ := slotBinaryDepth h hn
  have hd' : g ∣ X*(n+6) := by
    rw [he,← Nat.mul_assoc,Nat.mul_comm X,← hX]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨X,k,hx,hxm,hX,?_,?_,hb X hx hd'⟩
  · have hv := hk.trans (dvd_mul_right (g*2) w)
    rw [Nat.mul_comm g 2,Nat.mul_assoc,hX,← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc] at hv
    have hcp := ((show Nat.Coprime 2 3 by decide).pow_left k).pow_right z
    exact hcp.dvd_of_dvd_mul_left hv
  · have hdv : 3^z ∣ n+6 := he.symm ▸ dvd_mul_right _ _
    rw [hn',Nat.add_assoc] at hdv
    exact Nat.le_of_dvd (Nat.succ_pos _) ((Nat.dvd_add_right (show 3^z ∣ g*w from ⟨X,hX⟩)).mp hdv)

theorem slotQuadratic {n w g b z M : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n)
    (hw : 0 < w) (he : n+6 = 3^z*M) (hd : 3^z ∣ g*w) :
    z ≤ 2+(Nat.log 2 M+1)^2 := by
  obtain ⟨X,k,hx,hxm,_,hk,hl,hr⟩ := slotCofactor h hn hw he hd
  let L := Nat.log 2 M+1
  have hm : M < 2^L := Nat.lt_pow_succ_log_self (by decide) M
  have hh := Nat.le_of_dvd (by omega : 0 < 2*X) hk
  have hkl : k ≤ L := by
    by_contra! hgt
    have hv := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+1 ≤ k from hgt)
    rw [pow_succ] at hv;omega
  have hm' : X+1 ≤ 3^L := hxm.trans_le (hm.le.trans (Nat.pow_le_pow_left (by decide) L))
  have hh' := (hl.trans hr).trans (Nat.mul_le_mul (show 6 ≤ 3^2 by decide)
    ((Nat.pow_le_pow_left hm' k).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hkl)))
  rw [← pow_mul,← pow_add,← pow_two] at hh'
  exact Nat.le_of_not_gt (fun hlt => not_lt.mpr hh' (Nat.pow_lt_pow_right (by decide) hlt))

end Googology.PFR
