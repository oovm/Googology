module
public import GoogologyProofs.PFR.SlotSquare

@[expose] public section

namespace Googology.PFR

/-! ## Every descent leaves a factor of two in the loss, including the last edge to two -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem slotBinaryDepth {n w g b : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n) :
    ∃ k : ℕ, 2^k ∣ g*2 ∧ (1 < w → 2^k ∣ g) ∧
      ∀ X : ℕ, 0 < X → g ∣ X*(n+6) → b+6 ≤ 6*(X+1)^k := by
  induction h with
  | root => exact ⟨0,by simp,by simp,fun _ _ _ => by simp⟩
  | @descend w g b p c h hp hc he ih =>
    obtain ⟨k,_,hk,hb⟩ := ih
    have hw : 1 < w := by rw [he];exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hc)
    have h2 := slotParity h hn hw
    have hn' : n+6 = g*c*p+(b+6) := by
      rw [(slotIdentity h).2,he,← Nat.mul_assoc,Nat.add_assoc]
    have hb' (X : ℕ) (hx : 0 < X) (hd : g*c ∣ X*(n+6)) : g*c+b+6 ≤ 6*(X+1)^(k+1) := by
      have h0 := hb X hx ((dvd_mul_right g c).trans hd)
      rw [hn',Nat.mul_add] at hd
      have hh : g*c ∣ X*(b+6) := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right (g*c) p) X)).mp hd
      have h1 := (Nat.le_of_dvd (Nat.mul_pos hx (Nat.succ_pos _)) hh).trans (Nat.mul_le_mul_left X h0)
      rw [pow_succ,← Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ X]
      omega
    have hkg := hk hw
    refine ⟨k+1,?_,?_,hb'⟩
    · rw [pow_succ]
      exact Nat.mul_dvd_mul (hkg.trans (dvd_mul_right _ _)) (dvd_refl _)
    · intro hp1
      have ho := hp.eq_two_or_odd
      rw [he] at h2
      have hc2 := (Nat.prime_two.dvd_mul.mp h2).resolve_right (by omega)
      rw [pow_succ]
      exact Nat.mul_dvd_mul hkg hc2

end Googology.PFR
