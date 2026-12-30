module
public import GoogologyProofs.PFR.RootSlot

@[expose] public section

namespace Googology.PFR

/-! ## Even predecessors and a uniform bound for the additive term -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem slotShape {n w g b : ℕ} (hs : RootSlot n w g b) :
    (w = n ∧ g = 1 ∧ b = 0) ∨ ∃ p : ℕ, p.Prime ∧ w = p-1 ∧ 0 < b := by
  cases hs with
  | root => exact Or.inl ⟨rfl,rfl,rfl⟩
  | @descend w g b p c h hp hc _ =>
    exact Or.inr ⟨p,hp,rfl,Nat.add_pos_left (Nat.mul_pos (slotIdentity h).1 hc) _⟩

theorem slotParity {n w g b : ℕ} (hs : RootSlot n w g b) (hn : 12 ∣ n) (hw : 1 < w) :
    2 ∣ w := by
  rcases slotShape hs with ⟨he,_,_⟩ | ⟨p,hp,he,_⟩
  · rw [he];exact dvd_trans (by decide : 2 ∣ 12) hn
  · have := hp.eq_two_or_odd;omega

theorem slotSlope {n w g b : ℕ} (hs : RootSlot n w g b) (hn : 12 ∣ n) (hw : 2 < w) :
    b = 0 ∨ (12 ∣ g ∧ b+6 < 2*g) := by
  induction hs with
  | root => exact Or.inl rfl
  | @descend w g b p c h hp hc he ih =>
    have hp3 : 3 < p := by omega
    have hw' : p ≤ w := he.symm ▸ Nat.le_mul_of_pos_left p hc
    have hc2 : 2 ≤ c := by
      have hv := slotParity h hn (by omega)
      by_contra! hh
      rw [show c = 1 by omega,Nat.one_mul] at he
      have := hp.eq_two_or_odd;omega
    right
    rcases ih (by omega) with hb | ⟨hd,hb⟩
    · have hn' : 12 ∣ g*c*p := by
        have hh := (slotIdentity h).2
        rw [he,hb,Nat.add_zero,← Nat.mul_assoc] at hh
        exact hh ▸ hn
      have h2 : 2 ∣ g*c := (Nat.prime_two.dvd_mul.mp (dvd_trans (by decide : 2 ∣ 12) hn')).resolve_right
        (fun hd => (by omega : ¬ p = 2) ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd))
      have h3 : 3 ∣ g*c := (Nat.prime_three.dvd_mul.mp (dvd_trans (by decide : 3 ∣ 12) hn')).resolve_right
        (fun hd => (by omega : ¬ p = 3) ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd))
      have h4 : 4 ∣ g*c := by
        have hh := (by decide : 4 ∣ 12).trans hn'
        obtain ⟨x,hx⟩ := h2
        rw [hx,Nat.mul_assoc] at hh
        have hv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (show 2*2 ∣ 2*(x*p) from hh)
        have hx2 := (Nat.prime_two.dvd_mul.mp hv).resolve_right
          (fun hd => (by omega : ¬ p = 2) ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd))
        omega
      have hg := Nat.mul_pos (slotIdentity h).1 hc
      constructor <;> omega
    · have hh := Nat.mul_le_mul_left g hc2
      exact ⟨dvd_mul_of_dvd_left hd c,by omega⟩

end Googology.PFR
