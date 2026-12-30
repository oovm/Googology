module
public import GoogologyProofs.PFR.TopEquation

@[expose] public section

namespace Googology.PFR

/-! ## The two residues at slope five -/

def SeventeenRow (a b d u : ℕ) : Prop :=
  (d = 1 ∧ a%20 = 19 ∧ b%20 = 19 ∧ u%4 = 2) ∨
  (d = 3 ∧ a%20 = 11 ∧ b%20 = 3 ∧ u%4 = 1)

theorem topSeventeenRows {a b d u s : ℕ} (he : TopEquation a b d u s)
    (ht : 25 ∣ 2^a*3^b+4) : SeventeenRow a b d u := by
  obtain ⟨hs,ha,hb⟩ := he
  have hw : 4 ∣ 2^s := pow_dvd_pow 2 hs
  have h5 := reduceTwoPeriod (by decide : 1 < 5) (by decide : 2^4%5 = 1) u
  have h : 25 ∣ 2^(a%20)*3^(b%20)+4 := by
    have hh := ((cyclePow (by decide : 1 < 25) (by decide : 2^20%25 = 1) a).mul
      (cyclePow (by decide) (by decide : 3^20%25 = 1) b)).add_right 4
    exact (hh.dvd_iff (dvd_refl _)).mp ht
  have check : ∀ x y : Fin 20, 25 ∣ 2^x.val*3^y.val+4 →
      (x.val = 1 → y.val = 13) ∧ (x.val%4 = 3 → y.val%4 = 3) ∧
      (x.val = 19 → y.val = 19) ∧ (x.val = 11 → y.val = 3) := by decide +kernel
  obtain ⟨h1,h3,h19,h11⟩ := check ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩ h
  change a%20 = 1 → b%20 = 13 at h1
  change a%20%4 = 3 → b%20%4 = 3 at h3
  change a%20 = 19 → b%20 = 19 at h19
  change a%20 = 11 → b%20 = 3 at h11
  clear check h ht
  have hu : 2 ≤ u := by
    by_contra! hu
    interval_cases u <;> rcases hb with ⟨rfl,hb⟩|⟨rfl,hb⟩ <;> omega
  have hv : 4 ∣ 2^u := pow_dvd_pow 2 hu
  unfold SeventeenRow
  rcases hb with ⟨rfl,hb⟩|⟨rfl,hb⟩
  · rw [show u%4 = 2 by omega] at h5;omega
  · rw [show u%4 = 1 by omega] at h5;omega

end Googology.PFR
