module
public import GoogologyProofs.PFR.FiveSlopes

@[expose] public section

namespace Googology.PFR

/-! ## A terminal 3 or 9 in the prefix with largest prime 5 -/

theorem threeOrNine {b y : ℕ} (hy : ¬ 3 ∣ y)
    (hf : 3^4 ∣ 3^b*y+6 ∨ 9^3 ∣ 3^b*y+288) :
    (b = 1 ∨ b = 2) ∧ y%3 = 1 := by
  by_cases h : b < 3
  · interval_cases b <;> omega
  · have hd : 27 ∣ 3^b*y := dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 3 ≤ b)) _
    omega

theorem prefixParity {a k : ℕ} (hy : (2^a*5^k*257)%3 = 1) :
    (a%2 = 1 ∧ k%2 = 0) ∨ (a%2 = 0 ∧ k%2 = 1) := by
  have h := ((cyclePow (by decide : 1 < 3) (by decide : 2^2%3 = 1) a).mul
    (cyclePow (by decide) (by decide : 5^2%3 = 1) k)).mul (Nat.ModEq.refl 257)
  change _%3 = _%3 at h
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with ha|ha <;>
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with hk|hk <;> rw [ha,hk] at h <;> omega

theorem prefixThree {a b k : ℕ} (hb : b = 1 ∨ b = 2)
    (hy : (2^a*5^k*257)%3 = 1) (he : 16 ∣ ((a+5)*2^b+2)*3^k+250) :
    b = 1 ∧ a%8 = 5 ∧ k%2 = 0 := by
  have hh := prefixParity hy
  have hc := cyclePow (by decide : 1 < 8) (by decide : 3^2%8 = 1) k
  have hd : ((a+5)*2^b+2)*3^k+250 ≡ 0 [MOD 8] := Nat.modEq_zero_iff_dvd.mpr
    ((by decide : 8 ∣ 16).trans he)
  have ht := (((Nat.ModEq.refl ((a+5)*2^b+2)).mul hc).add (Nat.ModEq.refl 250)).symm.trans hd
  change _%8 = 0%8 at ht
  rcases hb with rfl|rfl
  · have hk : k%2 = 0 := by by_contra! h;rw [show k%2 = 1 by omega] at ht;omega
    have hx := ((Nat.ModEq.refl (a+6)).mul hc).add (Nat.ModEq.refl 125)
    have hz : 8 ∣ (a+6)*3^k+125 := by
      rw [show ((a+5)*2^1+2)*3^k+250 = 2*((a+6)*3^k+125) by ring] at he;omega
    rw [hk] at hx
    change _%8 = _%8 at hx
    omega
  · rcases hh with ⟨_,hk⟩|⟨_,hk⟩ <;> rw [hk] at ht <;> omega

set_option maxRecDepth 4096 in
theorem fivePrefixShape {a b k w : ℕ} (hk : 1 ≤ k) (h12 : 12 ≤ w) (hw : 2^w%8160 = 4096)
    (hw4 : 4 ∣ w) (he : ((a+5)*2^b+2)*3^k+250 = 2^w)
    (hf : EndFilter (2^a*3^b*5^k*257)) : b = 1 ∧ a%8 = 5 ∧ k%2 = 0 := by
  have hn : ¬ 3 ∣ 2^a*5^k*257 := by
    simp only [Nat.prime_three.dvd_mul]
    rintro ((h|h)|h)
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 3 ∣ 257) h
  have hd : 3^4 ∣ 3^b*(2^a*5^k*257)+6 ∨ 9^3 ∣ 3^b*(2^a*5^k*257)+288 := by
    rw [show 3^b*(2^a*5^k*257) = 2^a*3^b*5^k*257 by ring]
    rcases hf with h|h|h|h|h
    · exact False.elim (noTwoSlopeFive hw4 he h)
    · exact .inl h
    · exact False.elim (noFiveSlopeFive hk h12 hw he h)
    · exact .inr h
    · have hp : Nat.Prime 17 := by decide
      have hu : 17 ∣ 2^a*3^b*5^k*257 := by omega
      simp only [hp.dvd_mul] at hu
      rcases hu with ((h|h)|h)|h
      · exact False.elim ((by decide : ¬ 17 ∣ 2) (hp.dvd_of_dvd_pow h))
      · exact False.elim ((by decide : ¬ 17 ∣ 3) (hp.dvd_of_dvd_pow h))
      · exact False.elim ((by decide : ¬ 17 ∣ 5) (hp.dvd_of_dvd_pow h))
      · exact False.elim ((by decide : ¬ 17 ∣ 257) h)
  obtain ⟨hb,hy⟩ := threeOrNine hn hd
  exact prefixThree hb hy (by rw [he];exact pow_dvd_pow 2 (by omega : 4 ≤ w))

end Googology.PFR
