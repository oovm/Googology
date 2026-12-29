module
public import GoogologyProofs.PFR.Records

@[expose] public section

namespace Googology.PFR

/-! ## Exact small-prime exclusions in the first feedback input -/

set_option exponentiation.threshold 2000 in
theorem residueBase : finish 7 (finish 7 0) = 2056*2^1026-4 := by
  have h : finish 7 (finish 7 0) = finish 7 1020 := by
    rw [show finish 7 0 = 1020 by have := seven 0; omega]
  rw [h]
  exact Nat.eq_sub_of_add_eq (seven 1020)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
set_option exponentiation.threshold 6000 in
theorem feedbackMod23 : finish 52969 0%23 = 12 := by
  have hb : finish 7 (finish 7 0)%5060 = 2000 := by rw [residueBase]; decide
  have hz : finish 52969 0%5060 = 4244 := by
    apply seedResidue 5060 220 2000 3628 2288 154 4244 _ _ _ hb <;> decide +kernel
  rw [← Nat.mod_mod_of_dvd _ (by decide : 23 ∣ 5060),hz]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
set_option exponentiation.threshold 6000 in
theorem feedbackMod29 : finish 52969 0%29 = 18 := by
  have hb : finish 7 (finish 7 0)%2436 = 624 := by rw [residueBase]; decide
  have hz : finish 52969 0%2436 = 1236 := by
    apply seedResidue 2436 84 624 2268 2192 46 1236 _ _ _ hb <;> decide +kernel
  rw [← Nat.mod_mod_of_dvd _ (by decide : 29 ∣ 2436),hz]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
set_option exponentiation.threshold 6000 in
theorem feedbackMod31 : finish 52969 0%31 = 13 := by
  have hb : finish 7 (finish 7 0)%1860 = 1380 := by rw [residueBase]; decide
  have hz : finish 52969 0%1860 = 1284 := by
    apply seedResidue 1860 60 1380 1608 1448 94 1284 _ _ _ hb <;> decide +kernel
  rw [← Nat.mod_mod_of_dvd _ (by decide : 31 ∣ 1860),hz]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
set_option exponentiation.threshold 6000 in
theorem feedbackMod37 : finish 52969 0%37 = 23 := by
  have hb : finish 7 (finish 7 0)%1332 = 900 := by rw [residueBase]; decide
  have hz : finish 52969 0%1332 = 948 := by
    apply seedResidue 1332 36 900 768 296 58 948 _ _ _ hb <;> decide +kernel
  rw [← Nat.mod_mod_of_dvd _ (by decide : 37 ∣ 1332),hz]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
set_option exponentiation.threshold 6000 in
theorem feedbackMod41 : finish 52969 0%41 = 8 := by
  have hb : finish 7 (finish 7 0)%1640 = 380 := by rw [residueBase]; decide
  have hz : finish 52969 0%1640 = 1484 := by
    apply seedResidue 1640 20 380 1028 508 54 1484 _ _ _ hb <;> decide +kernel
  rw [← Nat.mod_mod_of_dvd _ (by decide : 41 ∣ 1640),hz]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 14000000 in
set_option exponentiation.threshold 6000 in
theorem feedbackMod43 : finish 52969 0%43 = 10 := by
  have hb : finish 7 (finish 7 0)%1806 = 1674 := by rw [residueBase]; decide
  have hz : finish 52969 0%1806 = 354 := by
    apply seedResidue 1806 42 1674 1092 470 46 354 _ _ _ hb <;> decide +kernel
  rw [← Nat.mod_mod_of_dvd _ (by decide : 43 ∣ 1806),hz]

theorem restPrime47 {p : ℕ} (hp : p.Prime) (hd : p ∣ rest) : 47 ≤ p := by
  have hlo := restPrimes hp hd
  have h : p ∣ finish 52969 0 := by rw [restProduct]; exact dvd_mul_of_dvd_right hd 204
  by_contra! hu
  have hl : ∀ i : Fin 47, i.val.Prime → 23 ≤ i.val →
      i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 ∨ i.val = 43 := by
    simp only [Nat.prime_def_lt]; decide +kernel
  have he := hl ⟨p,hu⟩ hp hlo
  change p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 at he
  have hz := Nat.mod_eq_zero_of_dvd h
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [feedbackMod23] at hz; contradiction
  · rw [feedbackMod29] at hz; contradiction
  · rw [feedbackMod31] at hz; contradiction
  · rw [feedbackMod37] at hz; contradiction
  · rw [feedbackMod41] at hz; contradiction
  · rw [feedbackMod43] at hz; contradiction

end Googology.PFR
