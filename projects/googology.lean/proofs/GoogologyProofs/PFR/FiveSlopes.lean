module
public import GoogologyProofs.PFR.SixRows

@[expose] public section

namespace Googology.PFR

/-! ## A prefix with largest prime 5 cannot end at slope 2 or 5 -/

theorem cyclePow {x m k : ℕ} (hm : 1 < m) (hk : x^k%m = 1) (a : ℕ) :
    x^a ≡ x^(a%k) [MOD m] := by
  change x^a%m = _%m
  calc
    _ = (x^(a%k)*(x^k)^(a/k))%m := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (x^k),hk,one_pow,Nat.mod_eq_of_lt hm,
      Nat.mul_one,Nat.mod_mod]

theorem slopeTwoIndex {a y : ℕ} (hy : y%2 = 1) (hf : 2^20 ∣ 2^a*y+4) :
    a = 2 ∧ y%4 = 3 := by
  by_cases h : a < 3
  · interval_cases a <;> omega
  · have h8 : 8 ∣ 2^a*y := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3 ≤ a)) _
    omega

set_option maxHeartbeats 1000000 in
theorem noTwoSlopeFive {a b k w : ℕ} (hw : 4 ∣ w)
    (he : ((a+5)*2^b+2)*3^k+250 = 2^w)
    (hf : 2^20 ∣ 2^a*3^b*5^k*257+4) : False := by
  simp only [Nat.mul_assoc] at hf
  have hy : (3^b*(5^k*257))%2 = 1 := by
    exact Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul
      ((Odd.pow (by decide : Odd 5)).mul (by decide : Odd 257)))
  obtain ⟨rfl,hy4⟩ := slopeTwoIndex hy hf
  have ht : 3^b ≡ 3^(b%2) [MOD 4] := cyclePow (by decide) (by decide) _
  have hu : 5^k ≡ 1 [MOD 4] := by simpa using (show 5 ≡ 1 [MOD 4] by decide).pow k
  have hv := ht.mul (hu.mul (Nat.ModEq.refl 257))
  change _%4 = _%4 at hv
  have hb : b%2 = 1 := by by_contra! h;rw [show b%2 = 0 by omega] at hv;omega
  have hx := (((Nat.ModEq.refl 7).mul (cyclePow (by decide : 1 < 91)
    (by decide : 2^12%91 = 1) b)).add (Nat.ModEq.refl 2)).mul
      (cyclePow (by decide) (by decide : 3^6%91 = 1) k)
  have hz := (hx.add (Nat.ModEq.refl 250)).symm
  change ((7*2^(b%12)+2)*3^(k%6)+250) ≡ ((2+5)*2^b+2)*3^k+250 [MOD 91] at hz
  rw [he] at hz
  have hr := hz.trans (cyclePow (by decide) (by decide : 2^12%91 = 1) w)
  have h : ∀ i : Fin 12, ∀ j : Fin 6, i.val%2 = 1 →
      ¬ ((7*2^i.val+2)*3^j.val+250 ≡ 1 [MOD 91]) ∧
      ¬ ((7*2^i.val+2)*3^j.val+250 ≡ 16 [MOD 91]) ∧
      ¬ ((7*2^i.val+2)*3^j.val+250 ≡ 256 [MOD 91]) := by decide +kernel
  obtain ⟨h0,h1,h2⟩ := h ⟨_,Nat.mod_lt b (by decide)⟩ ⟨_,Nat.mod_lt k (by decide)⟩
    (show b%12%2 = 1 by omega)
  rcases (show w%12 = 0 ∨ w%12 = 4 ∨ w%12 = 8 by omega) with h|h|h <;> rw [h] at hr
  · exact h0 hr
  · exact h1 hr
  · exact h2 hr

set_option maxHeartbeats 1200000 in
theorem noFiveSlopeFive {a b k w : ℕ} (hk : 1 ≤ k) (h12 : 12 ≤ w) (hw : 2^w%8160 = 4096)
    (he : ((a+5)*2^b+2)*3^k+250 = 2^w)
    (hf : 5^3 ∣ 2^a*3^b*5^k*257+20) : False := by
  have hk1 : k = 1 := by
    by_contra! h
    have : 25 ∣ 2^a*3^b*5^k*257 := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega : 2 ≤ k)) _) _
    omega
  subst k
  have hv : 1024 ∣ 2^w := pow_dvd_pow 2 (by omega : 10 ≤ w)
  have hb : b ≤ 8 := by
    by_contra! h
    have : 512 ∣ (a+5)*2^b := dvd_mul_of_dvd_right (pow_dvd_pow 2 h) _
    omega
  have hp := reduceTwoPeriod (by decide : 1 < 25) (by decide : 2^20%25 = 1) a
  interval_cases b
  all_goals
    first | rw [show a%20 = 15 by omega] at hp
          | rw [show a%20 = 5 by omega] at hp
          | rw [show a%20 = 0 by omega] at hp
    norm_num at hp
    omega

end Googology.PFR
