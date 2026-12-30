module
public import GoogologyProofs.PFR.TopFiveRows
public import Mathlib.NumberTheory.Multiplicity

@[expose] public section

namespace Googology.PFR

/-! ## Consecutive runs of threes and fives sharing the same parent -/

theorem threeOrderLower {n t : ℕ} (hn : 0 < n) (ht : 3 ≤ t)
    (hd : 3^n ≡ 1 [MOD 2^t]) : 2^(t-2) ≤ n := by
  have h4 := hd.of_dvd (show 4 ∣ 2^t from pow_dvd_pow 2 (by omega : 2 ≤ t))
  have hx := (cyclePow (by decide : 1 < 4) (by decide : 3^2%4 = 1) n).symm.trans h4
  have he : Even n := by
    rw [Nat.even_iff];by_contra! h;rw [show n%2 = 1 by omega] at hx;exact (by decide : ¬ 3^1 ≡ 1 [MOD 4]) hx
  have hm := Nat.multiplicity_pow_two_sub_one (by decide : 1 < 3) (by decide) hn.ne' he
  have h1 : multiplicity 2 (3+1 : ℕ) = 2 := multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have h2 : multiplicity 2 (3-1 : ℕ) = 1 := multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hv := Nat.pow_lt_pow_right (by decide : 1 < 3) hn
  have hl : t ≤ multiplicity 2 (3^n-1 : ℕ) :=
    (multiplicity_dvd_iff_le (by omega : 3^n-1 ≠ 0)).mp hd.symm.dvd'
  exact Nat.le_of_dvd hn (pow_dvd_of_le_multiplicity (by omega))

theorem squareGap {t : ℕ} (ht : 16 ≤ t) : t*t < 2^(t-3) := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [show t+1-3 = t-3+1 by omega,pow_succ]
    have := Nat.mul_le_mul_right t (by omega : 3 ≤ t)
    rw [show (t+1)*(t+1) = t*t+2*t+1 by ring];omega

theorem noSharedThreeFive {t k z n : ℕ} (ht : 16 ≤ t) (hk : t ≤ k) (hu : k ≤ t*t)
    (hz : 2^t ∣ z+4) (hn : 2^t ∣ n) (he : n = (finish 5)^[k] z) : False := by
  have hh := five k z
  rw [← he,show z+6 = (z+4)+2 by omega,Nat.add_mul] at hh
  have hx : 2*3^k ≡ 2*3 [MOD 2^t] := by
    have hv : 2*3^k+(z+4)*3^k ≡ 6+n [MOD 2^t] := by rw [Nat.add_comm 6,hh,Nat.add_comm]
    exact Nat.ModEq.add_right_cancel ((dvd_mul_of_dvd_left hz (3^k)).modEq_zero_nat.trans hn.zero_modEq_nat) hv
  rw [show t = t-1+1 by omega,pow_succ'] at hx
  have hv := Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) hx
  rw [show k = k-1+1 by omega,pow_succ] at hv
  have hc := (by decide : Nat.Coprime 2 3).pow_left (t-1)
  have hw := Nat.ModEq.cancel_right_of_coprime hc (show 3^(k-1)*3 ≡ 1*3 [MOD 2^(t-1)] by simpa only [Nat.one_mul] using hv)
  have hl := threeOrderLower (by omega : 0 < k-1) (by omega : 3 ≤ t-1) hw
  rw [Nat.sub_sub,show (1:ℕ)+2 = 3 by decide] at hl;have := squareGap ht;omega

end Googology.PFR
