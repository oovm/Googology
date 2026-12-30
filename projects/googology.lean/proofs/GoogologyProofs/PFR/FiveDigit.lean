module
public import GoogologyProofs.PFR.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Googology.PFR

/-! ## One more digit in the terminal 17 congruence -/

theorem linearDigits {v m : ℕ} (hm : m ∣ v^2) (i : ℕ) :
    (1+v)^i ≡ 1+v*i [MOD m] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [pow_succ]
    refine (ih.mul_right (1+v)).trans ?_
    rw [show (1+v*i)*(1+v) = 1+v*(i+1)+v^2*i by ring]
    simpa only [Nat.add_zero] using (dvd_mul_of_dvd_left hm i).modEq_zero_nat.add_left (1+v*(i+1))

theorem fiveDigitStep (r : ℕ) :
    (1+5^(r+1))^5 ≡ 1+5^(r+2) [MOD 5^(r+3)] := by
  let x := 5^(r+1)
  have hx : 5^(r+3) ∣ 5*x^2 := by
    unfold x;rw [← pow_mul,← pow_succ'];exact pow_dvd_pow _ (by omega)
  have hy : 5^(r+3) ∣ x^5 := by
    unfold x;rw [← pow_mul];exact pow_dvd_pow _ (by omega)
  have h : 5^(r+3) ∣ 5*x^2*(2+2*x+x^2)+x^5 := dvd_add (dvd_mul_of_dvd_left hx _) hy
  change (1+x)^5 ≡ _ [MOD _]
  rw [show (1+x)^5 = 1+5*x+(5*x^2*(2+2*x+x^2)+x^5) by ring,
    show 5^(r+2) = 5*x by exact pow_succ' _ _]
  simpa only [Nat.add_zero] using h.modEq_zero_nat.add_left (1+5*x)

theorem threeStrideDigit (r i : ℕ) :
    3^(4*5^r*i) ≡ 1+5^(r+1)*i [MOD 5^(r+2)] := by
  have base : 3^(4*5^r) ≡ 1+5^(r+1) [MOD 5^(r+2)] := by
    induction r with
    | zero => decide
    | succ r ih =>
      rw [pow_succ 5 r,← Nat.mul_assoc,pow_mul]
      have step : ∀ x y : ℕ, x ≡ y [MOD 5^(r+2)] → x^5 ≡ y^5 [MOD 5^(r+3)] := by
        intro x y h
        have hh : 5 ∣ x^4+x^3*y+x^2*y^2+x*y^3+y^4 := by
          have hu := h.of_dvd (dvd_pow_self 5 (by omega : r+2 ≠ 0))
          have hv := ((((hu.pow 4).add ((hu.pow 3).mul_right y)).add
            ((hu.pow 2).mul_right (y^2))).add (hu.mul_right (y^3))).add (Nat.ModEq.refl (y^4))
          rw [show y^4+y^3*y+y^2*y^2+y*y^3+y^4 = 5*y^4 by ring] at hv
          exact (hv.dvd_iff (dvd_refl 5)).mpr (dvd_mul_right 5 _)
        obtain ⟨v,hv⟩ := hh
        have hh' := h.mul_right' (x^4+x^3*y+x^2*y^2+x*y^3+y^4)
        have ht := hh'.of_dvd (by rw [hv,← Nat.mul_assoc,← pow_succ];exact dvd_mul_right _ _ :
          5^(r+3) ∣ 5^(r+2)*(x^4+x^3*y+x^2*y^2+x*y^3+y^4))
        apply Nat.ModEq.add_right_cancel' (x^4*y+x^3*y^2+x^2*y^3+x*y^4)
        convert ht using 1 <;> ring
      exact (step _ _ ih).trans (fiveDigitStep r)
  rw [pow_mul]
  exact (base.pow i).trans (linearDigits (by rw [← pow_mul];exact pow_dvd_pow _ (by omega)) i)

theorem twoStride (r : ℕ) : 2^(4*5^r) ≡ 1 [MOD 5^(r+1)] := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ 5 r,← Nat.mul_assoc,pow_mul]
    have hu := ih.of_dvd (dvd_pow_self 5 (by omega : r+1 ≠ 0))
    generalize 2^(4*5^r) = x at ih hu ⊢
    have hx : 5 ∣ x^4+x^3+x^2+x+1 := by
      have hv := ((((hu.pow 4).add (hu.pow 3)).add (hu.pow 2)).add hu).add (Nat.ModEq.refl 1)
      exact (hv.dvd_iff (dvd_refl 5)).mpr (by decide)
    have ht := (ih.mul_right' (x^4+x^3+x^2+x+1)).of_dvd
      (Nat.mul_dvd_mul (dvd_refl (5^(r+1))) hx)
    rw [pow_succ 5 (r+1)]
    apply Nat.ModEq.add_right_cancel' (x^4+x^3+x^2+x)
    convert ht using 1 <;> ring

theorem periodPowers {x a b p n : ℕ} (h : x^p ≡ 1 [MOD n]) (he : a ≡ b [MOD p]) :
    x^a ≡ x^b [MOD n] := by
  have h' (i : ℕ) : x^i ≡ x^(i%p) [MOD n] := by
    have ht := (h.pow (i/p)).mul_left (x^(i%p))
    rwa [one_pow,Nat.mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at ht
  refine (h' a).trans ?_
  rw [show a%p = b%p from he];exact (h' b).symm

end Googology.PFR
