module
public import GoogologyProofs.PFR.Basic
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Googology.PFR

/-! ## Two-adic cancellation at a pure parent -/

theorem depthProduct {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    multiplicity 2 (x*y) = multiplicity 2 x + multiplicity 2 y :=
  multiplicity_mul Nat.prime_two.prime (Nat.finiteMultiplicity_iff.mpr ⟨by decide,Nat.mul_pos hx hy⟩)

theorem sharedDepth {i j t a : ℕ} (hj : 0 < j) (ht : 0 < t) (hu : (i+1)*t < 2^a)
    (he : 2^a*3*5+6 = ((i+1)*t+6)*3^(j*t)) :
    multiplicity 2 (i+1) + multiplicity 2 t = 1 + multiplicity 2 (3^(j*t)-1) := by
  let x := (i+1)*t
  let y := 3^(j*t)
  have hx : 0 < x := Nat.mul_pos (by omega) ht
  have hy : 1 < y := Nat.one_lt_pow (Nat.mul_pos hj ht).ne' (by decide)
  have h : 2^a ∣ x*y+6*(y-1) := by
    change 2^a*3*5+6 = (x+6)*y at he
    rw [Nat.add_mul] at he
    rw [show x*y+6*(y-1) = 2^a*3*5 by omega];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hv : multiplicity 2 6 = 1 := multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hz : multiplicity 2 y = 0 := multiplicity_eq_of_dvd_of_not_dvd (by simp) (by
    intro h;exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ 3^(j*t) from h)))
  have hlt : multiplicity 2 (x*y) < a := by
    rw [depthProduct hx (by omega : 0 < y),hz,Nat.add_zero]
    by_contra! h;exact (not_lt.mpr (Nat.le_of_dvd hx (pow_dvd_of_le_multiplicity h))) hu
  have eq : multiplicity 2 (x*y) = multiplicity 2 (6*(y-1)) := by
    symm
    apply multiplicity_eq_of_dvd_of_not_dvd
    · exact (Nat.dvd_add_right (pow_dvd_of_le_multiplicity (le_refl (multiplicity 2 (x*y))))).mp
        ((pow_dvd_pow 2 hlt.le).trans h)
    · intro hd
      have ht' := (Nat.dvd_add_left hd).mp ((pow_dvd_pow 2 hlt).trans h)
      have := (multiplicity_dvd_iff_le (Nat.mul_pos hx (by omega : 0 < y)).ne').mp ht';omega
  rw [depthProduct hx (by omega : 0 < y),hz,Nat.add_zero,depthProduct (by decide : 0 < 6)
    (by omega : 0 < y-1),hv] at eq
  unfold x at eq;rw [depthProduct (by omega : 0 < i+1) ht] at eq;exact eq

theorem pureParentDigits {i j t a : ℕ} (hj : 0 < j) (ht : 0 < t) (hu : (i+1)*t < 2^a)
    (he : 2^a*3*5+6 = ((i+1)*t+6)*3^(j*t)) (hp : Nat.Prime (2^i*5^j+1)) :
    j%2 = 1 ∧ ((t%2 = 1 ∧ i%8 = 3) ∨ (t%2 = 0 ∧ i%16 = 7)) := by
  have hh := sharedDepth hj ht hu he
  have hpar : i%2 = j%2 := by
    have hp5 := Nat.pow_le_pow_right (by decide : 0 < 5) hj
    have hm := Nat.le_mul_of_pos_left (5^j) (Nat.two_pow_pos i)
    have hv : ¬ 3 ∣ 2^i*5^j+1 := by
      intro h;have := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h;omega
    have ha (x k : ℕ) (hx : x^2 ≡ 1 [MOD 3]) : x^k ≡ x^(k%2) [MOD 3] := by
      have h := (hx.pow (k/2)).mul_left (x^(k%2))
      rwa [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,Nat.mul_one] at h
    have h := (((ha 2 i (by decide)).mul (ha 5 j (by decide))).add_right 1).dvd_iff (dvd_refl 3)
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with hi|hi <;>
      rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with hj|hj <;> rw [hi,hj] at h <;> omega
  by_cases h : Even (j*t)
  · have hm := Nat.multiplicity_pow_two_sub_one (by decide : 1 < 3) (by decide) (Nat.mul_pos hj ht).ne' h
    have h1 : multiplicity 2 (3+1 : ℕ) = 2 := multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have h2 : multiplicity 2 (3-1 : ℕ) = 1 := multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    rw [depthProduct hj ht] at hm
    have hi : multiplicity 2 (i+1) = 3 + multiplicity 2 j := by omega
    have hd : 8 ∣ i+1 := pow_dvd_of_le_multiplicity (by omega : 3 ≤ multiplicity 2 (i+1))
    have hj1 : j%2 = 1 := by omega
    have hj0 : multiplicity 2 j = 0 := multiplicity_eq_of_dvd_of_not_dvd (by simp) (by omega)
    have h16 : ¬ 16 ∣ i+1 := by
      intro h';have := (multiplicity_dvd_iff_le (by omega : i+1 ≠ 0)).mp
        (show 2^4 ∣ i+1 from h');omega
    have ht0 := Nat.even_iff.mp h
    rw [Nat.mul_mod,hj1] at ht0;omega
  · have hodd : (j*t)%2 = 1 := by rw [Nat.even_iff] at h;omega
    have ht1 : t%2 = 1 := by by_contra! h0;rw [Nat.mul_mod,show t%2 = 0 by omega] at hodd;omega
    have hv : 3^(j*t) ≡ 3 [MOD 4] := by
      have h := ((by decide : 3^2 ≡ 1 [MOD 4]).pow (j*t/2)).mul_left (3^((j*t)%2))
      rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,Nat.mul_one,hodd] at h;exact h
    change 3^(j*t)%4 = 3%4 at hv
    have hpos := Nat.pow_pos (n:=j*t) (by decide : 0 < 3)
    have h2 : multiplicity 2 (3^(j*t)-1 : ℕ) = 1 := multiplicity_eq_of_dvd_of_not_dvd (by omega) (by omega)
    have h0 : multiplicity 2 t = 0 := multiplicity_eq_of_dvd_of_not_dvd (by simp) (by omega)
    have hd : 4 ∣ i+1 := pow_dvd_of_le_multiplicity (by omega : 2 ≤ multiplicity 2 (i+1))
    have h8 : ¬ 8 ∣ i+1 := by
      intro h';have := (multiplicity_dvd_iff_le (by omega : i+1 ≠ 0)).mp
        (show 2^3 ∣ i+1 from h');omega
    omega

end Googology.PFR
