module
public import GoogologyProofs.PFR.FiveDigit

@[expose] public section

namespace Googology.PFR

/-! ## Preserve the feedback equation while lifting the terminal congruence -/

def fiveTest (d w u : ℕ) : ℕ := 2^(d*2^u)*3^w+128*3^u

theorem fiveTestFactor {d w u a b : ℕ} (ha : a+5 = d*2^u) (hb : b+u = w) :
    fiveTest d w u = (2^a*3^b+4)*(32*3^u) := by
  rw [fiveTest,← ha,← hb,pow_add,pow_add];ring

theorem fiveTestDvd {d w u a b : ℕ} (ha : a+5 = d*2^u) (hb : b+u = w) (r : ℕ) :
    5^r ∣ fiveTest d w u ↔ 5^r ∣ 2^a*3^b+4 := by
  rw [fiveTestFactor ha hb]
  have hc : Nat.Coprime (5^r) (32*3^u) :=
    ((by decide : Nat.Coprime 5 32).mul_right ((by decide : Nat.Coprime 5 3).pow_right _)).pow_left _
  exact ⟨hc.dvd_of_dvd_mul_right,fun h => dvd_mul_of_dvd_left h _⟩

theorem frozenPower (d r i u : ℕ) (hu : 2 ≤ u) :
    2^(d*2^(u+4*5^r*i)) ≡ 2^(d*2^u) [MOD 5^(r+2)] := by
  apply periodPowers (twoStride (r+1))
  rw [pow_add 2 u,← Nat.mul_assoc d]
  have h4 : 4 ∣ d*2^u := dvd_mul_of_dvd_right (pow_dvd_pow 2 hu) _
  obtain ⟨v,hv⟩ := h4
  have ht := ((twoStride r).pow i).mul_left v
  rw [one_pow,Nat.mul_one,← pow_mul] at ht
  rw [hv,Nat.mul_assoc 4 v]
  exact ht.mul_left' 4

theorem fiveTestStep (d w u r i : ℕ) (hu : 2 ≤ u) :
    fiveTest d w (u+4*5^r*i) ≡ fiveTest d w u + 5^(r+1)*(128*3^u*i) [MOD 5^(r+2)] := by
  unfold fiveTest
  have ht := ((frozenPower d r i u hu).mul_right (3^w)).add
    ((threeStrideDigit r i).mul_left (128*3^u))
  rw [pow_add 3 u,← Nat.mul_assoc 128]
  convert ht using 1;ring

theorem digitChoice {v : ℕ} (hv : ¬ 5 ∣ v) (q : ℕ) :
    ∃! i : Fin 5, 5 ∣ q+v*i.val := by
  have table : ∀ x y : Fin 5, y.val ≠ 0 → ∃ i : Fin 5, 5 ∣ x.val+y.val*i.val := by decide +kernel
  have hv' : v%5 ≠ 0 := fun h => hv (Nat.dvd_of_mod_eq_zero h)
  have hr (x : ℕ) : x%5 ≡ x [MOD 5] := Nat.mod_mod _ _
  obtain ⟨i,hi⟩ := table ⟨_,Nat.mod_lt q (by decide)⟩ ⟨_,Nat.mod_lt v (by decide)⟩ hv'
  have hh := ((hr q).add ((hr v).mul_right i.val)).dvd_iff (dvd_refl 5)
  have hd := hh.mp hi
  refine ⟨i,hd,?_⟩
  intro j hj
  have h := Nat.ModEq.add_left_cancel' q (hj.modEq_zero_nat.trans hd.zero_modEq_nat)
  have hh' := Nat.ModEq.cancel_left_of_coprime (Nat.prime_five.coprime_iff_not_dvd.mpr hv) h
  change j.val%5 = i.val%5 at hh'
  rw [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt i.isLt] at hh'
  exact Fin.ext hh'

theorem uniqueFiveDigit {d w u r : ℕ} (hu : 2 ≤ u) (h : 5^(r+1) ∣ fiveTest d w u) :
    ∃! i : Fin 5, 5^(r+2) ∣ fiveTest d w (u+4*5^r*i.val) := by
  obtain ⟨q,hq⟩ := h
  have hv : ¬ 5 ∣ 128*3^u := by
    intro h
    rcases Nat.prime_five.dvd_mul.mp h with h|h
    · exact (by decide : ¬ 5 ∣ 128) h
    · exact (by decide : ¬ 5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow h)
  have iffDigit (i : Fin 5) : 5^(r+2) ∣ fiveTest d w (u+4*5^r*i.val) ↔
      5 ∣ q+128*3^u*i.val := by
    rw [(fiveTestStep d w u r i.val hu).dvd_iff (dvd_refl _),hq,← Nat.mul_add,pow_succ 5 (r+1)]
    exact Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))
  obtain ⟨i,hi,hu⟩ := digitChoice hv q
  exact ⟨i,(iffDigit i).mpr hi,fun j hj => hu j ((iffDigit j).mp hj)⟩

end Googology.PFR
