module
public import GoogologyProofs.PFR.TailDepth

@[expose] public section

namespace Googology.PFR

/-! ## Accumulate the gain of all nonlinear factors in their original order -/

theorem nonlinearGain {p c : ℕ} (hp : p.Prime) (ht : 2 ≤ height p) (hc : 130 ≤ c) :
    (256*p^30)*c ≤ finish p c := by
  obtain ⟨q,hq,hd,hh⟩ := tallBelow hp 2 ht
  rw [← (hp.dvd_iff_eq hq.ne_one).mp hd] at hh
  exact (Nat.mul_le_mul ((primeBudget p).trans (Nat.pow_le_pow_right (by decide) (by omega :
    130+(p-1) ≤ c+(p-1)))) (Nat.le_add_right _ _)).trans (nonlinearStep hp hh c)

theorem linearGain {p c : ℕ} (hp : p.Prime) (hd : p ∣ rest) (ht : height p < 2) :
    LinearTail p ∧ 1048577*c ≤ finish p c := by
  obtain ⟨e,he,hu⟩ := linearExponent hp (restPrimes hp hd) (heightCeil hp (k:=1) (by omega))
  have hs : LinearTail p := by
    intro q hq hq'
    rw [← (hp.dvd_iff_eq hq.ne_one).mp hq'];exact ⟨e,he,hu⟩
  have h := (actualLinearBound hp.pos hd hs c).2.2
  rw [countFactors,Nat.primeFactorsList_prime hp,List.length_singleton,pow_one] at h
  exact ⟨hs,h⟩

/-- Neither x nor b needs to be contiguous in the input. -/
theorem nonlinearMass {n c : ℕ} (hn : 0 < n) (hd : n ∣ rest) (hc : 130 ≤ c) :
    ∃ x b : ℕ, 0 < x ∧ 0 < b ∧ n = x*b ∧ LinearTail b ∧
      (∀ p : ℕ, p.Prime → p ∣ x → 2 ≤ height p) ∧
      1048577^countFactors b * (256^countFactors x*x^30)*c ≤ finish n c := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases h : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hq := Nat.minFac_dvd n
      have hq' := Nat.div_pos (Nat.minFac_le hn) hp.pos
      obtain ⟨x,b,hx,hb,he,hs,ht,hf⟩ := ih _ (Nat.div_lt_self hn hp.one_lt) hq'
        ((Nat.div_dvd_of_dvd hq).trans hd) (hc.trans (noDecrease n.minFac _ hp.pos))
      rw [consume h]
      have hu : n = n.minFac*(x*b) := by rw [← he,Nat.mul_div_cancel' hq]
      have cnt (a : ℕ) (ha : 0 < a) : countFactors (n.minFac*a) = 1+countFactors a := by
        have hh := (Nat.perm_primeFactorsList_mul hp.ne_zero ha.ne').length_eq
        rw [List.length_append,Nat.primeFactorsList_prime hp,List.length_singleton] at hh
        exact hh
      by_cases hv : 2 ≤ height n.minFac
      · refine ⟨n.minFac*x,b,Nat.mul_pos hp.pos hx,hb,by rw [Nat.mul_assoc];exact hu,hs,?_,?_⟩
        · intro p hpp hpd
          rcases hpp.dvd_mul.mp hpd with hh|hh
          · rw [← (hp.dvd_iff_eq hpp.ne_one).mp hh];exact hv
          · exact ht _ hpp hh
        · refine le_trans ?_ ((Nat.mul_le_mul_left _ (nonlinearGain hp hv hc)).trans hf)
          rw [cnt x hx, pow_add,pow_one,Nat.mul_pow];exact le_of_eq (by ring)
      · obtain ⟨hl,hu'⟩ := linearGain (c:=c) hp (hq.trans hd) (by omega)
        refine ⟨x,n.minFac*b,hx,Nat.mul_pos hp.pos hb,by rw [Nat.mul_left_comm];exact hu,?_,ht,?_⟩
        · intro p hpp hpd
          exact (hpp.dvd_mul.mp hpd).elim (hl _ hpp) (hs _ hpp)
        · refine le_trans ?_ ((Nat.mul_le_mul_left _ hu').trans hf)
          rw [cnt b hb,pow_add,pow_one];exact le_of_eq (by ring)
    · have hs : LinearTail 1 := fun _ hp hd => (hp.not_dvd_one hd).elim
      refine ⟨1,1,by decide,by decide,by omega,hs,fun _ hp hd => (hp.not_dvd_one hd).elim,?_⟩
      simpa [countFactors] using noDecrease n c hn

set_option exponentiation.threshold 1024

theorem manyOrLarge {x : ℕ} (hx : 2^537 < x) :
    13 ≤ countFactors x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ D 1 < p := by
  by_contra! hh
  have bound (n : ℕ) (hn : 0 < n) (hd : n ∣ x) : n ≤ (D 1)^countFactors n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hv : 1 < n
      · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
        have hq := Nat.minFac_dvd n
        have hu := ih _ (Nat.div_lt_self hn hp.one_lt) (Nat.div_pos (Nat.minFac_le hn) hp.pos)
          ((Nat.div_dvd_of_dvd hq).trans hd)
        rw [countStep hv,pow_succ']
        exact (Nat.mul_div_cancel' hq).symm.le.trans (Nat.mul_le_mul (hh.2 _ hp (hq.trans hd)) hu)
      · rw [show n = 1 by omega,countFactors,Nat.primeFactorsList_one,List.length_nil,pow_zero]
  have hc := (bound x (by omega) (dvd_refl x)).trans
    (Nat.pow_le_pow_right (by have := dMin 1;omega) (by omega : countFactors x ≤ 12))
  rw [firstFixed] at hc
  exact not_le_of_gt hx (hc.trans (by decide))

theorem actualNonlinearMass :
    ∃ x b : ℕ, 0 < x ∧ 0 < b ∧ rest = x*b ∧ LinearTail b ∧
      (∀ p : ℕ, p.Prime → p ∣ x → 2 ≤ height p) ∧ 2^537 < x ∧
      (13 ≤ countFactors x ∨ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ D 1 < p) ∧
      1048577^countFactors b * (256^countFactors x*x^30)*130 ≤ after 52969 1 ∧
      (after 52969 1 ≤ finish 52969 0 →
        130*1048577^countFactors b*256^countFactors x*x^29 ≤ 204*b) := by
  obtain ⟨x,b,hx,hb,he,hs,ht,hf⟩ := nonlinearMass restPos (dvd_refl _) (le_refl 130)
  have hu := (prefixBound hb he hs).2
  rw [show after 52969 1 = finish rest 130 from second130]
  refine ⟨x,b,hx,hb,he,hs,ht,hu,manyOrLarge hu,hf,?_⟩
  intro h
  have hh := hf.trans h
  rw [restProduct,he] at hh
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    _ = 1048577^countFactors b * (256^countFactors x*x^30)*130 := by ring
    _ ≤ 204*(x*b) := hh
    _ = _ := by ring

end Googology.PFR
