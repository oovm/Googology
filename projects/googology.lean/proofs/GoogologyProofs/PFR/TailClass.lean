module
public import GoogologyProofs.PFR.LinearActual

@[expose] public section

namespace Googology.PFR

/-! ## Exact congruences for any removed linear part -/

theorem restLow : rest%16384 = 12181 := by
  have h : finish 52969 0%65536 = 60092 := orbitPair.1
  rw [restProduct] at h
  omega

theorem restCombined : rest ≡ 14932600 [MOD pairMod] := by
  have h : finish 52969 0 ≡ 204*14932600 [MOD pairMod] := orbitPair.2
  rw [restProduct] at h
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime pairMod 204) h

theorem actualLinearBound {b : ℕ} (hb : 0 < b) (hd : b ∣ rest) (hs : LinearTail b) (c : ℕ) :
    b%16384 = 1 ∧ b ≡ 2^countFactors b [MOD pairMod] ∧
      1048577^countFactors b*c ≤ finish b c := by
  induction b using Nat.strong_induction_on generalizing c with
  | ind b ih =>
    by_cases hv : 1 < b
    · have hp := Nat.minFac_prime (show b ≠ 1 by omega)
      have hq := Nat.minFac_dvd b
      obtain ⟨e,he,hu⟩ := hs _ hp hq
      obtain ⟨_,he',hm,hm'⟩ := linearActual hp (dvd_trans hq hd) he hu
      have hl := Nat.div_pos (Nat.le_of_dvd hb hq) hp.pos
      have hd' := Nat.div_dvd_of_dvd hq
      obtain ⟨h1,h2,h3⟩ := ih _ (Nat.div_lt_self hb hp.one_lt) hl (dvd_trans hd' hd)
        (fun q hq' hq'' => hs _ hq' (dvd_trans hq'' hd')) (finish b.minFac c)
      refine ⟨?_,?_,?_⟩
      · have h := Nat.mul_mod b.minFac (b/b.minFac) 16384
        rw [Nat.mul_div_cancel' hq,hm,h1] at h; exact h
      · have h := hm'.mul h2
        rw [Nat.mul_div_cancel' hq] at h
        rw [countStep hv,pow_succ'];exact h
      · have ht : 1048577*c ≤ finish b.minFac c := by
          rw [prime hp,hu,← pow_mul,power Nat.prime_two,two,← one_add_mul]
          exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
        rw [consume hv,countStep hv,pow_succ,Nat.mul_assoc]
        exact (Nat.mul_le_mul_left _ ht).trans h3
    · rw [show b = 1 by omega,countFactors,Nat.primeFactorsList_one,List.length_nil,pow_zero,pow_zero,Nat.one_mul]
      exact ⟨rfl,.rfl,noDecrease _ _ (by decide)⟩

theorem power32 (n : ℕ) : 2^n ≡ 2^(n%32) [MOD pairMod] := by
  have h := ((show 2^32 ≡ 1 [MOD pairMod] by decide).pow (n/32)).mul_left (2^(n%32))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,Nat.mul_one] at h
  exact h

theorem prefixResidues {x b : ℕ} (hb : 0 < b) (he : rest = x*b) (hs : LinearTail b) :
    x%16384 = 12181 ∧ x*2^(countFactors b%32) ≡ 14932600 [MOD pairMod] := by
  obtain ⟨h1,h2,_⟩ := actualLinearBound hb (by rw [he]; exact dvd_mul_left _ _) hs 1
  constructor
  · have hh := restLow
    rw [he,Nat.mul_mod,h1,Nat.mul_one,Nat.mod_mod] at hh;exact hh
  · have h := restCombined
    rw [he] at h
    exact ((h2.trans (power32 _)).mul_left x).symm.trans h

theorem uniqueTailClass {x y j k : ℕ} (hx : x*2^j ≡ 14932600 [MOD pairMod])
    (hy : y*2^k ≡ 14932600 [MOD pairMod]) (he : x ≡ y [MOD pairMod]) : j%32 = k%32 := by
  have h0 := hx.symm.mul_right (2^k)
  rw [Nat.mul_right_comm x] at h0
  have h := h0.trans (((he.mul_right (2^k)).trans hy).mul_right (2^j))
  have hh := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime pairMod 14932600) h
  have h' := (power32 k).symm.trans (hh.trans (power32 j))
  have table : ∀ a b : Fin 32, 2^a.val ≡ 2^b.val [MOD pairMod] → a.val = b.val := by
    unfold Nat.ModEq; decide +kernel
  exact table ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ h'.symm

theorem actualSecondCut : ∃ x b : ℕ, 0 < x ∧ 0 < b ∧ rest = x*b ∧ LinearTail b ∧
    x%16384 = 12181 ∧ x*2^(countFactors b%32) ≡ 14932600 [MOD pairMod] ∧
    1048577^countFactors b*(33280*x^30) ≤ after 52969 1 ∧
    (graham 2 < after 52969 1 ↔ graham 2 < finish x 130) := by
  obtain ⟨x,b,hx,hb,he,_,hs,_,hr,hg,_,_,hf⟩ := secondCut
  obtain ⟨hl,hh⟩ := prefixResidues hb he hs
  have ht := (actualLinearBound hb (by rw [he]; exact dvd_mul_left _ _) hs (finish x 130)).2.2
  exact ⟨x,b,hx,hb,he,hs,hl,hh,(Nat.mul_le_mul_left _ hg).trans (ht.trans_eq hr.symm),hf⟩

end Googology.PFR
