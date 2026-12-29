module
public import GoogologyProofs.PFR.Prefix

@[expose] public section

namespace Googology.PFR

/-! ## The exact multiplicity of 17 and the cofactor after 130 -/

set_option exponentiation.threshold 5000 in
theorem startBase : finish 7 (finish 7 0)%4624 = 2508 ∧ finish 7 (finish 7 0)%342 = 0 := by
  have h : finish 7 0 = 1020 := by have := seven 0; omega
  have ht : finish 7 1020 = 2056 * 2^1026 - 4 := Nat.eq_sub_of_add_eq (seven 1020)
  rw [h, ht]; decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
set_option exponentiation.threshold 5000 in
theorem secondResidues : finish 52969 0%4624 = 2380 ∧ finish 52969 0%342 = 12 := by
  constructor
  · apply seedResidue 4624 136 2508 92 276 138 2380 _ _ _ startBase.1 <;> decide +kernel
  · apply seedResidue 342 18 0 12 116 58 12 _ _ _ startBase.2 <;> decide +kernel

set_option exponentiation.threshold 1200 in
theorem residue1024 : finish 52969 0%1024 = 700 := by
  have h : finish 7 0 = 1020 := by have := seven 0; omega
  have ht : finish 7 1020 = 2056 * 2^1026 - 4 := Nat.eq_sub_of_add_eq (seven 1020)
  have hb : finish 7 (finish 7 0)%1024 = 1020 := by rw [h,ht]; decide
  apply seedResidue 1024 1 1020 700 468 46 700 _ _ _ hb <;> decide +kernel

theorem exact17 : (finish 52969 0).factorization 17 = 1 := by
  have h : finish 52969 0%289 = 68 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 289 ∣ 4624),secondResidues.1]
  have hn : finish 52969 0 ≠ 0 := by omega
  have hd : 17 ∣ finish 52969 0 := by omega
  have hq : ¬ 17 ∣ finish 52969 0 / 17 := by omega
  have ht := Nat.factorization_mul p17.ne_zero (show finish 52969 0 / 17 ≠ 0 by omega)
  rw [Nat.mul_div_cancel' hd] at ht
  rw [ht,Finsupp.add_apply,p17.factorization_self,Nat.factorization_eq_zero_of_not_dvd hq]

theorem restProduct : finish 52969 0 = 204*rest := by
  have h0 : finish 52969 0 = 12*M := by unfold M; have := firstMod; omega
  unfold rest; have := hit17; omega

theorem restResidues : rest%116396280 = 1567661 ∧ rest%256 = 149 := by
  have h0 := restProduct
  have h1 : rest%360360 = 126221 := by
    have h := jointMod; have hd := hit17; unfold rest; clear h0; omega
  have h2 : rest%17 = 6 := by have := secondResidues.1; clear h1; omega
  have h3 : rest%19 = 9 := by have := secondResidues.2; clear h1 h2; omega
  have h4 : rest%256 = 149 := by have := residue1024; clear h1 h2 h3; omega
  refine ⟨?_,h4⟩
  have merge (x y a b : ℕ) (hc : a.Coprime b) (ha : x%a = y%a) (hb : x%b = y%b) :
      x%(a*b) = y%(a*b) := (Nat.modEq_and_modEq_iff_modEq_mul (a:=x) (b:=y) hc).mp ⟨ha,hb⟩
  exact merge rest 1567661 (360360*17) 19 (by decide)
    (merge rest 1567661 360360 17 (by decide) h1 h2) h3

theorem restPrimes {p : ℕ} (hp : p.Prime) (hd : p ∣ rest) : 23 ≤ p := by
  by_contra! h
  have hsmall : ∀ i : Fin 23, i.val.Prime → i.val ∣ 116396280 ∧ ¬ i.val ∣ 1567661 := by
    simp only [Nat.prime_def_lt]; decide +kernel
  obtain ⟨hu,hv⟩ := hsmall ⟨p,h⟩ hp
  apply hv
  rw [← restResidues.1]
  exact (Nat.dvd_mod_iff hu).mpr hd

end Googology.PFR
