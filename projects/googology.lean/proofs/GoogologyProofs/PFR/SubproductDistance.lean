module
public import GoogologyProofs.PFR.SecondRejoining

@[expose] public section

namespace Googology.PFR

/-! ## The first differing order determines the distance between two subproducts -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem orderProdOne {q k : ℕ} {f : ℕ → ℕ} {s : Finset ℕ}
    (hf : ∀ e ∈ s, 1 < f e ∧ orderAt q (f e) = e) (hk : ∀ e ∈ s, k ≤ e) :
    1 ≡ ∏ e ∈ s, f e [MOD q^k] := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]
  | @insert e s he ih =>
    obtain ⟨hp,ho⟩ := hf e (Finset.mem_insert_self _ _)
    have hv : 1 ≡ f e [MOD q^k] := (Nat.modEq_iff_dvd' hp.le).mpr
      (Nat.pow_dvd_of_le_of_pow_dvd ((hk e (Finset.mem_insert_self _ _)).trans_eq ho.symm)
        (Nat.ordProj_dvd _ _))
    have hs := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      (fun x hx => hk x (Finset.mem_insert_of_mem hx))
    rw [Finset.prod_insert he];simpa only [Nat.one_mul] using hv.mul hs

theorem modEqDistance {a b m : ℕ} : a ≡ b [MOD m] ↔ m ∣ Nat.dist a b := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h,← Nat.modEq_iff_dvd' h];exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem firstDifferenceLeft {q e : ℕ} {f : ℕ → ℕ} {s t : Finset ℕ} (hq : q.Prime)
    (hf : ∀ k ∈ s ∪ t, 1 < f k ∧ orderAt q (f k) = k ∧ 0 < k)
    (he : e ∈ s \ t) (hmin : ∀ k ∈ symmDiff s t, e ≤ k) :
    (Nat.dist (∏ k ∈ s, f k) (∏ k ∈ t, f k)).factorization q = e := by
  let u := s ∩ t
  have hus : u ⊆ s := Finset.inter_subset_left
  have hut : u ⊆ t := Finset.inter_subset_right
  have hs (k) (h : k ∈ s \ u) : k ∈ s ∧ k ∉ t := by
    rw [Finset.mem_sdiff,Finset.mem_inter] at h;tauto
  have ht (k) (h : k ∈ t \ u) : k ∈ t ∧ k ∉ s := by
    rw [Finset.mem_sdiff,Finset.mem_inter] at h;tauto
  have hem : e ∈ s \ u := by
    rw [Finset.mem_sdiff,Finset.mem_inter];rw [Finset.mem_sdiff] at he;tauto
  have ha := hf e (Finset.mem_union_left _ (hs e hem).1)
  have h1 : 1 ≡ ∏ k ∈ (s \ u).erase e, f k [MOD q^(e+1)] := by
    apply orderProdOne
    · intro k hk
      have := hf k (Finset.mem_union_left _ (hs k (Finset.mem_erase.mp hk).2).1)
      exact ⟨this.1,this.2.1⟩
    · intro k hk
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hk
      have := hmin k (Finset.mem_symmDiff.mpr (.inl (hs k hm)));omega
  have h2 : 1 ≡ ∏ k ∈ t \ u, f k [MOD q^(e+1)] := by
    apply orderProdOne
    · intro k hk
      have := hf k (Finset.mem_union_right _ (ht k hk).1)
      exact ⟨this.1,this.2.1⟩
    · intro k hk
      have hne : k ≠ e := by intro hh;subst k;exact (ht e hk).2 (hs e hem).1
      have := hmin k (Finset.mem_symmDiff.mpr (.inr (ht k hk)));omega
  let a := ∏ k ∈ u, f k
  have hc : (q^(e+1)).Coprime a := by
    have ho : 1 ≡ a [MOD q^1] := by
      apply orderProdOne
      · intro k hk;have := hf k (Finset.mem_union_left _ (hus hk));exact ⟨this.1,this.2.1⟩
      · intro k hk;exact (hf k (Finset.mem_union_left _ (hus hk))).2.2
    rw [pow_one] at ho
    apply Nat.Coprime.pow_left
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (ho.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have hL : a*f e ≡ ∏ k ∈ s, f k [MOD q^(e+1)] := by
    rw [← Finset.prod_sdiff (f:=f) hus,← Finset.prod_erase_mul _ f hem,Nat.mul_comm _ (∏ k ∈ u, f k)]
    simpa only [Nat.one_mul] using (h1.mul (Nat.ModEq.refl (f e))).mul_left a
  have hR : a ≡ ∏ k ∈ t, f k [MOD q^(e+1)] := by
    rw [← Finset.prod_sdiff (f:=f) hut];simpa only [Nat.one_mul] using h2.mul_right a
  have hno : ¬ (∏ k ∈ s, f k) ≡ ∏ k ∈ t, f k [MOD q^(e+1)] := by
    intro hh
    have h3 : a*1 ≡ a*f e [MOD q^(e+1)] := by
      rw [Nat.mul_one];exact hR.trans (hh.symm.trans hL.symm)
    have h4 := Nat.ModEq.cancel_left_of_coprime hc h3
    have h5 := (Nat.modEq_iff_dvd' ha.1.le).mp h4
    apply Nat.pow_succ_factorization_not_dvd (Nat.sub_pos_of_lt ha.1).ne' hq
    change q^(orderAt q (f e)+1) ∣ f e-1
    rw [ha.2.1];exact h5
  have hd := pow_dvd_pow q (Nat.le_succ e)
  have heq : 1 ≡ f e [MOD q^e] := (Nat.modEq_iff_dvd' ha.1.le).mpr (by
    exact Nat.pow_dvd_of_le_of_pow_dvd ha.2.1.ge (Nat.ordProj_dvd _ _))
  have hyes := ((hL.of_dvd hd).symm.trans (heq.symm.mul_left a))
  rw [Nat.mul_one] at hyes
  have hlow := modEqDistance.mp (hyes.trans (hR.of_dvd hd))
  rw [modEqDistance] at hno
  have hn : Nat.dist (∏ k ∈ s, f k) (∏ k ∈ t, f k) ≠ 0 := by
    intro hh;rw [hh] at hno;exact hno (dvd_zero _)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => hno ((hq.pow_dvd_iff_le_factorization hn).mpr h)))
    ((hq.pow_dvd_iff_le_factorization hn).mp hlow)

theorem firstDifference {q e : ℕ} {f : ℕ → ℕ} {s t : Finset ℕ} (hq : q.Prime)
    (hf : ∀ k ∈ s ∪ t, 1 < f k ∧ orderAt q (f k) = k ∧ 0 < k)
    (he : e ∈ symmDiff s t) (hmin : ∀ k ∈ symmDiff s t, e ≤ k) :
    (Nat.dist (∏ k ∈ s, f k) (∏ k ∈ t, f k)).factorization q = e := by
  rcases Finset.mem_symmDiff.mp he with h | h
  · exact firstDifferenceLeft hq hf (Finset.mem_sdiff.mpr h) hmin
  · rw [Nat.dist_comm]
    rw [Finset.union_comm] at hf
    exact firstDifferenceLeft hq hf (Finset.mem_sdiff.mpr h) (fun k hk =>
      hmin k (Finset.mem_symmDiff.mpr (Finset.mem_symmDiff.mp hk).symm))

end Googology.PFR
