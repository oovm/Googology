module
public import GoogologyProofs.PFR.MixedProduct

@[expose] public section

namespace Googology.PFR

/-! ## No cancellation at the least differing cut order -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem mixedDisagree {q i : ℕ} {v s t : Finset ℕ} {r b : ℕ → ℕ} (hq : q.Prime)
    (hc : ValidCuts q v r b) (hi : i ∈ v) (he : i ∈ symmDiff s t)
    (hm : ∀ j ∈ symmDiff s t, i ≤ j) :
    ¬ mixedProduct v r b s ≡ mixedProduct v r b t [MOD q^(i+1)] := by
  have hc' : ValidCuts q (v.erase i) r b := fun j hj => hc j (Finset.mem_erase.mp hj).2
  have hh : mixedProduct (v.erase i) r b s ≡ mixedProduct (v.erase i) r b t [MOD q^(i+1)] := by
    apply mixedAgree hq hc'
    intro j hj hd;have := (Finset.mem_erase.mp hj).1;have := hm j hd;omega
  have hu := (hq.coprime_iff_not_dvd.mpr (mixedUnit hq hc' t)).pow_left (i+1)
  have hprod (u : Finset ℕ) : mixedProduct v r b u = swapAt r b u i * mixedProduct (v.erase i) r b u :=
    (Finset.mul_prod_erase v (swapAt r b u) hi).symm
  obtain ⟨_,hcut,hval,_⟩ := hc i hi
  have hn : ¬ b i ≡ r i [MOD q^(i+1)] := fun h =>
    (Nat.not_succ_le_self _) ((cutCongruent hq hcut hval).mp h)
  intro h
  rw [hprod s,hprod t] at h
  have hv := Nat.ModEq.cancel_right_of_coprime hu ((hh.mul_left (swapAt r b s i)).symm.trans h)
  rcases Finset.mem_symmDiff.mp he with ⟨hs,ht⟩|⟨ht,hs⟩
  · rw [swapAt,swapAt,ite_eq_left hs,ite_eq_right ht] at hv;exact hn hv
  · rw [swapAt,swapAt,ite_eq_right hs,ite_eq_left ht] at hv;exact hn hv.symm

theorem mixedDistance {q i : ℕ} {v s t : Finset ℕ} {r b : ℕ → ℕ} (hq : q.Prime)
    (hc : ValidCuts q v r b) (hi : i ∈ v) (he : i ∈ symmDiff s t)
    (hm : ∀ j ∈ symmDiff s t, i ≤ j) :
    let z := Nat.dist (mixedProduct v r b s) (mixedProduct v r b t)
    0 < z ∧ z.factorization q = i := by
  let x := mixedProduct v r b s
  let y := mixedProduct v r b t
  have hd (k : ℕ) : x ≡ y [MOD q^k] ↔ q^k ∣ Nat.dist x y := by
    rcases le_total x y with h | h
    · rw [Nat.dist_eq_sub_of_le h,Nat.modEq_iff_dvd' h]
    · rw [Nat.dist_eq_sub_of_le_right h,← Nat.modEq_iff_dvd' h];exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  have ha := (hd i).mp (mixedAgree hq hc (fun j _ => hm j))
  have hn : ¬ q^(i+1) ∣ Nat.dist x y := fun h => mixedDisagree hq hc hi he hm ((hd _).mpr h)
  have hz : Nat.dist x y ≠ 0 := by intro h;rw [h] at hn;exact hn (dvd_zero _)
  rw [hq.pow_dvd_iff_le_factorization hz] at ha hn
  exact ⟨Nat.pos_of_ne_zero hz,le_antisymm (Nat.le_of_not_gt hn) ha⟩

theorem mixedCollision :
    orderAt 2 7 = 1 ∧ orderAt 2 13 = 2 ∧ cutOrder 2 29 5 = 3 ∧ cutOrder 2 79 7 = 3 ∧
    (29*79-5*7 : ℕ).factorization 2 = 4 := by
  have small (n k : ℕ) (hn : n ≠ 0) (hl : 2^k ∣ n) (hu : ¬ 2^(k+1) ∣ n) : n.factorization 2 = k := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hn] at hl hu;omega
  unfold orderAt cutOrder
  exact ⟨small _ _ (by decide) (by decide) (by decide),small _ _ (by decide) (by decide) (by decide),
    small _ _ (by decide) (by decide) (by decide),small _ _ (by decide) (by decide) (by decide),
    small _ _ (by decide) (by decide) (by decide)⟩

end Googology.PFR
