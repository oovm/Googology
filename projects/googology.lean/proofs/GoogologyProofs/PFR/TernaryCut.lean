module
public import GoogologyProofs.PFR.LargeOrder

@[expose] public section

namespace Googology.PFR

/-! ## The ternary shift preserves every order before the last cut -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem beforeLastTernary {n u B a b d : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ}
    (h : RootFamily n 3 B v a b r c) (he : n+6 = 3^u*(2*u+6)) (ht : ¬ Tall d n)
    (hg : (2*u+7)^(d+3) < 3^u) {i j : ℕ} (hi : i ∈ v) (hj : j ∈ v) (hij : i < j) :
    a.factorization 3+i < u := by
  obtain ⟨ha,hn⟩ := familyBase h
  rw [atRootEmpty] at hn
  have hsub : ({i,j} : Finset ℕ) ⊆ v := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxi | hxj
    · exact hxi.symm ▸ hi
    · exact (Finset.mem_singleton.mp hxj).symm ▸ hj
  have hsum := Finset.sum_le_sum_of_subset (f:=fun k : ℕ => k) hsub
  rw [Finset.sum_pair hij.ne] at hsum
  have hp : 3^i*3^j ≤ ∏ k ∈ v, r k := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) hsum).trans (lossMass h.2.2.2.1)
  have hprod := (Nat.mul_le_mul_left a hp).trans (show a*(∏ k ∈ v, r k) ≤ n by omega)
  obtain ⟨w,g,f,hs,hf,hgf,hw⟩ := h.1
  have hw' : 1 < w := by
    have hi0 := (h.2.2.2.1 i hi).2.2.2
    have hh : 1 < 3^i*3^j := by
      rw [← pow_add];exact Nat.one_lt_pow (by omega) (by decide)
    rw [hw];exact (hh.trans_le hp).trans_le (Nat.le_mul_of_pos_left _ hf)
  have han : a ∣ n-b := ⟨∏ k ∈ v, r k,by omega⟩
  by_contra! hle
  have hd (k : ℕ) (hk : i ≤ k) : 3^u ∣ a*3^k := by
    have hx : 3^u ∣ 3^(a.factorization 3+k) := pow_dvd_pow 3 (by omega)
    rw [pow_add] at hx
    exact hx.trans (Nat.mul_dvd_mul_right (Nat.ordProj_dvd a 3) _)
  refine twoLargeImpossible ha he hprod (hd i le_rfl) (hd j hij.le) hg ?_
  intro X hx hm hh
  exact slotCoefficient hs hw' ht hgf han (by omega) hx hm (by omega) hh

end Googology.PFR
