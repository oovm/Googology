module
public import GoogologyProofs.PFR.RootDistance

@[expose] public section

namespace Googology.PFR

/-! ## All nonempty choices except at one possible order obey a minimum law -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem unequalSubOrder {q x y : ℕ} (hq : q.Prime) (hy : 0 < y) (hlt : y < x)
    (hne : x.factorization q ≠ y.factorization q) :
    (x-y).factorization q = min (x.factorization q) (y.factorization q) := by
  have hx := hy.trans hlt
  let k := min (x.factorization q) (y.factorization q)
  have h1 := (hq.pow_dvd_iff_le_factorization (k:=k) hx.ne').mpr (min_le_left _ _)
  have h2 := (hq.pow_dvd_iff_le_factorization (k:=k) hy.ne').mpr (min_le_right _ _)
  have h3 := (hq.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hlt).ne').mp (Nat.dvd_sub h1 h2)
  refine le_antisymm ?_ h3
  by_contra! hgt
  have hd := (hq.pow_dvd_iff_le_factorization (k:=k+1) (Nat.sub_pos_of_lt hlt).ne').mpr hgt
  rcases lt_or_gt_of_ne hne with h|h
  · have hh : q^(k+1) ∣ y := (hq.pow_dvd_iff_le_factorization hy.ne').mpr (by unfold k;omega)
    have hv := dvd_add hd hh
    rw [Nat.sub_add_cancel hlt.le] at hv
    have := (hq.pow_dvd_iff_le_factorization hx.ne').mp hv;unfold k at *;omega
  · have hh : q^(k+1) ∣ x := (hq.pow_dvd_iff_le_factorization hx.ne').mpr (by unfold k;omega)
    have hv := Nat.dvd_sub hh hd
    rw [Nat.sub_sub_self hlt.le] at hv
    have := (hq.pow_dvd_iff_le_factorization hy.ne').mp hv;unfold k at *;omega

theorem rootLoss {q i a b n : ℕ} {v s : Finset ℕ} {r c : ℕ → ℕ} (hq : q.Prime)
    (ha : 0 < a) (hc : ValidCuts q v r c) (hn : atRoot a b v r c ∅ = n)
    (hs : s ⊆ v) (hi : i ∈ s) (hm : ∀ j ∈ s, i ≤ j) :
    let y := atRoot a b v r c s
    0 < y ∧ y < n ∧ (n-y).factorization q = a.factorization q+i := by
  have he : i ∈ symmDiff s (∅ : Finset ℕ) := Finset.mem_symmDiff.mpr (.inl ⟨hi,by simp⟩)
  have hh : ∀ j ∈ symmDiff s (∅ : Finset ℕ), i ≤ j := by
    intro j hj
    rcases Finset.mem_symmDiff.mp hj with h|h
    · exact hm j h.1
    · exact (Finset.notMem_empty j h.1).elim
  obtain ⟨h1,h2⟩ := rootRange (b:=b) ha hc s
  obtain ⟨h3,h4⟩ := rootDistance (b:=b) hq ha hc (hs hi) he hh
  rw [Nat.dist_eq_sub_of_le h2,hn] at h3 h4
  exact ⟨h1,Nat.lt_of_sub_pos h3,h4⟩

theorem avoidTie {q a b n t : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ} (hq : q.Prime)
    (ha : 0 < a) (hc : ValidCuts q v r c) (hn : atRoot a b v r c ∅ = n) :
    ∃ w ⊆ v, v.card ≤ w.card+1 ∧ ∀ s ⊆ w, ∀ i ∈ s, (∀ j ∈ s, i ≤ j) →
      (atRoot a b v r c s+t).factorization q = min ((n+t).factorization q) (a.factorization q+i) := by
  let bad := (n+t).factorization q-a.factorization q
  refine ⟨v.erase bad,Finset.erase_subset _ _,?_,?_⟩
  · by_cases h : bad ∈ v
    · rw [Finset.card_erase_of_mem h];omega
    · rw [Finset.erase_eq_of_notMem h];omega
  · intro s hs i hi hm
    obtain ⟨hy,hlt,hval⟩ := rootLoss hq ha hc hn (hs.trans (Finset.erase_subset _ _)) hi hm
    have hne := (Finset.mem_erase.mp (hs hi)).1
    have hv : (n+t).factorization q ≠ (n-atRoot a b v r c s).factorization q := by
      rw [hval];unfold bad at hne;omega
    have h := unequalSubOrder hq (Nat.sub_pos_of_lt hlt) (show n-atRoot a b v r c s < n+t by omega) hv
    rw [show n+t-(n-atRoot a b v r c s) = atRoot a b v r c s+t by omega,hval] at h
    exact h

end Googology.PFR
