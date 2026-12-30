module
public import GoogologyProofs.PFR.CutAsSlot

@[expose] public section

namespace Googology.PFR

/-! ## The full translated ternary family, with no exceptional index -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem fullTernary {n u B a b : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ}
    (h : RootFamily n 3 B v a b r c) (hn : 12 ∣ n) (he : n+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u)
    {s : Finset ℕ} (hs : s ⊆ v) {i : ℕ} (hi : i ∈ s) (hm : ∀ j ∈ s, i ≤ j) :
    let z := a.factorization 3+i
    z < u ∧ u < 9*(u-z)^2 ∧ (atRoot a b v r c s+6).factorization 3 = z := by
  obtain ⟨ha,h0⟩ := familyBase h
  have hc := h.2.2.2.1
  have hv : i ∈ v := hs hi
  obtain ⟨w,g,hw,hg⟩ := singletonSlot h hv
  have h1 : ({i} : Finset ℕ) ⊆ v := Finset.singleton_subset_iff.mpr hv
  obtain ⟨_,_,h2⟩ := rootLoss Nat.prime_three ha hc h0 h1 (Finset.mem_singleton_self i)
    (fun j hj => le_of_eq (Finset.mem_singleton.mp hj).symm)
  have heq : n-atRoot a b v r c {i} = g*w := by have := (slotIdentity hg).2;omega
  rw [heq] at h2
  have hd : 3^(a.factorization 3+i) ∣ g*w := by rw [← h2];exact Nat.ordProj_dvd _ _
  obtain ⟨hlt,hgap⟩ := slotMargin hg hn hw he hu hd
  obtain ⟨_,hl,hz⟩ := rootLoss Nat.prime_three ha hc h0 hs hi hm
  have h3 := threeOffset he
  have hh := unequalSubOrder (x:=n+6) Nat.prime_three (Nat.sub_pos_of_lt hl) (by omega)
    (by rw [hz,h3];omega)
  rw [show n+6-(n-atRoot a b v r c s) = atRoot a b v r c s+6 by omega,hz,h3,min_eq_right (by omega)] at hh
  exact ⟨hlt,hgap,hh⟩

end Googology.PFR
