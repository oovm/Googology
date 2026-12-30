module
public import GoogologyProofs.PFR.TraceThreshold

@[expose] public section

namespace Googology.PFR

/-! ## Simultaneous binary and ternary information for the same loss -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem binaryControls {n w g b u : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n)
    (hw : 0 < w) (he : n+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u) :
    let z := (g*w).factorization 3
    let e := (g*w).factorization 2
    u < 2*(e+2)*(u-z) := by
  let z := (g*w).factorization 3
  have hd := Nat.ordProj_dvd (g*w) 3
  obtain ⟨hz,hgap⟩ := slotMargin h hn hw he hu hd
  have he' : n+6 = 3^z*(3^(u-z)*(2*u+6)) := by
    rw [he,← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hz.le]
  obtain ⟨X,k,hx,hxm,hX,hk,hl,hr⟩ := slotCofactor h hn hw he' hd
  have hp := Nat.mul_pos (slotIdentity h).1 hw
  have hh : 2^k ∣ 2*(g*w) := by
    rw [hX,Nat.mul_comm (3^z),← Nat.mul_assoc];exact dvd_mul_of_dvd_left hk _
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos (by decide) hp).ne').mp hh
  rw [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hp.ne',Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_eq_same] at hv
  exact linearFromDepth hu hz hgap hxm (by omega : k ≤ (g*w).factorization 2+1) hl hr

theorem binaryCutReadout {n u B a b : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ}
    (h : RootFamily n 2 B v a b r c) (hn : 12 ∣ n) (he : n+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u)
    {i : ℕ} (hi : i ∈ v) :
    let y := atRoot a b v r c {i}
    let z := (y+6).factorization 3
    z = (n-y).factorization 3 ∧ z < u ∧ u < 2*(a.factorization 2+i+2)*(u-z) := by
  obtain ⟨ha,h0⟩ := familyBase h
  obtain ⟨w,g,hw,hg⟩ := singletonSlot h hi
  have h1 : ({i} : Finset ℕ) ⊆ v := Finset.singleton_subset_iff.mpr hi
  obtain ⟨_,hl,h2⟩ := rootLoss Nat.prime_two ha h.2.2.2.1 h0 h1 (Finset.mem_singleton_self i)
    (fun j hj => le_of_eq (Finset.mem_singleton.mp hj).symm)
  have heq : n-atRoot a b v r c {i} = g*w := by have := (slotIdentity hg).2;omega
  have h3 := (slotMargin hg hn hw he hu (Nat.ordProj_dvd (g*w) 3)).1
  have hh := unequalSubOrder (x:=n+6) Nat.prime_three (Nat.sub_pos_of_lt hl) (by omega)
    (by rw [heq,threeOffset he];omega)
  rw [show n+6-(n-atRoot a b v r c {i}) = atRoot a b v r c {i}+6 by omega,
    heq,threeOffset he,min_eq_right (by omega)] at hh
  rw [heq] at h2
  have hp := binaryControls hg hn hw he hu
  dsimp only at hp ⊢
  rw [h2] at hp
  rw [hh,heq]
  exact ⟨rfl,h3,hp⟩

end Googology.PFR
