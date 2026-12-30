module
public import GoogologyProofs.PFR.CutBudget

@[expose] public section

namespace Googology.PFR

/-! ## Counting the root values and reading their translated orders at a fixed offset -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def Readout (n q B t : ℕ) (v : Finset ℕ) (a b : ℕ) (r c : ℕ → ℕ) : Prop :=
  RootFamily n q B v a b r c ∧ atRoot a b v r c ∅ = n ∧
  (v.powerset.image (atRoot a b v r c)).card = 2^v.card ∧
  q^(a.factorization q + ∑ i ∈ v, i) ≤ n ∧
  ∃ w ⊆ v, B < w.card ∧ ∀ s ⊆ w, ∀ i ∈ s, (∀ j ∈ s, i ≤ j) →
    let y := atRoot a b v r c s
    0 < y ∧ y < n ∧ (n-y).factorization q = a.factorization q+i ∧
    (y+t).factorization q = min ((n+t).factorization q) (a.factorization q+i)

theorem familyReadout {n q B a b : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ} (hq : q.Prime)
    (h : RootFamily n q B v a b r c) (t : ℕ) : Readout n q B t v a b r c := by
  obtain ⟨ha,he⟩ := familyBase h
  exact ⟨h,he,rootCount hq ha h.2.2.2.1 b,rootMass h,familyShift hq h t⟩

theorem threeOffset {n u : ℕ} (he : n+6 = 3^u*(2*u+6)) :
    (n+6).factorization 3 = u + (2*u+6).factorization 3 := by
  rw [he,Nat.factorization_mul (Nat.pow_pos (by decide : 0 < 3)).ne' (by omega),
    Finsupp.add_apply,Nat.prime_three.factorization_pow,Finsupp.single_eq_same]

theorem otherOffset {n u q : ℕ} (he : n+6 = 3^u*(2*u+6)) (hq : q.Prime) (hn : q ≠ 3) :
    (n+6).factorization q = (2*u+6).factorization q := by
  have hd : ¬ q ∣ 3^u := fun h => hn (((Nat.prime_three.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h)).symm)
  rw [he,Nat.factorization_mul (Nat.pow_pos (by decide : 0 < 3)).ne' (by omega),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,Nat.zero_add]

theorem unitOffset {n u q : ℕ} (he : n+6 = 3^u*(2*u+6)) (hq : q.Prime) (h : 2*u+6 < q) :
    (n+6).factorization q = 0 := by
  rw [otherOffset he hq (by omega)];exact Nat.factorization_eq_zero_of_lt h

end Googology.PFR
