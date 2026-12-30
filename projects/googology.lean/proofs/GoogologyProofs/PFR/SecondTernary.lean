module
public import GoogologyProofs.PFR.TernaryCut

@[expose] public section

namespace Googology.PFR

/-! ## Every nonlargest ternary cut gives a different translated order at the actual seed -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem secondTernary {B a b : ℕ} {v : Finset ℕ} {r c : ℕ → ℕ}
    (hl : after 52969 1 < 2*graham 2) (h : RootFamily (after 52969 0) 3 B v a b r c) :
    ∃ u : ℕ, T (2*longHorizon+85) ≤ u ∧ after 52969 0+6 = 3^u*(2*u+6) ∧
      ∀ s ⊆ v, ∀ i ∈ s, (∀ j ∈ s, i ≤ j) → (∃ j ∈ v, i < j) →
        a.factorization 3+i < u ∧
        (atRoot a b v r c s+6).factorization 3 = a.factorization 3+i := by
  obtain ⟨u,hu,he⟩ := seedOffset
  have ht : ¬ Tall (graham 1+1) (after 52969 0) := by
    rcases secondGap with h1 | h2
    · exact fun hh => (not_lt.mpr h1.le) (oneChainEnough hh)
    · exact (not_lt.mpr h2 hl).elim
  refine ⟨u,hu,he,?_⟩
  intro s hs i hi hmin hnext
  obtain ⟨j,hj,hij⟩ := hnext
  have hlt := beforeLastTernary h he ht (seedPowerGap hu) (hs hi) hj hij
  have hv := threeOffset he
  obtain ⟨ha,hn⟩ := familyBase h
  obtain ⟨hy,hy',hd⟩ := rootLoss Nat.prime_three ha h.2.2.2.1 hn hs hi hmin
  have hh := unequalSubOrder (x:=after 52969 0+6) Nat.prime_three
    (Nat.sub_pos_of_lt hy') (by omega) (by rw [hd,hv];omega)
  rw [show after 52969 0+6-(after 52969 0-atRoot a b v r c s) = atRoot a b v r c s+6 by omega,
    hd,hv,min_eq_right (by omega)] at hh
  exact ⟨hlt,hh⟩

end Googology.PFR
