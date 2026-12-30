module
public import GoogologyProofs.PFR.AllSlotOrders
public import GoogologyProofs.PFR.SecondTernary

@[expose] public section

namespace Googology.PFR

/-! ## The original seed, without an analytic hypothesis or an exceptional cut -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem seedRoom : ∃ u : ℕ, 65536 ≤ u ∧ after 52969 0+6 = 3^u*(2*u+6) := by
  obtain ⟨u,hu,he⟩ := seedOffset
  have hh : 3^11 ≤ 3^(2*longHorizon+85) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨u,(by decide : 65536 ≤ 3^11).trans (hh.trans ((te _).trans hu)),he⟩

theorem secondPathOrders :
    ∃ u : ℕ, 65536 ≤ u ∧ after 52969 0+6 = 3^u*(2*u+6) ∧
      (∀ p ∈ Reach (after 52969 0), 6*3^(2*orderAt 3 p) < after 52969 0) ∧
      (∀ l : List ℕ, PrimeTrace (after 52969 0) l →
        let z := 1+traceWeight l
        z < u ∧ u < 9*(u-z)^2 ∧ (after 52969 1 < 2*graham 2 → u < 2*(graham 1+2)*(u-z))) ∧
      ∀ (B a b : ℕ) (v : Finset ℕ) (r c : ℕ → ℕ), RootFamily (after 52969 0) 3 B v a b r c →
        ∀ s ⊆ v, ∀ i ∈ s, (∀ j ∈ s, i ≤ j) →
          let z := a.factorization 3+i
          z < u ∧ u < 9*(u-z)^2 ∧ (atRoot a b v r c s+6).factorization 3 = z := by
  obtain ⟨u,hu,he⟩ := seedRoom
  have hh : 6 < after 52969 0 := by
    have hx : after 52969 0 % 1440 = 444 := feedback1440
    omega
  exact ⟨u,hu,he,fun _ hp => (hitSquare firstTwelve.1 hh hp he hu).2,
    fun _ hl => actualTrace he hu hl,
    fun _ _ _ _ _ _ hf _ hs _ hi hm => fullTernary hf firstTwelve.1 he hu hs hi hm⟩

end Googology.PFR
