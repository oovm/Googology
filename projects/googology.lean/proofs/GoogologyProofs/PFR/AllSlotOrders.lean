module
public import GoogologyProofs.PFR.BinaryControls

@[expose] public section

namespace Googology.PFR

/-! ## One readout for every path, before any choice of a meeting prime -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem allSlotOrders {n u w g b : ℕ} (h : RootSlot n w g b) (hn : 12 ∣ n)
    (hw : 0 < w) (he : n+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u) :
    let z := (n-b).factorization 3
    let e := (n-b).factorization 2
    (b+6).factorization 3 = z ∧ z < u ∧ u < 9*(u-z)^2 ∧ u < 2*(e+2)*(u-z) ∧
      ∀ d : ℕ, ¬ Tall d n → u < 2*(d+1)*(u-z) := by
  have hp := Nat.mul_pos (slotIdentity h).1 hw
  have hn' := (slotIdentity h).2
  obtain ⟨hz,hgap⟩ := slotMargin h hn hw he hu (Nat.ordProj_dvd (g*w) 3)
  have hh := unequalSubOrder (x:=n+6) Nat.prime_three hp (by omega) (by rw [threeOffset he];omega)
  rw [show n+6-g*w = b+6 by omega,threeOffset he,min_eq_right (by omega)] at hh
  dsimp only
  rw [show n-b = g*w by omega]
  exact ⟨hh,hz,hgap,binaryControls h hn hw he hu,
    fun _ ht => shortMargin h hn hw he hu (Nat.ordProj_dvd (g*w) 3) ht⟩

theorem actualTrace {u : ℕ} (he : after 52969 0+6 = 3^u*(2*u+6)) (hu : 65536 ≤ u)
    {l : List ℕ} (h : PrimeTrace (after 52969 0) l) :
    let z := 1+traceWeight l
    z < u ∧ u < 9*(u-z)^2 ∧
      (after 52969 1 < 2*graham 2 → u < 2*(graham 1+2)*(u-z)) := by
  have hh := traceMargin h firstTwelve.1 (afterPos 0) he hu
  rw [firstTwelve.2] at hh
  refine ⟨hh.1,hh.2,?_⟩
  intro hl
  exact lt_of_not_ge (fun hi => (not_le.mpr hl) (traceForcesLarge h he hu hi))

end Googology.PFR
