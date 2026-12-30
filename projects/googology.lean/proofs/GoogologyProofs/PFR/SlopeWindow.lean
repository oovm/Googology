module
public import GoogologyProofs.PFR.SlopeOrder

@[expose] public section

namespace Googology.PFR

/-! ## A finite support certificate on the first possible failing index -/

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 8192

def slopeMask : ℕ := (Nat.factorial 257)^2

def escapePart (j : ℕ) : ℕ := (2^j+1)/Nat.gcd (2^j+1) slopeMask

def escapeCheck (j : ℕ) : Bool :=
  decide (1 < escapePart j) && decide (Nat.gcd (escapePart j) slopeMask = 1)

theorem escapeSound {j : ℕ} (he : escapeCheck j = true) : ¬ SmallSupport (2^j+1) := by
  simp only [escapeCheck,Bool.and_eq_true,decide_eq_true_eq] at he
  intro hs
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt he.1)
  have hd' : escapePart j ∣ 2^j+1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hl := hs _ hp (hd.trans hd')
  have hm : p ∣ slopeMask := dvd_pow (Nat.dvd_factorial hp.pos hl) (by decide : 2 ≠ 0)
  have := Nat.dvd_gcd hd hm
  rw [he.2] at this;exact hp.ne_one (Nat.dvd_one.mp this)

theorem escapeWindow : ∀ r : Fin 4608, escapeCheck (r.val+19) = true := by decide +kernel

theorem escapeSmall : ∀ r : Fin 19, r.val = 11 ∨ r.val = 13 ∨ r.val = 15 ∨ r.val = 16 ∨ r.val = 17 →
    escapeCheck r.val = true := by decide +kernel

theorem slopeWindow {j : ℕ} (hj : 0 < j) (hu : j ≤ 4626) (hs : SmallSupport (2^j+1)) :
    j ≤ 10 ∨ j = 12 ∨ j = 14 ∨ j = 18 := by
  by_cases h : 19 ≤ j
  · have ht := escapeWindow ⟨j-19,by omega⟩
    change escapeCheck (j-19+19) = true at ht
    rw [Nat.sub_add_cancel h] at ht;exact False.elim (escapeSound ht hs)
  by_contra! h'
  exact escapeSound (escapeSmall ⟨j,by omega⟩ (by simp only;omega)) hs

end Googology.PFR
