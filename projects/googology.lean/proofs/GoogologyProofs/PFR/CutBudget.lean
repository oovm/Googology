module
public import GoogologyProofs.PFR.PrivateTransport

@[expose] public section

namespace Googology.PFR

/-! ## Extra room for two cuts per branch and the exclusion of one tied order -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem budgetExponent (B : ℕ) (hb : 257 ≤ B) : cutBudget B+1 ≤ E (4*B+3) := by
  let x := B+1
  have h1 : x+1 ≤ x*x := by
    have h2 := Nat.mul_le_mul_right x (show 2 ≤ x by unfold x;omega);omega
  have h2 : x ≤ E B := by have := doubleExp B;unfold x;omega
  have h3 : x*x ≤ E (2*B) := by
    have hh := Nat.mul_self_le_mul_self h2
    unfold E at hh ⊢;rw [← pow_add,← Nat.two_mul] at hh;exact hh
  have h4 : x*x+(x+1) ≤ E (2*B+1) := by
    rw [show E (2*B+1) = E (2*B)*3 by unfold E;rw [pow_succ]];omega
  have h5 := Nat.mul_self_le_mul_self h4
  have h6 : cutBudget B ≤ E (4*B+2) := by
    rw [show 4*B+2 = (2*B+1)+(2*B+1) by omega]
    unfold E;rw [pow_add];exact h5
  rw [show E (4*B+3) = E (4*B+2)*3 by unfold E;rw [pow_succ]]
  have := Nat.pow_pos (n:=4*B+2) (show 0 < 3 by decide)
  unfold E at h6 ⊢;omega

theorem roomForCuts {B d : ℕ} (hb : 257 ≤ B) (hd : d ≤ B) :
    (cutBudget B+1)^d ≤ E (E B) := by
  have h1 := (Nat.pow_le_pow_left (budgetExponent B hb) d).trans
    (Nat.pow_le_pow_right (show 0 < E (4*B+3) from Nat.pow_pos (by decide)) hd)
  have h2 : (4*B+3)*B ≤ E B := by
    clear hd h1 d
    induction B,hb using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show E (k+1) = E k*3 by unfold E;rw [pow_succ]]
      have hh := Nat.mul_le_mul_right k (show 8 ≤ 4*k+3 by omega)
      rw [Nat.mul_add (4*(k+1)+3) k 1,Nat.mul_one,show 4*(k+1)+3 = (4*k+3)+4 by omega,
        Nat.add_mul (4*k+3) 4 k]
      omega
  exact h1.trans (by unfold E;rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) h2)

end Googology.PFR
