module
public import GoogologyProofs.PFR.ExactSeventeen

@[expose] public section

namespace Googology.PFR

/-! ## Two distinct three-round histories with the same exact terminal length and output -/

def ExactEnd (n L B : ℕ) : Prop :=
  ∃ z : ℕ, L+B ≤ z ∧ ¬ 5 ∣ z ∧ n = (finish 17)^[L] z ∧
    ∀ y : ℕ, n ≠ (finish 17)^[L+1] y

def endBudget (L B : ℕ) : ℕ := 2*(5^L*(L+B+20)+B)+4*5^L+10

theorem realizeFive {d w L B : ℕ} (hd : 0 < d) (hl : 2 ≤ L) (hw : endBudget L B ≤ w) :
    ∃ a b : ℕ, B ≤ a ∧ B ≤ b ∧ (a+5)*2^b = d*2^w ∧ ExactEnd (2^a*3^b*5) L B := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_comm 2 r] at hw ⊢
  let A := 5^(r+2)*(r+2+B+20)+B
  have h5 := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : r+1 ≤ r+2)
  unfold endBudget at hw
  obtain ⟨a,b,u,ha,hb,he,hx,hh,hn⟩ := exactLiftPair (w:=w) hd r A (by unfold A;omega)
  refine ⟨a,b,by unfold A at ha;omega,by unfold A at hb;omega,?_,?_⟩
  · rw [he,Nat.mul_assoc,← pow_add,Nat.add_comm u b,hx]
  · apply exactSeventeen
    · have h1 := Nat.lt_two_pow_self (n:=a)
      have h2 := Nat.le_mul_of_pos_right (2^a) (Nat.pow_pos (by decide : 0 < 3) (n:=b))
      unfold A at ha;omega
    · rw [show 2^a*3^b*5+20 = (2^a*3^b+4)*5 by ring,pow_succ 5 (r+1)]
      exact Nat.mul_dvd_mul hh (dvd_refl 5)
    · rw [show 2^a*3^b*5+20 = (2^a*3^b+4)*5 by ring,pow_succ 5 (r+2)]
      exact fun h => hn ((Nat.mul_dvd_mul_iff_right (by decide : 0 < 5)).mp h)

def FiveModel (n L B : ℕ) : Prop :=
  (∃ a b : ℕ, B ≤ a ∧ B ≤ b ∧ n = 2^a*3^b*5) ∧ ExactEnd n L B

theorem pairedModels {L B s : ℕ} (hl : 2 ≤ L) (hs : endBudget L B+4 ≤ 2^s) :
    ∃ x y : ℕ, FiveModel x L B ∧ FiveModel y L B ∧ x ≠ y ∧
      finish x 1 = 3*2^(2^(s+1)-3) ∧ finish y 1 = 9*2^(2^s-4) ∧
      finish (finish x 1) 1 = 2^(s+2) ∧ finish (finish y 1) 1 = 2^(s+2) := by
  have ht : 2^(s+1) = 2^s*2 := pow_succ _ _
  obtain ⟨a,b,ha,hb,hx,hex⟩ := realizeFive (by decide : 0 < 1) hl
    (by omega : endBudget L B ≤ 2^(s+1)-3)
  obtain ⟨c,d,hc,hd,hy,hey⟩ := realizeFive (by decide : 0 < 3) hl
    (by omega : endBudget L B ≤ 2^s-4)
  let x := 2^a*3^b*5
  let y := 2^c*3^d*5
  have h1 : finish x 1 = 3*2^(2^(s+1)-3) := by unfold x;rw [fiveTopAction,hx,Nat.one_mul]
  have h2 : finish y 1 = 9*2^(2^s-4) := by unfold y;rw [fiveTopAction,hy,← Nat.mul_assoc,show (3:ℕ)*3 = 9 by decide]
  refine ⟨x,y,⟨⟨a,b,ha,hb,rfl⟩,hex⟩,⟨⟨c,d,hc,hd,rfl⟩,hey⟩,?_,h1,h2,?_,?_⟩
  · intro h
    have ht := (h1.symm.trans (congrArg (fun n => finish n 1) h)).trans h2
    have hv : 3 ∣ 2^(2^(s+1)-3) := by omega
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hv)
  · rw [h1,Nat.mul_comm 3,pow_add 2 s 2]
    have h := twoThreeAction (2^(s+1)-3) 1;rw [pow_one] at h;omega
  · rw [h2,Nat.mul_comm 9,pow_add 2 s 2]
    have h := twoThreeAction (2^s-4) 2;rw [show 3^2 = 9 by decide] at h;omega

end Googology.PFR
