module
public import GoogologyProofs.PFR.HitClosure

@[expose] public section

namespace Googology.PFR

/-! ## Eliminate a prime only after collecting all its occurrences -/

set_option maxRecDepth 4096

/-- The auxiliary replacement is not the box rewrite. -/
inductive Peel (B : ℕ) : ℕ → ℕ → Prop where
  | stop (n : ℕ) : Peel B n n
  | next {p f k w : ℕ} : p.Prime → B < p → 0 < f → 0 < k →
      (∀ q : ℕ, q.Prime → q ∣ f → q < p) → Peel B (f*(p-1)^k) w → Peel B (f*p^k) w

theorem peelDecrease {p f k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    f*(p-1)^k+f*(p-1)^(k-1) ≤ f*p^k := by
  have h0 := hp.one_lt
  have h1 := Nat.pow_le_pow_left (Nat.sub_le p 1) (k-1)
  rw [← Nat.mul_add,show (p-1)^k = (p-1)^(k-1)*(p-1) by
    rw [← pow_succ,Nat.sub_add_cancel hk],← Nat.mul_succ,show (p-1).succ = p by omega]
  have hv := Nat.mul_le_mul_right p h1
  rw [← pow_succ,Nat.sub_add_cancel hk] at hv
  exact Nat.mul_le_mul_left _ hv

theorem peelLe {B n w : ℕ} (h : Peel B n w) : w ≤ n := by
  induction h with
  | stop => exact le_rfl
  | next hp hb hf hk hl h ih =>
    exact ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

theorem peelLoss {B n w : ℕ} (h : Peel B n w) (hne : w < n) :
    ∃ p f k : ℕ, p.Prime ∧ B < p ∧ 0 < f ∧ 0 < k ∧ n = f*p^k ∧
      w ≤ f*(p-1)^k ∧ w + f*(p-1)^(k-1) ≤ n := by
  cases h with
  | stop => omega
  | @next p f k w hp hb hf hk hl h =>
    exact ⟨p,f,k,hp,hb,hf,hk,rfl,peelLe h,(Nat.add_le_add_right (peelLe h) _).trans
      (peelDecrease hp hk)⟩

theorem peelUnit {B n w : ℕ} (h : Peel B n w) (hb : 2 ≤ B) (he : n = w+1) : n.Prime := by
  obtain ⟨p,f,k,hp,hB,hf,hk,hprod,_,hl⟩ := peelLoss h (by omega)
  have hf' := Nat.le_mul_of_pos_right f (Nat.pow_pos (n:=k-1) (by omega : 0 < p-1))
  have hf1 : f = 1 := by omega
  rw [hf1,Nat.one_mul] at hl hprod
  have hk1 : k = 1 := by
    by_contra! hn
    have := Nat.pow_lt_pow_right (show 1 < p-1 by omega) (show 0 < k-1 by omega)
    rw [pow_zero] at this;omega
  rw [hprod,hk1,pow_one];exact hp

end Googology.PFR
