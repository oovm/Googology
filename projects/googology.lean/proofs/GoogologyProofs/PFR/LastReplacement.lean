module
public import GoogologyProofs.PFR.ClosureSeparation

@[expose] public section

namespace Googology.PFR

/-! ## Last replacement before reaching a pure power of two -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem lastReplacement {B n w : ℕ} (h : Peel B n w) (hn : w < n) :
    ∃ p a : ℕ, p.Prime ∧ B < p ∧ 0 < a ∧ a*(p-1) = w ∧ w+a ≤ n ∧
      (a = 1 → 2 ≤ B → n = p) := by
  induction h with
  | stop => omega
  | @next p f k w hp hB hf hk hl h ih =>
    have hle := peelLe h
    have hdec := peelDecrease (f:=f) hp hk
    by_cases hv : w < f*(p-1)^k
    · obtain ⟨q,a,hq,hqB,ha,he,hg,hs⟩ := ih hv
      refine ⟨q,a,hq,hqB,ha,he,by omega,?_⟩
      intro ha1 hb
      have heq := hs ha1 hb
      have ho := hq.eq_two_or_odd
      have hd : 2 ∣ p-1 := by have := hp.eq_two_or_odd;omega
      have hd' : 2 ∣ f*(p-1)^k := dvd_mul_of_dvd_right (dvd_pow hd hk.ne') _
      omega
    · have he : w = f*(p-1)^k := by omega
      refine ⟨p,f*(p-1)^(k-1),hp,hB,Nat.mul_pos hf (Nat.pow_pos (Nat.sub_pos_of_lt hp.one_lt)),
        by rw [Nat.mul_assoc,← pow_succ,Nat.sub_add_cancel hk,← he],by omega,?_⟩
      intro ha hb
      have hf1 : f = 1 := by
        have := Nat.le_mul_of_pos_right f (Nat.pow_pos (n:=k-1) (Nat.sub_pos_of_lt hp.one_lt));omega
      rw [hf1,Nat.one_mul] at ha ⊢
      have hk1 : k = 1 := by
        by_contra! hne
        have := Nat.pow_lt_pow_right (show 1 < p-1 by omega) (show 0 < k-1 by omega)
        rw [pow_zero] at this;omega
      rw [hk1,pow_one]

theorem peelSquare {B n j c : ℕ} (hb : 2 ≤ B) (hc : 1 < c) (hn : n = 2^(2^j)+c)
    (h : Peel B n (2^(2^j))) : 2^(2^j) ≤ c*c := by
  obtain ⟨p,a,hp,hB,ha,he,hl,hs⟩ := lastReplacement h (by omega)
  have hodd : ¬ Tall 1 (p-1) := by
    rintro ⟨r,hr,hd,ht⟩
    have hdiv : r ∣ 2^(2^j) := he ▸ (show r ∣ a*(p-1) from dvd_mul_of_dvd_right hd _)
    have := Nat.le_of_dvd (by decide : 0 < 2) (hr.dvd_of_dvd_pow hdiv)
    change 1 < r-1 at ht;omega
  obtain ⟨v,hv⟩ := fermatShape hp (by omega) hodd
  have hpow : p-1 = 2^(2^v) := by rw [hv,FermatAt,Nat.add_sub_cancel]
  have ha1 : 1 < a := by
    by_contra! h1
    have := hs (by omega) hb
    rw [show a = 1 by omega,Nat.one_mul] at he;omega
  have hvj : v < j := by
    by_contra! h1
    have hge := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) h1)
    have := Nat.mul_lt_mul_of_pos_right ha1 (Nat.sub_pos_of_lt hp.one_lt)
    rw [Nat.one_mul] at this;omega
  have hsq : (p-1)*(p-1) ≤ 2^(2^j) := by
    rw [hpow,← pow_add,← Nat.mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hvj)
  have hpa : p-1 ≤ a := by
    by_contra! hgt
    have := Nat.mul_lt_mul_of_pos_right hgt (Nat.sub_pos_of_lt hp.one_lt);omega
  rw [← he]
  exact Nat.mul_le_mul (by omega) (by omega)

end Googology.PFR
