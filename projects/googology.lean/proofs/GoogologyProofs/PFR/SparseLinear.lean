module
public import GoogologyProofs.PFR.LastReplacement

@[expose] public section

namespace Googology.PFR

/-! ## Two tests for the linear action at a large Fermat prime -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem pureGap (gap : ClosureSeparation) {B u e c : ℕ} (hb : 257 ≤ B) (hu : sixCap B ≤ u)
    (he : e ≤ u*u) (hs : ¬ Rich B (2^e+c)) (hn : ¬ Peel B (2^e+c) (2^e)) :
    2*u*2^e < 2^u*c := by
  have hv := (capOrder B).1.trans ((capOrder B).2.trans hu)
  have hm : ShortSlopes u (2^e) := by
    intro r hr hd
    exact ⟨0,show 2 ≤ u by omega,hr.dvd_of_dvd_pow hd⟩
  have ht := gap B u (2^e) 1 (2^e+c) hb hu (Nat.two_pow_pos _) hm
    (Nat.pow_le_pow_right (by decide) he) (by decide) (by omega)
    (Nat.add_pos_left (Nat.two_pow_pos _) _) hs (by simpa only [Nat.mul_one] using hn)
  rw [Nat.mul_one,show Nat.dist (2^e+c) (2^e) = c by unfold Nat.dist;omega] at ht
  exact ht

theorem sparseSlopePrime (gap : ClosureSeparation) {B j : ℕ} (hb : 257 ≤ B) (hj : sixCap B ≤ j)
    (hs : ¬ Rich B (2^j+1)) : (2^j+1).Prime := by
  have hv := (capOrder B).1.trans ((capOrder B).2.trans hj)
  by_cases h : Peel B (2^j+1) (2^j)
  · exact peelUnit h (by omega) rfl
  have ht := pureGap gap hb hj (Nat.le_mul_of_pos_right _ (by omega)) hs h
  rw [Nat.mul_one] at ht
  exact (not_lt.mpr (Nat.le_mul_of_pos_left _ (by omega)) ht).elim

theorem sparseShiftSquare (gap : ClosureSeparation) {B j c : ℕ} (hb : 257 ≤ B) (hj : sixCap B ≤ j)
    (hc : 1 < c) (hs : ¬ Rich B (2^(2^j)+c)) : 2^(2^j) ≤ c*c := by
  have hv := (capOrder B).1.trans ((capOrder B).2.trans hj)
  by_cases h : Peel B (2^(2^j)+c) (2^(2^j))
  · exact peelSquare (by omega) hc rfl h
  let u := 2^(j-1)
  have hu : j ≤ u := by have := Nat.lt_two_pow_self (n:=j-1);unfold u;omega
  have he : 2^j = u+u := by unfold u;rw [← Nat.mul_two,← pow_succ,Nat.sub_add_cancel (by omega)]
  have he' : 2^j ≤ u*u := by have := Nat.mul_le_mul_left u (show 2 ≤ u by omega);omega
  have ht := pureGap gap hb (hj.trans hu) he' hs h
  have hm := (Nat.le_mul_of_pos_left _ (show 0 < 2*u by omega)).trans ht.le
  rw [he,pow_add] at hm ⊢
  exact Nat.mul_self_le_mul_self (Nat.le_of_mul_le_mul_left hm (Nat.two_pow_pos _))

theorem largeFermatIndex {B j : ℕ} (hu : sixCap (sixCap B) < FermatAt j) : sixCap B ≤ j := by
  by_contra! hj
  have h1 : 2^j < E (sixCap B) := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans_lt (exp_m hj)
  have h2 : 2^(2^j) < E (E (sixCap B)) := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans_lt (exp_m h1)
  have h3 : E (E (sixCap B)) ≤ sixCap (sixCap B) := exp_m.monotone (exp_m.monotone (capOrder _).1)
  unfold FermatAt at hu;omega

theorem sparseLinear (gap : ClosureSeparation) {B p c : ℕ} (hb : 257 ≤ B) (hp : p.Prime)
    (hu : sixCap (sixCap B) < p) (hl : ¬ Tall 1 (p-1)) (hc : 1 < c)
    (hs : ¬ Rich B (finish p c)) : FermatLink B p (finish p c) ∧ p-1 ≤ c*c := by
  have hv := (capOrder B).1.trans (capOrder B).2
  have hw := (capOrder (sixCap B)).1.trans (capOrder (sixCap B)).2
  obtain ⟨j,hj⟩ := fermatShape hp (by omega) hl
  have he : p-1 = 2^(2^j) := by rw [hj,FermatAt,Nat.add_sub_cancel]
  have hJ := largeFermatIndex (B:=B) (j:=j) (by rw [← hj];exact hu)
  have hlt : B < j := by
    have := doubleExp (E (fourCap B));have := doubleExp (fourCap B)
    have := (capOrder B).1;unfold sixCap at hJ;omega
  rw [fermatAction hp he,Nat.add_comm c] at hs ⊢
  have hq := sparseSlopePrime gap hb hJ (fun hr => hs (richDvd (dvd_mul_right _ _) hr))
  obtain ⟨a,ha⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) (by omega) hq
  refine ⟨⟨a,by omega,by rw [hj,ha],by rw [ha] at hq;exact hq,by rw [ha];exact dvd_mul_right _ _⟩,?_⟩
  rw [he]
  exact sparseShiftSquare gap hb hJ hc (fun hr => hs (richDvd (dvd_mul_left _ _) hr))

end Googology.PFR
