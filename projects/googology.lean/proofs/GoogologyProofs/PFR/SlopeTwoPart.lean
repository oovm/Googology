module
public import GoogologyProofs.PFR.SparseDescent

@[expose] public section

namespace Googology.PFR

/-! ## Prime divisors of a slope have the same two-part in the order of two -/

set_option maxRecDepth 4096

def FermatAt (a : ℕ) : ℕ := 2^(2^a)+1

def LowAbove (B n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → B < p → ¬ Tall 1 (p-1)

theorem fermatShape {p : ℕ} (hp : p.Prime) (hl : 2 < p) (hs : ¬ Tall 1 (p-1)) :
    ∃ a : ℕ, p = FermatAt a := by
  obtain ⟨e,he⟩ := binaryOnly _ (Nat.sub_pos_of_lt hp.one_lt) hs
  obtain ⟨a,rfl,_⟩ := blockIndex hp hl he
  exact ⟨a,by unfold FermatAt;omega⟩

theorem orderMinus {j p : ℕ} (hj : 0 < j) (hp : p.Prime) (hd : p ∣ 2^j+1) :
    (2 : ZMod p)^j = -1 ∧ (2 : ZMod p)^j ≠ 1 ∧
    orderOf (2 : ZMod p) ∣ p-1 ∧ orderOf (2 : ZMod p) ∣ 2*j := by
  have hodd : p ≠ 2 := by
    intro h;subst p
    have := dvd_pow_self 2 hj.ne';omega
  have hne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hh';have := hp.two_le;omega
  have hneg : (2 : ZMod p)^j = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have h0 := (ZMod.natCast_eq_zero_iff (2^j+1) p).mpr hd
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h0;exact h0
  have hnot : (2 : ZMod p)^j ≠ 1 := by
    intro he
    have ht := (eq_neg_iff_add_eq_zero.mp hneg)
    rw [he,one_add_one_eq_two] at ht;exact hne ht
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨hneg,hnot,ZMod.orderOf_dvd_card_sub_one hne,orderOf_dvd_of_pow_eq_one
    (by rw [Nat.mul_comm,pow_mul,hneg];simp)⟩

theorem orderTwoPart {a d p : ℕ} (ho : Odd d) (hp : p.Prime) (hd : p ∣ 2^(2^a*d)+1) :
    2^(a+1) ∣ p-1 := by
  have hj := Nat.mul_pos (Nat.two_pow_pos a) (show 0 < d by have := Nat.odd_iff.mp ho;omega)
  obtain ⟨hneg,_,hv,_⟩ := orderMinus hj hp hd
  let x := (2 : ZMod p)^d
  have h : x^(2^a) = -1 := by unfold x;rw [← pow_mul,Nat.mul_comm];exact hneg
  have hnot : x^(2^a) ≠ 1 := by
    unfold x;rw [← pow_mul,Nat.mul_comm];exact (orderMinus hj hp hd).2.1
  have hfin : x^(2^(a+1)) = 1 := by rw [pow_succ,pow_mul,h];simp
  rw [← orderOf_eq_prime_pow hnot hfin]
  exact (orderOf_pow_dvd d).trans hv

theorem fermatOfSlope {a d b : ℕ} (ho : Odd d) (hp : (FermatAt b).Prime)
    (hd : FermatAt b ∣ 2^(2^a*d)+1) : b = a := by
  have hj := Nat.mul_pos (Nat.two_pow_pos a) (show 0 < d by have := Nat.odd_iff.mp ho;omega)
  obtain ⟨_,hne,_,hv⟩ := orderMinus hj hp hd
  have hh : ¬ orderOf (2 : ZMod (FermatAt b)) ∣ 2^a*d := fun h => hne (orderOf_dvd_iff_pow_eq_one.mp h)
  unfold FermatAt at hv hh
  rw [slopeOrder (Nat.two_pow_pos b)] at hv hh
  have hv' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hv
  by_cases h : b ≤ a
  · by_contra hne'
    have h1 := pow_dvd_pow 2 (show b+1 ≤ a by omega)
    rw [pow_succ'] at h1
    exact hh (dvd_mul_of_dvd_left h1 _)
  · have h1 := (pow_dvd_pow 2 (show a+1 ≤ b by omega)).trans hv'
    rw [pow_succ] at h1
    have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) h1
    have := Nat.odd_iff.mp ho;omega

end Googology.PFR
