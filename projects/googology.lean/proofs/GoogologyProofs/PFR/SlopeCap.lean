module
public import GoogologyProofs.PFR.SlopeWindow

@[expose] public section

namespace Googology.PFR

/-! ## The largest slope index supported by primes at most 257 is eighteen -/

theorem binarySlopeCap {a : ℕ} (hs : SmallSupport (2^(2^a)+1)) : 2^a ≤ 128 := by
  have h2 := Nat.two_pow_pos a
  have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) h2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show 2^(2^a)+1 ≠ 1 by omega)
  have h257 := hs p hp hd
  have hodd : p ≠ 2 := by
    intro h;subst p
    have := dvd_pow_self 2 h2.ne';omega
  have hne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hh';have := hp.two_le;omega
  have hneg : (2 : ZMod p)^(2^a) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have h0 := (ZMod.natCast_eq_zero_iff (2^(2^a)+1) p).mpr hd
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h0;exact h0
  have hnot : (2 : ZMod p)^(2^a) ≠ 1 := by
    intro he
    have ht := (eq_neg_iff_add_eq_zero.mp hneg)
    rw [he,one_add_one_eq_two] at ht;exact hne ht
  have hfin : (2 : ZMod p)^(2^(a+1)) = 1 := by rw [pow_succ,pow_mul,hneg];simp
  have : Fact p.Prime := ⟨hp⟩
  have h := ZMod.orderOf_dvd_card_sub_one hne
  rw [orderOf_eq_prime_pow hnot hfin,pow_succ] at h
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h;omega

theorem slopeCap {j : ℕ} (hj : 0 < j) (hs : SmallSupport (2^j+1)) : j ≤ 18 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    suffices hu : j ≤ 4626 by have := slopeWindow hj hu hs;omega
    obtain ⟨a,d,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
    by_cases h1 : d = 1
    · rw [h1,Nat.mul_one] at he
      rw [he] at hs;have := binarySlopeCap hs;omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have hv : p ∣ j := by rw [he];exact dvd_mul_of_dvd_right hd _
    have h257 := slopeIndexSupport hj hs p hp hv
    have hodd : Odd p := by
      apply Nat.odd_iff.mpr
      have := Nat.odd_iff.mp ho
      have h2 : ¬ 2 ∣ p := fun h => (show ¬ 2 ∣ d by omega) (h.trans hd)
      omega
    have hr : 2^(j/p)+1 ∣ 2^j+1 := by
      have := hodd.nat_add_dvd_pow_add_pow (2^(j/p)) 1
      rwa [← pow_mul,Nat.div_mul_cancel hv,one_pow] at this
    have hb := ih (j/p) (Nat.div_lt_self hj hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hj hv) hp.pos) (supportDiv hs hr)
    have hm := Nat.mul_le_mul hb h257
    rw [Nat.div_mul_cancel hv] at hm;exact hm

theorem slopeEscape {j : ℕ} (hj : 19 ≤ j) : ∃ p : ℕ, p.Prime ∧ p ∣ 2^j+1 ∧ 257 < p := by
  by_contra! h
  have := slopeCap (j:=j) (by omega) h;omega

theorem slopeSharp : SmallSupport (2^18+1) := by
  intro p hp hd
  rw [show 2^18+1 = 5*13*37*109 by decide] at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with ((h|h)|h)|h <;> exact (Nat.le_of_dvd (by decide) h).trans (by decide)

end Googology.PFR
