module
public import GoogologyProofs.PFR.BinaryLoss
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace Googology.PFR

/-! ## Bounding the prime support of a linear slope and its index -/

def SmallSupport (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 257

theorem supportDiv {m n : ℕ} (hn : SmallSupport n) (hd : m ∣ n) : SmallSupport m :=
  fun p hp h => hn p hp (h.trans hd)

theorem supportTotient {n : ℕ} (hn : 0 < n) (hs : SmallSupport n) : SmallSupport n.totient := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · subst n;simpa using hs
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have hu := hs _ hp hd
    have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have ht := ih _ (Nat.div_lt_self hn hp.one_lt) hq (supportDiv hs (Nat.div_dvd_of_dvd hd))
    have he := Nat.mul_div_cancel' hd
    generalize n/p = a at ht he
    rw [← he]
    intro r hr hrd
    by_cases hpa : p ∣ a
    · rw [Nat.totient_mul_of_dvd hpa] at hrd
      rcases hr.dvd_mul.mp hrd with h1|h1
      · exact (Nat.le_of_dvd hp.pos h1).trans hu
      · exact ht r hr h1
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpa] at hrd
      rcases hr.dvd_mul.mp hrd with h1|h1
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h1;omega
      · exact ht r hr h1

theorem slopeOrder {j : ℕ} (hj : 0 < j) : orderOf (2 : ZMod (2^j+1)) = 2*j := by
  let n := 2^j+1
  let x : ZMod n := 2
  have hneg : x^j = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have h0 := (ZMod.natCast_eq_zero_iff (2^j+1) n).mpr (dvd_refl n)
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h0
    exact h0
  have hd : orderOf x ∣ 2*j := orderOf_dvd_of_pow_eq_one (by
    rw [Nat.mul_comm,pow_mul,hneg];simp)
  have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
  have hl : j < orderOf x := by
    by_contra! h
    have he : 2^orderOf x ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simp [x])
    have h1 := Nat.pow_lt_pow_right (by decide : 1 < 2) hpos
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
    change _ % (2^j+1) = 1 % (2^j+1) at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he;omega
  change orderOf x = _
  obtain ⟨a,ha⟩ := hd
  rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with h|h|h
  · rw [h,Nat.mul_zero] at ha;omega
  · rw [h,Nat.mul_one] at ha;omega
  · have := Nat.mul_le_mul_left (orderOf x) h;omega

theorem slopeIndexSupport {j : ℕ} (hj : 0 < j) (hs : SmallSupport (2^j+1)) : SmallSupport j := by
  have hc : Nat.Coprime 2 (2^j+1) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have := dvd_pow_self 2 hj.ne';omega
  have ht := Nat.ModEq.pow_totient hc
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at he
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [slopeOrder hj] at hd
  exact supportDiv (supportTotient (by positivity) hs) ((dvd_mul_left j 2).trans hd)

end Googology.PFR
