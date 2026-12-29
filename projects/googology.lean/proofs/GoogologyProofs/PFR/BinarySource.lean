module
public import GoogologyProofs.PFR.BinaryFeedback

@[expose] public section

namespace Googology.PFR

/-! ## The last prime action before a binary feedback value -/

/-- Exactly the odd parts that can feed a power of two. -/
def BinarySource (v d : ℕ) : Prop :=
  (d = 1 ∧ BinaryValue (v+1)) ∨ (d = 3 ∧ BinaryValue (v+3)) ∨
  (d = 9 ∧ BinaryValue (v+4))

theorem binarySource {y : ℕ} (hy : 0 < y) (hb : BinaryValue (finish y 1)) :
    ∃ v d : ℕ, y = 2^v*d ∧ BinarySource v d := by
  obtain ⟨v,d,hd,he⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
  rw [he] at hb
  exact ⟨v,d,he,(binaryFeedback v d (Nat.odd_iff.mp hd)).mp hb⟩

theorem sourceDigits {v d : ℕ} (hs : BinarySource v d) :
    d = 1 ∨ d = 3 ∨ d = 9 := by
  rcases hs with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

theorem sourceThreeOdd {v : ℕ} (hs : BinarySource v 3) : v%2 = 1 := by
  rcases hs with ⟨h,_⟩|⟨_,k,h⟩|⟨h,_⟩ <;> try omega
  cases k with
  | zero => rw [pow_zero] at h;omega
  | succ k => rw [pow_succ] at h;omega

theorem sourceNineMod {v : ℕ} (hs : BinarySource v 9) : v%6 ≠ 2 := by
  rcases hs with ⟨h,_⟩|⟨h,_⟩|⟨_,h⟩ <;> try omega
  intro hv
  exact binaryForbidden (n:=v+4) ⟨3,by decide,by decide,by omega⟩ h

theorem slopeRestriction {q e v d y : ℕ} (hq : q.Prime) (hl : 5 ≤ q)
    (he : q-1 = 2^e) (hs : BinarySource v d) (hy : finish q y = 2^v*d) :
    (q = 5 ∧ e = 2 ∧ (d = 3 ∨ d = 9)) ∨ (q = 257 ∧ e = 8 ∧ d = 9) := by
  have ⟨h1,h2⟩ := fermatIndex q e hq hl he
  have h3 : e+1 ∣ d := oddDivisorCancel (v:=v) (by omega) (by
    rw [← hy,fermatAction hq he];exact dvd_mul_right _ _)
  have hd := sourceDigits hs
  have hh : e+1 ∣ 9 := by
    rcases hd with h|h|h
    · rw [h] at h3;exact h3.trans (one_dvd 9)
    · rw [h] at h3;exact h3.trans (by decide : 3 ∣ 9)
    · rwa [h] at h3
  obtain ⟨k,hk,hm⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show e+1 ∣ 3^2 from hh)
  interval_cases k <;> norm_num at hm
  · omega
  · rw [show e = 2 by omega] at he h3;omega
  · rw [show e = 8 by omega] at he h3;omega

theorem repeatedSlopeImpossible {q e v d u : ℕ} (hq : q.Prime) (hl : 5 ≤ q)
    (he : q-1 = 2^e) (hs : BinarySource v d)
    (hy : finish q (finish q u) = 2^v*d) : False := by
  have hc := slopeRestriction hq hl he hs hy
  rw [fermatAction hq he,fermatAction hq he] at hy
  rcases hc with ⟨_,rfl,h|h⟩|⟨_,rfl,h⟩
  · subst d;have := oddIndexThree (sourceThreeOdd hs);omega
  · subst d;omega
  · subst d;exact sourceNineMod hs (powTwoModNine (by omega))

theorem sourceThreeBlock {v d k z : ℕ} (hs : BinarySource v d) (hk : 4 ≤ k)
    (hy : (finish 3)^[k] z = 2^v*d) : False := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply] at hy
  have ht := three 4 ((finish 3)^[i] z)
  rw [hy] at ht
  have hd := sourceDigits hs
  by_cases hv : 3 ≤ v
  · have h8 : 8 ∣ 2^v*d := dvd_mul_of_dvd_left (pow_dvd_pow 2 hv) _
    omega
  · have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : v ≤ 2)) (by omega : d ≤ 9)
    omega

end Googology.PFR
