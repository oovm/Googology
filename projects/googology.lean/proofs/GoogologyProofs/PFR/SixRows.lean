module
public import GoogologyProofs.PFR.ReturnFilter

@[expose] public section

namespace Googology.PFR

/-! ## A common period for the two short prefixes before 257 -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

theorem bigPeriod {y w : ℕ} (hy : 0 < y) (he : y+256 = 2^w) (hb : BinaryValue (w+4)) :
    2^w%8160 = 4096 := by
  have h12 := (bigExponent hy he hb).1
  obtain ⟨s,hs⟩ := hb
  have h4 : 4 ≤ s := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ 3);omega
  have h16 : 16 ∣ 2^s := pow_dvd_pow 2 h4
  have hv : w%16 = 12 := by omega
  have hz := reduceTwoPeriod (by decide : 1 < 255) (by decide : 2^16%255 = 1) w
  rw [hv] at hz
  have h32 : 32 ∣ 2^w := pow_dvd_pow 2 (by omega : 5 ≤ w)
  omega

def weakRow (x : ℕ) : Prop :=
  8 ∣ x+4 ∨ 27 ∣ x+6 ∨ 5 ∣ x+20 ∨ 81 ∣ x+288 ∨ 4913 ∣ x+69632

theorem weakEnd {x : ℕ} (h : EndFilter x) : weakRow x := by
  rcases h with h|h|h|h|h
  · exact .inl ((by decide : 8 ∣ 2^20).trans h)
  · exact .inr (.inl ((by decide : 27 ∣ 3^4).trans h))
  · exact .inr (.inr (.inl ((by decide : 5 ∣ 5^3).trans h)))
  · exact .inr (.inr (.inr (.inl ((by decide : 81 ∣ 9^3).trans h))))
  · exact .inr (.inr (.inr (.inr h)))

set_option maxHeartbeats 1200000 in
theorem sixRows {a x : ℕ} (hx : x = 2^a)
    (h : (a%408 = 167 ∧ EndFilter (x*257)) ∨
         (a%408 = 285 ∧ EndFilter (x*3*257)) ∨
         (a%408 = 140 ∧ EndFilter (x*9*257)) ∨
         (a%408 = 343 ∧ EndFilter (x*17*257)) ∨
         (a%408 = 373 ∧ EndFilter (x*3*17*257)) ∨
         (a%408 = 184 ∧ EndFilter (x*9*17*257))) : False := by
  have h3 : 3 ≤ a := by have := Nat.mod_le a 408;omega
  have h8 : 8 ∣ x := by rw [hx];exact pow_dvd_pow 2 h3
  have hp : x%13005 = 2^(a%408)%13005 := by
    rw [hx];exact reduceTwoPeriod (by decide) (by decide : 2^408%13005 = 1) a
  rcases h with ⟨ha,h⟩|⟨ha,h⟩|⟨ha,h⟩|⟨ha,h⟩|⟨ha,h⟩|⟨ha,h⟩ <;>
    rw [ha] at hp <;> norm_num at hp <;> replace h := weakEnd h <;> unfold weakRow at h <;> omega

theorem noShortPrefix {a b w : ℕ} (hb : b ≤ 2) (hw : 2^w%8160 = 4096)
    (he : (a+5)*2^b+252 = 2^w) (hf : EndFilter (2^a*3^b*257)) : False := by
  apply sixRows (a:=a) rfl
  interval_cases b
  · rw [pow_zero,Nat.mul_one] at hf;exact .inl ⟨by omega,hf⟩
  · exact .inr (.inl ⟨by omega,hf⟩)
  · exact .inr (.inr (.inl ⟨by omega,hf⟩))

theorem noSeventeenPrefix {a b w : ℕ} (hb : b ≤ 2) (hw : 2^w%8160 = 4096)
    (he : 5*((a+5)*2^b)+316 = 2^w) (hf : EndFilter (2^a*3^b*17*257)) : False := by
  apply sixRows (a:=a) rfl
  right;right;right
  interval_cases b
  · rw [pow_zero,Nat.mul_one] at hf;exact .inl ⟨by omega,hf⟩
  · exact .inr (.inl ⟨by omega,hf⟩)
  · exact .inr (.inr ⟨by omega,hf⟩)

end Googology.PFR
