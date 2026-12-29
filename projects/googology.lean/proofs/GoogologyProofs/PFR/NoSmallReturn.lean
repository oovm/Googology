module
public import GoogologyProofs.PFR.NinePeriod

@[expose] public section

namespace Googology.PFR

/-! ## No actual return from a second output supported on two and three -/

set_option exponentiation.threshold 1024

theorem onlyThreePower {n : ℕ} (ho : n%2 = 1) (hl : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 3) :
    ∃ b : ℕ, n = 3^b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hd := Nat.minFac_dvd n
      have h3 : n.minFac = 3 := by
        have := hl _ hp hd
        have := hp.two_le
        have h2 : n.minFac ≠ 2 := by intro h;rw [h] at hd;omega
        omega
      obtain ⟨b,hb⟩ := ih _ (Nat.div_lt_self (by omega) hp.one_lt) (oddQuotient ho hd)
        (fun r hr h => hl _ hr (h.trans (Nat.div_dvd_of_dvd hd)))
      exact ⟨b+1,by rw [pow_succ',← hb,← h3,Nat.mul_div_cancel' hd]⟩
    · exact ⟨0,by rw [pow_zero];omega⟩

theorem twoThreeShape {n : ℕ} (hn : 0 < n) (hl : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 3) :
    ∃ a b : ℕ, n = 2^a*3^b := by
  obtain ⟨a,d,hd,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨b,hb⟩ := onlyThreePower (Nat.odd_iff.mp hd)
    (fun r hr h => hl _ hr (by rw [he];exact dvd_mul_of_dvd_right h _))
  exact ⟨a,b,by rw [he,hb]⟩

theorem twoThreeAction (a b : ℕ) : finish (2^a*3^b) 1 + 4 = (a+5)*2^b := by
  rw [binaryPrefix _ _ _ (Nat.pow_pos (by decide)),power Nat.prime_three,three,
    show 1+a+4 = a+5 by omega]

theorem secondThreeImpossible {a w d : ℕ} (he : after 52969 1 = 2^a*3)
    (hs : BinarySource w d) (hy : after 52969 2 = 2^w*d) : False := by
  have h0 := secondHuge
  have ha : 10 ≤ a := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ 9);omega
  have hv := (smallOddPart (by decide) (by decide) he).1 rfl
  change finish (after 52969 1) 1 = _ at hy
  rw [he,binaryPrefix _ _ _ (by decide),(low _).1] at hy
  have hd := sourceDigits hs
  have ht : 1+a+2 ∣ d := oddDivisorCancel (v:=w) (by omega) (by rw [← hy];exact dvd_mul_left _ _)
  have := Nat.le_of_dvd (by omega : 0 < d) ht;omega

theorem noSmallReturn {w d : ℕ} (hs : BinarySource w d) (hy : after 52969 2 = 2^w*d)
    (hl : ∀ r : ℕ, r.Prime → r ∣ after 52969 1 → r ≤ 3) : False := by
  obtain ⟨a,b,he⟩ := twoThreeShape (afterPos 1) hl
  have ht := hy
  change finish (after 52969 1) 1 = _ at ht
  rw [he,binaryPrefix _ _ _ (Nat.pow_pos (by decide)),power Nat.prime_three] at ht
  by_cases h4 : 4 ≤ b
  · exact sourceThreeBlock hs h4 ht
  have h3 : b ≠ 3 := by
    intro h;subst b
    have hd := sourceDigits hs
    have h8 : 8 ∣ 2^w*d := by
      have hw : 3 ≤ w := by
        by_contra! hw
        have h1 := three 3 (1+a)
        have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ 2)) (by omega : d ≤ 9)
        have h0 := secondHuge
        have ha : 10 ≤ a := by
          by_contra! h
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ 9);omega
        omega
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hw) _
    have := three 3 (1+a);omega
  have h2 : b ≤ 2 := by omega
  interval_cases b
  · rw [pow_zero,Nat.mul_one] at he;exact secondNotPow _ he
  · rw [pow_one] at he;exact secondThreeImpossible he hs hy
  · exact fourthNineImpossible he hs hy

end Googology.PFR
