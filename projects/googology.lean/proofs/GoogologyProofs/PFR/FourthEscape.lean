module
public import GoogologyProofs.PFR.SmoothSeparation

@[expose] public section

namespace Googology.PFR

/-! ## Exclusion of both alternatives for the fourth output -/

set_option exponentiation.threshold 1024 in
theorem generatedLargePrime (sep : SmoothSeparation) {n t : ℕ} (ht : 2^528 ≤ t)
    (hn : n ≤ t) (hpos : 0 < n) (hh : Tall 1 n)
    (hu : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 65537) :
    ∃ p : ℕ, p.Prime ∧ p ∣ finish (n^t) t ∧ 257 < p := by
  by_contra! hs
  obtain ⟨T,M,x,hT,hm,hp,hM,hx,hx',hneq,hw⟩ := suffixDescent ht hn hpos hh hu
  have hb := Nat.mul_le_mul_left T (hn.trans hT)
  have hy := noDecrease _ t (Nat.pow_pos (n:=t) hpos)
  exact impossibleWindow sep (M:=M) (x:=x) (y:=finish (n^t) t) (ht.trans hT)
    ⟨hm,hp,hM.trans (Nat.pow_le_pow_right (by decide) hb),hx,hx',by omega,hs,hneq,hw⟩

theorem secondEscapes (sep : SmoothSeparation) : ¬ SmallSupport (after 52969 1) := by
  intro hs
  obtain ⟨T,M,x,ht,hw⟩ := actualWindow hs
  exact impossibleWindow sep ht.le hw

theorem secondLargePrime (sep : SmoothSeparation) :
    ∃ p : ℕ, p.Prime ∧ p ∣ after 52969 1 ∧ 257 < p := by
  by_contra! hs
  exact secondEscapes sep hs

theorem noReturnFromSecond (sep : SmoothSeparation) (c : ℕ) (hc : 0 < c) :
    ¬ BinaryValue (finish (finish (after 52969 1) c) 1) := by
  intro hb
  have hp := afterPos 1
  exact secondEscapes sep (returnBound hp (hc.trans_le (noDecrease _ _ hp)) hb)

theorem fourthNotBinary (sep : SmoothSeparation) : ¬ BinaryValue (after 52969 3) :=
  fun hb => secondEscapes sep (returnSupport hb)

theorem fourthNotPow (sep : SmoothSeparation) (k : ℕ) : after 52969 3 ≠ 2^k :=
  fun h => fourthNotBinary sep ⟨k,h⟩

theorem neitherFourthCase (sep : SmoothSeparation) :
    ¬ FiveCase (after 52969 1) ∧ ¬ BigCase (after 52969 1) := by
  have h := fourthNotBinary sep
  rw [fourthBinaryIff] at h
  exact not_or.mp h

theorem noTopEquation (sep : SmoothSeparation) {a b d u s : ℕ}
    (hn : after 52969 1 = 2^a*3^b*5) : ¬ TopEquation a b d u s :=
  fun he => (neitherFourthCase sep).1 (topEquationIff.mpr ⟨a,b,d,u,s,hn,he⟩)

theorem initialNonbinary (sep : SmoothSeparation) {i : ℕ} (hl : 1 ≤ i) (hu : i ≤ 3) (k : ℕ) :
    after 52969 i ≠ 2^k := by
  interval_cases i
  · exact secondNotPow k
  · exact thirdNotPow k
  · exact fourthNotPow sep k

end Googology.PFR
