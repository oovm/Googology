module
public import GoogologyProofs.PFR.FirstRowOrigin
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Googology.PFR

/-! ## Separate the external three-log estimate from the elementary reduction -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-- The integer consequence of Matveev's Corollary 2.3 used in the paper.
This is an explicit hypothesis, not an axiom or a formalization of Matveev's theorem. -/
def ThreeLogEstimate : Prop :=
  ∀ a k x : ℕ, 16 ≤ a → 0 < k → k ≤ a*a → 15 < x → x ≤ a*a+6 →
    2^a*3*5+6 = x*3^k → a < 2^44*(Nat.log 2 a+1)^2

theorem bitSquareGap {r : ℕ} (hr : 528 ≤ r) : 2^44*(r+1)^2 < 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have h : (r+1+1)^2 ≤ (r+1)^2*2 := by
      have ht := Nat.mul_le_mul_left r (show 2 ≤ r by omega)
      rw [show (r+1+1)^2 = r*r+4*r+4 by ring,show (r+1)^2 = r*r+2*r+1 by ring]
      omega
    rw [pow_succ 2 r]
    exact (Nat.mul_le_mul_left (2^44) h).trans_lt (by rw [← Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_right ih (by decide))

theorem excludePureOrigin (h : ThreeLogEstimate) {a : ℕ} (ho : PureOrigin a) : False := by
  obtain ⟨i,j,t,_,ht,hl,_,_,hj,ha,he⟩ := ho
  have hi : i+1 ≤ t := Nat.le_trans (Nat.lt_two_pow_self (n:=i))
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 5))).trans ht)
  have hjt : j ≤ t := (show j < 5^j from Nat.lt_pow_self (by decide)).le.trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)).trans ht)
  have hx : t ≤ (i+1)*t := Nat.le_mul_of_pos_left t (by omega)
  have hu := h a (j*t) ((i+1)*t+6) (by omega) (Nat.mul_pos (by omega) (by omega))
    (Nat.mul_le_mul (hjt.trans ha) ha) (by omega) (Nat.add_le_add_right (Nat.mul_le_mul (hi.trans ha) ha) _) he
  have hr := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^528 ≤ a by omega)
  exact (not_lt.mpr ((bitSquareGap hr).le.trans (Nat.pow_log_le_self 2 (by omega : a ≠ 0)))) hu

theorem fourthThreeRowsIff (h : ThreeLogEstimate) : BinaryValue (after 52969 3) ↔
    (∃ a b d u s : ℕ, after 52969 1 = 2^a*3^b*5 ∧ TopEquation a b d u s ∧
      (ThreeRow a b d u s ∨ SeventeenRow a b d u) ∧ b ≠ 1) ∨ RefinedBig (after 52969 1) := by
  rw [fourthOriginIff]
  refine or_congr ⟨?_,?_⟩ Iff.rfl
  · rintro ⟨a,b,d,u,s,hn,he,hr,hf⟩
    exact ⟨a,b,d,u,s,hn,he,hr,fun hb => excludePureOrigin h (hf hb)⟩
  · rintro ⟨a,b,d,u,s,hn,he,hr,hb⟩
    exact ⟨a,b,d,u,s,hn,he,hr,fun h' => False.elim (hb h')⟩

theorem survivingFive (h : ThreeLogEstimate) {a b d u s : ℕ}
    (hn : after 52969 1 = 2^a*3^b*5) (he : TopEquation a b d u s) :
    (b = 2 ∧ after 52969 4%54 = 10) ∨ SeventeenRow a b d u := by
  rcases actualTopRows hn he with hr|hr
  · rcases (threeRowFifth hn he hr).2.2 with ⟨rfl,_⟩|hv
    · exact False.elim (excludePureOrigin h (firstRowOrigin hn he))
    · exact Or.inl hv
  · exact Or.inr hr

theorem fifthTwoOffsets (h : ThreeLogEstimate) (hb : BinaryValue (after 52969 3))
    (hd : ¬ 27 ∣ after 52969 1) : after 52969 4%18 = 2 ∨ after 52969 4%18 = 10 := by
  rcases (fourthThreeRowsIff h).mp hb with ⟨a,b,d,u,s,hn,he,_⟩|⟨m,_,_,_,hn,_⟩
  · rcases survivingFive h hn he with ⟨_,hv⟩|hv
    · omega
    · have ht : 3 ≤ b := by unfold SeventeenRow at hv;have := Nat.mod_le b 20;omega
      apply False.elim;apply hd;rw [hn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 ht) _) _
  · exact fifthOffsets hb (by rw [hn];exact dvd_mul_left _ _)

end Googology.PFR
