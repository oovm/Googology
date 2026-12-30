module
public import GoogologyProofs.PFR.TopThreeRows
public import GoogologyProofs.PFR.TopSeventeenRows

@[expose] public section

namespace Googology.PFR

/-! ## Reassemble the exact criterion and read off the next output -/

def RefinedFive (n : ℕ) : Prop :=
  ∃ a b d u s : ℕ, n = 2^a*3^b*5 ∧ TopEquation a b d u s ∧
    (ThreeRow a b d u s ∨ SeventeenRow a b d u)

theorem actualTopRows {a b d u s : ℕ} (hn : after 52969 1 = 2^a*3^b*5)
    (he : TopEquation a b d u s) : ThreeRow a b d u s ∨ SeventeenRow a b d u := by
  rcases topTerminal he hn with h|h|h
  · exact .inl (topThreeRows he (.inl h))
  · exact .inl (topThreeRows he (.inr h))
  · exact .inr (topSeventeenRows he h)

theorem fourthRowsIff : BinaryValue (after 52969 3) ↔
    RefinedFive (after 52969 1) ∨ RefinedBig (after 52969 1) := by
  rw [fourthRefinedIff,topEquationIff]
  refine or_congr ⟨?_,?_⟩ Iff.rfl
  · rintro ⟨a,b,d,u,s,hn,he⟩;exact ⟨a,b,d,u,s,hn,he,actualTopRows hn he⟩
  · rintro ⟨a,b,d,u,s,hn,he,_⟩;exact ⟨a,b,d,u,s,hn,he⟩

theorem threeRowFifth {a b d u s : ℕ} (hn : after 52969 1 = 2^a*3^b*5)
    (he : TopEquation a b d u s) (hr : ThreeRow a b d u s) :
    after 52969 3 = 2^(s+1) ∧ after 52969 4 = s+2 ∧
    ((b = 1 ∧ after 52969 4%54 = 44) ∨ (b = 2 ∧ after 52969 4%54 = 10)) := by
  obtain ⟨rfl,hr⟩ := hr
  obtain ⟨_,ha,h⟩ := he
  have hb : b+u+3 = 2^s := by omega
  have h3 : after 52969 2 = 2^(u+b)*3 := by
    rw [afterNext 52969 1,hn,fiveTopAction,ha,Nat.one_mul,← pow_add,Nat.mul_comm 3]
  have h4 : after 52969 3 = 2^(s+1) := by
    rw [afterNext 52969 2,h3,pow_succ]
    have ht := twoThreeAction (u+b) 1;rw [pow_one] at ht;omega
  have h5 : after 52969 4 = s+2 := by rw [afterNext 52969 3,h4,power Nat.prime_two,two];omega
  exact ⟨h4,h5,by omega⟩

theorem topFiveDivisors {n : ℕ} (h : RefinedFive n) : 120 ∣ n ∧ ¬ 25 ∣ n := by
  obtain ⟨a,b,d,u,s,rfl,_,hr⟩ := h
  have hl : 3 ≤ a ∧ 1 ≤ b := by
    unfold ThreeRow SeventeenRow at hr
    have := Nat.mod_le a 20;have := Nat.mod_le a 486;have := Nat.mod_le b 20;omega
  have h8 : 8 ∣ 2^a := pow_dvd_pow 2 hl.1
  have h3 : 3 ∣ 3^b := pow_dvd_pow 3 hl.2
  refine ⟨Nat.mul_dvd_mul (Nat.mul_dvd_mul h8 h3) (dvd_refl 5),?_⟩
  intro h
  have h5 : 5 ∣ 2^a*3^b := (Nat.mul_dvd_mul_iff_right (by decide : 0 < 5)).mp h
  rcases Nat.prime_five.dvd_mul.mp h5 with h|h
  · exact (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h)
  · exact (by decide : ¬ 5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow h)

theorem fifthOutsideSeventeen (h : BinaryValue (after 52969 3)) (hd : ¬ 27 ∣ after 52969 1) :
    after 52969 4%18 = 2 ∨ after 52969 4%18 = 8 ∨ after 52969 4%18 = 10 := by
  rcases fourthRowsIff.mp h with ⟨a,b,d,u,s,hn,he,hr⟩|⟨m,_,_,_,hn,_⟩
  · rcases hr with hr|hr
    · have := (threeRowFifth hn he hr).2.2;omega
    · have hb : 3 ≤ b := by unfold SeventeenRow at hr;have := Nat.mod_le b 20;omega
      apply False.elim;apply hd;rw [hn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 hb) _) _
  · have := fifthOffsets h (by rw [hn];exact dvd_mul_left _ _);omega

end Googology.PFR
