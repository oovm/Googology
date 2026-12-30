module
public import GoogologyProofs.PFR.ParentDepth
public import GoogologyProofs.PFR.PureFive

@[expose] public section

namespace Googology.PFR

/-! ## The actual first row and its generating prime -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def PureOrigin (a : ℕ) : Prop :=
  ∃ i j t : ℕ, Nat.Prime (2^i*5^j+1) ∧ 2^i*5^j ≤ t ∧ 2^528 < t ∧ t%2 = 0 ∧
    i%16 = 7 ∧ j%2 = 1 ∧ t ≤ a ∧ 2^a*3*5+6 = ((i+1)*t+6)*3^(j*t)

theorem firstRowOrigin {a d u s : ℕ} (hn : after 52969 1 = 2^a*3^1*5)
    (he : TopEquation a 1 d u s) : PureOrigin a := by
  have hf := topEquationIff.mpr ⟨a,1,d,u,s,hn,he⟩
  have hs := returnSupport (fourthBinaryIff.mpr (.inl hf))
  obtain ⟨p,q,e,t,j,m,hp,hq,hl,he',ht,ht2,hpt,hj,hm,hp',hu,hy⟩ := actualParent hs
  have h16 : 16 ≤ t := by omega
  have hk : t ≤ j*t := Nat.le_mul_of_pos_left _ hj
  have hr : 3 ≤ a := by
    have h := actualTopRows hn he
    unfold ThreeRow SeventeenRow at h
    have := Nat.mod_le a 486;have := Nat.mod_le a 20;omega
  rw [hy] at hs
  have hq5 := selectFiveParent he hr hq he' hl (h16.trans hk) hs (hn.symm.trans hy)
  subst q
  have hv : 2^a*3*5 = (finish 5)^[j*t] (finish (m^t) t) := hn.symm.trans hy
  have ha := fiveLengthBound h16 hk hv
  obtain ⟨i,rfl⟩ := fiveParentPure h16 hj hm (by rw [← hp'];exact hpt) hu hv
  have ht' : 2^i*5^j ≤ t := by rw [← hp'];exact hpt
  have hh : 2^a*3*5+6 = ((i+1)*t+6)*3^(j*t) := by
    rw [hv,five,← pow_mul,power Nat.prime_two,two,show t+i*t = (i+1)*t by ring]
  have hip : i+1 ≤ t := Nat.le_trans (Nat.lt_two_pow_self (n:=i))
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 5))).trans ht')
  have hlt : (i+1)*t < 2^a := (Nat.mul_le_mul_right _ hip).trans_lt
    ((squareGap h16).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hpr : Nat.Prime (2^i*5^j+1) := by rw [← hp',Nat.sub_add_cancel hp.one_lt.le];exact hp
  obtain ⟨hj',hi⟩ := pureParentDigits hj (by omega) hlt hh hpr
  exact ⟨i,j,t,hpr,ht',ht,ht2,by omega,hj',ha,hh⟩

theorem fourthOriginIff : BinaryValue (after 52969 3) ↔
    (∃ a b d u s : ℕ, after 52969 1 = 2^a*3^b*5 ∧ TopEquation a b d u s ∧
      (ThreeRow a b d u s ∨ SeventeenRow a b d u) ∧ (b = 1 → PureOrigin a)) ∨
    RefinedBig (after 52969 1) := by
  rw [fourthRowsIff]
  refine or_congr ⟨?_,?_⟩ Iff.rfl
  · rintro ⟨a,b,d,u,s,hn,he,hr⟩
    exact ⟨a,b,d,u,s,hn,he,hr,fun h => by subst b;exact firstRowOrigin hn he⟩
  · rintro ⟨a,b,d,u,s,hn,he,hr,_⟩;exact ⟨a,b,d,u,s,hn,he,hr⟩

end Googology.PFR
