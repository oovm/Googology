module
public import GoogologyProofs.PFR.BigBranches

@[expose] public section

namespace Googology.PFR

/-! ## A return to a power of two certifies a strict loss one round earlier -/

theorem returnBound {n c : ℕ} (hn : 0 < n) (hc : 0 < finish n c)
    (hb : BinaryValue (finish (finish n c) 1)) :
    ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 257 := by
  obtain ⟨v,d,he,hs⟩ := binarySource hc hb
  intro r hr hd
  have hn' := hr.one_lt.trans_le (Nat.le_of_dvd hn hd)
  rcases returnTop hn' hs he with h|⟨a,p,_,hp,hm,hl,hp'⟩
  · exact (h _ hr hd).trans (by decide)
  have h257 : p ≤ 257 := by rcases hp' with ⟨h,_⟩|⟨h,_⟩ <;> omega
  rw [hm] at hd
  rcases hr.dvd_mul.mp hd with h|h
  · exact (hl _ hr h).le.trans h257
  · exact (Nat.le_of_dvd hp.pos h).trans h257

theorem returnShort {n c : ℕ} (hn : 0 < n) (hc : 0 < finish n c)
    (hb : BinaryValue (finish (finish n c) 1)) {k : ℕ} (hk : 9 ≤ k) : ¬ Tall k n := by
  cases k with
  | zero => omega
  | succ k =>
    rintro ⟨p,hp,hd,ht⟩
    have h257 := returnBound hn hc hb _ hp hd
    have hm := tallMass (Nat.sub_pos_of_lt hp.one_lt) ht
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)
    omega

theorem binaryEarlyLoss {i : ℕ} (hi : i ≤ 61) (hb : BinaryValue (after 52969 (i+2))) :
    after 52969 (i+1) < graham (i+2) ∧ F 52969 < graham 64 := by
  rw [afterNext,afterNext] at hb
  have hc : 0 < finish (after 52969 i) 1 := (by decide : 0 < 1).trans_le (noDecrease _ _ (afterPos i))
  have hs := localShort i (by omega)
    (returnShort (afterPos i) hc hb (by have := (grahamLarge i).2;omega))
  refine ⟨hs,?_⟩
  have ht := cannotCatch (by omega : i+1 ≤ 62) hs.le
  change after 52969 (62+1) < _
  rw [afterNext];exact missing (afterPos 62) ht

theorem fourthLoss (hb : BinaryValue (after 52969 3)) :
    after 52969 2 < graham 3 ∧ F 52969 < graham 64 :=
  binaryEarlyLoss (i:=1) (by decide) hb

theorem fourthTop (hb : BinaryValue (after 52969 3)) :
    ∃ a p : ℕ, 0 < a ∧ after 52969 1 = a*p ∧ (p = 5 ∨ p = 257) ∧
      (∀ r : ℕ, r.Prime → r ∣ a → r < p) := by
  change BinaryValue (finish (after 52969 2) 1) at hb
  obtain ⟨w,d,he,hs⟩ := binarySource (afterPos 2) hb
  have hy := he
  change finish (after 52969 1) 1 = _ at hy
  rcases returnTop (by have := secondHuge;omega) hs hy with h|⟨a,p,ha,_,hm,hl,hp⟩
  · exact False.elim (noSmallReturn hs he h)
  · exact ⟨a,p,ha,hm,by rcases hp with ⟨h,_⟩|⟨h,_⟩ <;> omega,hl⟩

end Googology.PFR
