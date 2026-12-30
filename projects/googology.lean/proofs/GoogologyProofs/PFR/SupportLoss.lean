module
public import GoogologyProofs.PFR.FivePrefix

@[expose] public section

namespace Googology.PFR

/-! ## The last block gives an independent test for the fourth output -/

theorem supportLoss (hs : SmallSupport (after 52969 1)) :
    after 52969 2 < graham 3 ∧ F 52969 < graham 64 := by
  have cut : ∀ k : ℕ, 9 ≤ k → ¬ Tall k (after 52969 1) := by
    rintro (_|k) hk
    · omega
    rintro ⟨p,hp,hd,ht⟩
    have := hs _ hp hd
    have := tallMass (Nat.sub_pos_of_lt hp.one_lt) ht
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)
    omega
  have h := localShort 1 (by decide) (cut _ (by have := (grahamLarge 1).2;omega))
  refine ⟨h,?_⟩
  have ht := cannotCatch (by omega : 1+1 ≤ 62) h.le
  change after 52969 (62+1) < _
  rw [afterNext];exact missing (afterPos 62) ht

theorem notBinaryFromLarge {p : ℕ} (hp : p.Prime) (hd : p ∣ after 52969 1) (hl : 257 < p) :
    ¬ BinaryValue (after 52969 3) := fun h => (not_lt.mpr (returnSupport h _ hp hd)) hl

theorem filterEscape (hf : ¬ EndFilter (after 52969 1)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ after 52969 1 ∧ 257 < p := by
  by_contra! hs;exact hf (returnFilter hs)

theorem escapeFromTail {x b p q e k z a d : ℕ} (ht : TerminalData x b p q e k z a d)
    (hu : 1 < b ∨ 16 < e) : ∃ r : ℕ, r.Prime ∧ r ∣ after 52969 1 ∧ 257 < r := by
  by_contra! hs
  obtain ⟨_,hb,hr,hl,_,_,_,_,_,hq,hq',_,he,hk,_,hy,_,hn,_⟩ := ht
  rw [hn] at hs
  have h1 := emptyLinearEnd hb (by rw [hr];exact dvd_mul_left _ _) hl hs
  rw [h1,finish.eq_1 1,dite_eq_right (by decide),hy] at hs
  have := smallBlockIndex hq hq' he (by omega : 1 ≤ k) hs;omega

theorem winnerNeedsLarge (h : graham 64 < F 52969) :
    ∃ r : ℕ, r.Prime ∧ r ∣ after 52969 1 ∧ 257 < r := by
  by_contra! hs;exact (not_lt.mpr (supportLoss hs).2.le) h

end Googology.PFR
