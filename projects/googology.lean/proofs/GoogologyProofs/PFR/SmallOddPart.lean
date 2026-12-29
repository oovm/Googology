module
public import GoogologyProofs.PFR.ThirdParity

@[expose] public section

namespace Googology.PFR

/-! ## The two small exceptional odd parts of the second output -/

theorem oddDivisorCancel {a d v : ℕ} (ha : a%2 = 1) (hd : a ∣ 2^v*d) : a ∣ d := by
  have h := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha)
  exact (h.pow_right v).dvd_of_dvd_mul_left hd

theorem powTwoModNine {v : ℕ} (h : 2^v%9 = 4) : v%6 = 2 := by
  have hm : 2^v%9 = 2^(v%6)%9 := by
    calc
      _ = (2^(v%6)*(2^6)^(v/6))%9 := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (2^6),show 2^6%9 = 1 by decide,one_pow,show 1%9 = 1 by decide,Nat.mul_one,Nat.mod_mod]
  rw [hm] at h
  have ht : ∀ r : Fin 6, 2^r.val%9 = 4 → r.val = 2 := by decide
  exact ht ⟨_,Nat.mod_lt v (by decide : 0 < 6)⟩ h

theorem smallOddPart {v d : ℕ} (hd : d ≤ 9) (ho : d%2 = 1)
    (he : after 52969 1 = 2^v*d) :
    (d = 3 → v%2 = 0) ∧ (d = 9 → v%6 = 2) := by
  have bound (j : ℕ) (hj : 1 ≤ j) (hw : 2^j+1 ∣ after 52969 1) : 2^j+1 ∣ d ∧ j ≤ 3 := by
    have h2 : 2 ∣ 2^j := dvd_pow_self 2 (by omega)
    rw [he] at hw
    have h1 := oddDivisorCancel (by omega) hw
    have h3 := Nat.le_of_dvd (by omega : 0 < d) h1
    refine ⟨h1,?_⟩
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  rcases secondEndCases with hs|⟨j,hj,hw⟩|⟨e,j,u,rfl,hj,_,hh⟩
  · obtain ⟨n,hn,ht⟩ := (thirdFromSignal hs).1
    by_cases hl : 3 ≤ v
    · have h8 : 8 ∣ after 52969 1 := by
        rw [he];exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hl) d
      omega
    · have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : v ≤ 2)) hd
      omega
  · have := (bound j (by omega) hw).2;omega
  · have hv := bound j hj (by rw [hh];exact dvd_mul_right _ _)
    rw [he] at hh
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl
    · constructor
      · intro h;subst d
        by_contra! h'
        have := oddIndexThree (show v%2 = 1 by omega);omega
      · intro h;subst d;omega
    · change 5 ∣ d ∧ _ at hv;omega
    · change 9 ∣ d ∧ _ at hv
      constructor
      · omega
      · intro h;subst d;apply powTwoModNine;omega

end Googology.PFR
