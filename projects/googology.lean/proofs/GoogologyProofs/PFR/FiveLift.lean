module
public import GoogologyProofs.PFR.FiveTest

@[expose] public section

namespace Googology.PFR

/-! ## Arbitrary precision at fixed output exponent -/

theorem fiveSeed {d w u : ℕ} (hu : 2 ≤ u) (he : u%4 = (w+1)%4) : 5 ∣ fiveTest d w u := by
  have hm : d*2^u ≡ 0 [MOD 4] :=
    (dvd_mul_of_dvd_right (pow_dvd_pow 2 hu) d : 4 ∣ d*2^u).modEq_zero_nat
  have h2 := periodPowers (by decide : 2^4 ≡ 1 [MOD 5]) hm
  have h3 := periodPowers (by decide : 3^4 ≡ 1 [MOD 5]) (show u ≡ w+1 [MOD 4] from he)
  have ht := (h2.mul_right (3^w)).add (h3.mul_left 128)
  apply (ht.dvd_iff (dvd_refl 5)).mpr
  rw [show 2^0*3^w+128*3^(w+1) = 385*3^w by rw [pow_succ];ring]
  exact dvd_mul_of_dvd_left (by decide) _

theorem fiveLift (d w r : ℕ) {u : ℕ} (hu : 2 ≤ u) (he : u%4 = (w+1)%4) :
    ∃ v : ℕ, u ≤ v ∧ v < u+4*5^r ∧ 5^(r+1) ∣ fiveTest d w v := by
  induction r with
  | zero => exact ⟨u,le_rfl,by omega,fiveSeed hu he⟩
  | succ r ih =>
    obtain ⟨v,hv,hb,hd⟩ := ih
    obtain ⟨i,hi,_⟩ := uniqueFiveDigit (hu.trans hv) hd
    refine ⟨_,by exact hv.trans (Nat.le_add_right _ _),?_,hi⟩
    have ht := Nat.mul_le_mul_left (4*5^r) (show i.val ≤ 4 by omega)
    rw [pow_succ];omega

theorem fiveLiftWindow (d w r A : ℕ) (hw : 2*A+4*5^r+10 ≤ w) :
    ∃ u b : ℕ, A+6 ≤ u ∧ A ≤ b ∧ b+u = w ∧ 5^(r+1) ∣ fiveTest d w u := by
  let v := A+6+((w+1+4-((A+6)%4))%4)
  have hv : v%4 = (w+1)%4 := by unfold v;omega
  obtain ⟨u,hl,hu,h⟩ := fiveLift d w r (show 2 ≤ v by unfold v;omega) hv
  unfold v at hl hu
  exact ⟨u,w-u,by omega,by omega,by omega,h⟩

theorem fiveLiftPair {d w : ℕ} (hd : 0 < d) (r A : ℕ) (hw : 2*A+4*5^r+10 ≤ w) :
    ∃ a b u : ℕ, A ≤ a ∧ A ≤ b ∧ a+5 = d*2^u ∧ b+u = w ∧ 5^(r+1) ∣ 2^a*3^b+4 := by
  obtain ⟨u,b,hu,hb,he,hh⟩ := fiveLiftWindow d w r A hw
  have h := Nat.le_mul_of_pos_left (2^u) hd
  have := Nat.lt_two_pow_self (n:=u)
  have ha : d*2^u-5+5 = d*2^u := by omega
  exact ⟨_,b,u,by omega,hb,ha,he,(fiveTestDvd ha he _).mp hh⟩

end Googology.PFR
