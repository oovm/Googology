module
public import GoogologyProofs.PFR.FiveLift
public import GoogologyProofs.PFR.FourthInverse

@[expose] public section

namespace Googology.PFR

/-! ## Realize an exact, maximal terminal run of seventeens -/

theorem stopDigit {d w u r : ℕ} (hu : 2 ≤ u) (hh : 5^(r+1) ∣ fiveTest d w u) :
    ∃ i : Fin 5, 5^(r+1) ∣ fiveTest d w (u+4*5^r*i.val) ∧
      ¬ 5^(r+2) ∣ fiveTest d w (u+4*5^r*i.val) := by
  obtain ⟨j,_,hj⟩ := uniqueFiveDigit hu hh
  obtain ⟨i,hi⟩ : ∃ i : Fin 5, i ≠ j := by
    by_cases h : j = 0
    · exact ⟨1,by rw [h];decide⟩
    · exact ⟨0,Ne.symm h⟩
  refine ⟨i,?_,fun h => hi (hj i h)⟩
  exact ((fiveTestStep d w u r i.val hu).dvd_iff (pow_dvd_pow 5 (by omega : r+1 ≤ r+2))).mpr
    (dvd_add hh (dvd_mul_right _ _))

theorem exactLiftPair {d w : ℕ} (hd : 0 < d) (r A : ℕ) (hw : 2*A+4*5^(r+1)+10 ≤ w) :
    ∃ a b u : ℕ, A ≤ a ∧ A ≤ b ∧ a+5 = d*2^u ∧ b+u = w ∧
      5^(r+1) ∣ 2^a*3^b+4 ∧ ¬ 5^(r+2) ∣ 2^a*3^b+4 := by
  let v := A+6+((w+1+4-((A+6)%4))%4)
  have hv : v%4 = (w+1)%4 := by unfold v;omega
  have hv' : 2 ≤ v := by unfold v;omega
  obtain ⟨x,hl,hx,h⟩ := fiveLift d w r hv' hv
  obtain ⟨i,hi,hn⟩ := stopDigit (hv'.trans hl) h
  let u := x+4*5^r*i.val
  have hu : A+6 ≤ u ∧ A+u ≤ w := by
    have ht := Nat.mul_le_mul_left (4*5^r) (show i.val ≤ 4 by omega)
    rw [pow_succ] at hw;unfold v at hl hx;unfold u;omega
  have := Nat.le_mul_of_pos_left (2^u) hd
  have := Nat.lt_two_pow_self (n:=u)
  have ha : d*2^u-5+5 = d*2^u := by omega
  have hb : w-u+u = w := by omega
  exact ⟨_,_,u,by omega,by omega,ha,hb,(fiveTestDvd ha hb _).mp hi,
    fun h' => hn ((fiveTestDvd ha hb _).mpr h')⟩

theorem seventeenRun (L z : ℕ) : (finish 17)^[L] z+20 = 5^L*(z+20) := by
  have h := affineBlock (by decide : Nat.Prime 17) (by decide : 17-1 = 2^4) L z
  change 4*((finish 17)^[L] z)+80 = 5^L*(4*z+80) at h
  rw [show 5^L*(4*z+80) = 4*(5^L*(z+20)) by ring] at h;omega

theorem exactSeventeen {n L A : ℕ} (hl : 5^L*(A+20) ≤ n+20)
    (hd : 5^L ∣ n+20) (hn : ¬ 5^(L+1) ∣ n+20) :
    ∃ z : ℕ, A ≤ z ∧ ¬ 5 ∣ z ∧ n = (finish 17)^[L] z ∧
      ∀ y : ℕ, n ≠ (finish 17)^[L+1] y := by
  obtain ⟨x,hx⟩ := hd
  rw [hx] at hl
  have hu : A+20 ≤ x := le_of_mul_le_mul_left hl (Nat.pow_pos (by decide))
  refine ⟨x-20,by omega,?_,?_,?_⟩
  · intro h;apply hn;rw [hx,pow_succ]
    exact Nat.mul_dvd_mul_left _ (by omega)
  · have := seventeenRun L (x-20)
    rw [Nat.sub_add_cancel (by omega : 20 ≤ x)] at this;omega
  · intro y hy;apply hn;rw [hy,seventeenRun];exact dvd_mul_right _ _

end Googology.PFR
