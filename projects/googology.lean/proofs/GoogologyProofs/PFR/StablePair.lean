module
public import GoogologyProofs.PFR.Affine

@[expose] public section

namespace Googology.PFR

/-! ## Two nested affine tails, with one exceptional outer step -/

set_option exponentiation.threshold 70000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem shiftedSteps (f : ℕ → ℕ) (a b : ℕ)
    (hs : ∀ x, x%lowMod = 60092 → f x%lowMod = 60092 ∧
      f x+b ≡ a*(x+b) [MOD pairMod]) (x k : ℕ) (hx : x%lowMod = 60092) :
    f^[k] x%lowMod = 60092 ∧ f^[k] x+b ≡ a^k*(x+b) [MOD pairMod] := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, one_mul]; exact ⟨hx,.rfl⟩
  | succ k ih =>
    obtain ⟨hu,hv⟩ := hs _ ih.1
    rw [Function.iterate_succ_apply',pow_succ',Nat.mul_assoc]
    exact ⟨hu,hv.trans (ih.2.mul_left a)⟩

theorem stableEleven (x : ℕ) (hx : x%lowMod = 60092) :
    finish 11 x%lowMod = 60092 ∧ finish 11 x+7229470 ≡ 12115435*(x+7229470) [MOD pairMod] := by
  refine ⟨(lowStep hx).trans (by decide +kernel),?_⟩
  have h := affineStep (v:=x) (a:=1) (b:=0) hx (by rw [one_mul,Nat.add_zero])
  have he : 3^(60092+10)%pairMod = 14479222 := by decide +kernel
  dsimp only at h
  rw [he, show 2*14479222*1%pairMod = 12115435 by decide,
    show ((2*0+26)*14479222+(pairMod-6))%pairMod = 5913568 by decide] at h
  rw [Nat.mul_add]
  apply (h.add_right 7229470).trans
  rw [Nat.add_assoc]
  exact (show 5913568+7229470 ≡ 12115435*7229470 [MOD pairMod] by decide).add_left _

theorem atTwentyThree (x z a b c : ℕ) (hz : x%lowMod = z)
    (hp : phase z 16 = (60092,a,b)) (hc : 12115435^(z+6)%pairMod = c) :
    finish 23 x%lowMod = 60092 ∧ finish 23 x+7229470 ≡ c*(a*x+b+7229470) [MOD pairMod] := by
  have h := phaseSpec x z 16 hz
  rw [hp] at h
  have hs := shiftedSteps _ _ _ stableEleven _ (x+6) h.1
  rw [high p23 Nat.prime_eleven (by decide),show x+(23-1) = (x+6)+16 by omega,
    Function.iterate_add_apply]
  refine ⟨hs.1,hs.2.trans (Nat.ModEq.mul ?_ (h.2.add_right 7229470))⟩
  have hr : x ≡ z [MOD lowMod] := hz ▸ (Nat.mod_modEq x lowMod).symm
  have hm : 12115435^lowMod ≡ 1 [MOD pairMod] := by decide +kernel
  exact (cycleAt hm (hr.add_right 6)).trans (hc ▸ (Nat.mod_modEq _ _).symm)

theorem shiftCombine {m a b c k s l x y : ℕ}
    (hv : y+k ≡ c*(a*x+b+k) [MOD m]) (hc : c*a ≡ l [MOD m])
    (hd : c*(b+k)+s ≡ l*s+k [MOD m]) : y+s ≡ l*(x+s) [MOD m] := by
  apply Nat.ModEq.add_right_cancel' k
  rw [Nat.add_right_comm y,Nat.mul_add l,Nat.add_assoc (l*x)]
  apply (hv.add_right s).trans
  rw [Nat.add_assoc (a*x), Nat.mul_add, ← Nat.mul_assoc,Nat.add_assoc]
  exact (hc.mul_right x).add hd

theorem steadyPhase : phase 60092 16 = (60092,13451924,11012887) := by decide +kernel

theorem steadyPower : 12115435^(60092+6)%pairMod = 9042662 := by decide +kernel

theorem stableTwentyThree (x : ℕ) (hx : x%lowMod = 60092) :
    finish 23 x%lowMod = 60092 ∧ finish 23 x+12550927 ≡ 14089166*(x+12550927) [MOD pairMod] := by
  obtain ⟨hu,hv⟩ := atTwentyThree x 60092 13451924 11012887 9042662 hx
    steadyPhase steadyPower
  exact ⟨hu,shiftCombine hv (by decide +kernel) (by decide +kernel)⟩

end Googology.PFR
