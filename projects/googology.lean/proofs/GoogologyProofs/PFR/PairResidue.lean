module
public import GoogologyProofs.PFR.StablePair

@[expose] public section

namespace Googology.PFR

/-! ## Simultaneous remainders at 257 and 65537 -/

set_option exponentiation.threshold 70000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem enterPair {x z a b c w y : ℕ} (hz : x%lowMod = z) (hw : x ≡ w [MOD pairMod])
    (hp : phase z 16 = (60092,a,b)) (hc : 12115435^(z+6)%pairMod = c)
    (hy : c*(a*w+b+7229470) ≡ y+7229470 [MOD pairMod]) :
    finish 23 x%lowMod = 60092 ∧ finish 23 x ≡ y [MOD pairMod] := by
  obtain ⟨hu,hv⟩ := atTwentyThree x z a b c hz hp hc
  exact ⟨hu,Nat.ModEq.add_right_cancel' 7229470
    (hv.trans (((((hw.mul_left a).add_right b).add_right 7229470).mul_left c).trans hy))⟩

theorem firstPair : U%lowMod = 60092 ∧ U ≡ 1481697 [MOD pairMod] := by
  unfold U
  rw [residueBase]
  exact enterPair (z:=65532) (a:=15934227) (b:=15452137) (c:=7231863) (w:=8220)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem launchPair : orbit 1%lowMod = 60092 ∧ orbit 1 ≡ 6402025 [MOD pairMod] := by
  have h : 2*(U+46)%lowMod = 54740 := by
    have := firstPair.1; unfold lowMod at *; omega
  have ha : 2*(U+46) ≡ 2963486 [MOD pairMod] := (firstPair.2.add_right 46).mul_left 2
  exact enterPair (a:=7311121) (b:=3984557) (c:=10348968) h ha
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem orbitPair : finish 52969 0%lowMod = 60092 ∧ finish 52969 0%pairMod = 14508780 := by
  have he : finish 52969 0 = (finish 23)^[U+45] (orbit 1) := by
    rw [orbitEnd, orbit, orbit, show U+46 = U+45+1 by omega, Function.iterate_add_apply]
  rw [he]
  obtain ⟨hl,hv⟩ := shiftedSteps _ _ _ stableTwentyThree _ (U+45) launchPair.1
  have hp : 14089166^lowMod ≡ 1 [MOD pairMod] := by decide +kernel
  have hu : U ≡ 60092 [MOD lowMod] := firstPair.1
  have hv' := (cycleAt hp (hu.add_right 45)).mul (launchPair.2.add_right 12550927)
  have hr : 14089166^(60092+45)*(6402025+12550927) ≡ 14508780+12550927 [MOD pairMod] := by
    decide +kernel
  have hw := Nat.ModEq.add_right_cancel' 12550927 (hv.trans (hv'.trans hr))
  exact ⟨hl,hw⟩

theorem restPair : rest%257 = 129 ∧ rest%65537 = 55701 := by
  have h1 : finish 52969 0%257 = 102 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 257 ∣ pairMod),orbitPair.2]
  have h2 : finish 52969 0%65537 = 25103 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 65537 ∣ pairMod),orbitPair.2]
  rw [restProduct] at h1 h2
  constructor
  · have h : 204*rest ≡ 204*129 [MOD 257] := h1
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 257 204) h
  · have h : 204*rest ≡ 204*55701 [MOD 65537] := h2
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 65537 204) h

end Googology.PFR
