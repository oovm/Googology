module
public import GoogologyProofs.PFR.SupportTransfer

@[expose] public section

namespace Googology.PFR

/-! ## Prime divisors on the actual orbit, not just lower bounds on its values -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem lastEleven : ∃ z : ℕ, T (2*longHorizon+85) ≤ z ∧ finish 52969 0 = finish 11 z := by
  let a := orbit (U+45)
  have ha : 2*longHorizon+64 ≤ a := lowMargin (U+45)
  let z := (finish 11)^[a+21] (2*(a+22))
  refine ⟨z,?_,?_⟩
  · refine (tm.monotone (show 2*longHorizon+85 ≤ a+21 by omega)).trans ?_
    exact le_trans ((exp_m.monotone.iterate _) (show 1 ≤ 2*(a+22) by omega))
      (exp_m.monotone.iterate_le_of_le h11 _ _)
  · rw [orbitEnd,show U+46 = U+45+1 by omega,orbitStep,high p23 Nat.prime_eleven (by decide)]
    exact Function.iterate_succ_apply' (finish 11) (a+21) (2*(a+22))

theorem orbitPrime (sep : VariableSeparation) {i h : ℕ} (hb : 257 ≤ T h)
    (hi : h+6*i+6 ≤ 2*longHorizon+85) :
    ∃ p : ℕ, p.Prime ∧ p ∣ after 52969 i ∧ T h < p := by
  by_contra! hs
  have hv := towerPullback sep i h hb hs
  change Supported (T (h+6*i)) (finish 52969 0) at hv
  obtain ⟨z,hz,he⟩ := lastEleven
  rw [he] at hv
  have hh : Tall 1 (11-1) := ⟨5,Nat.prime_five,by decide,show 1 < 5-1 by decide⟩
  have hu := nonlinearCap sep (hb.trans (tm.monotone (Nat.le_add_right h (6*i)))) Nat.prime_eleven hh hv
  rw [sixTower] at hu
  have := tm.monotone hi
  omega

theorem orbitFloor : 400 ≤ longHorizon ∧ graham 1 < T longHorizon := by
  have h : 400 ≤ longHorizon := by
    have ht : 400 ≤ T 3 := by decide
    have hv := tm.monotone (show 3 ≤ T 3 by omega)
    have hp := pm.monotone (show 3 ≤ U+48 by omega)
    rw [threeP] at hp
    exact ht.trans (hv.trans hp)
  refine ⟨h,?_⟩
  have hh : horizon ≤ longHorizon := pm.monotone (show U+44 ≤ U+48 by omega)
  exact (horizon_large.trans_le hh).trans_le ((show longHorizon ≤ E longHorizon by
    have := doubleExp longHorizon;omega).trans (te _))

theorem horizonPrime (sep : VariableSeparation) {i : ℕ} (hi : 6*i ≤ longHorizon+79) :
    ∃ p : ℕ, p.Prime ∧ p ∣ after 52969 i ∧ P (U+49) < p := by
  have h := orbitFloor.1
  have ht := (show 257 ≤ T 3 by decide).trans (tm.monotone (show 3 ≤ longHorizon by omega))
  rw [show P (U+49) = T longHorizon from Pstep (U+48)]
  exact orbitPrime sep (i:=i) ht (by omega)

theorem allRoundsPrime (sep : VariableSeparation) {i : ℕ} (hi : i ≤ 63) :
    ∃ p : ℕ, p.Prime ∧ p ∣ after 52969 i ∧ P (U+49) < p ∧ graham 1 < p := by
  have := orbitFloor.1
  obtain ⟨p,hp,hd,hl⟩ := horizonPrime sep (i:=i) (by omega)
  refine ⟨p,hp,hd,hl,orbitFloor.2.trans ?_⟩
  rw [show P (U+49) = T longHorizon from Pstep (U+48)] at hl
  exact hl

theorem finalPrime (sep : VariableSeparation) :
    ∃ p : ℕ, p.Prime ∧ p ∣ F 52969 ∧ P (U+49) < p ∧ graham 1 < p :=
  allRoundsPrime sep (i:=63) le_rfl

theorem allRoundsNonbinary (sep : VariableSeparation) {i : ℕ} (hi : i ≤ 63) (k : ℕ) :
    after 52969 i ≠ 2^k := by
  intro he
  obtain ⟨p,hp,hd,_,hl⟩ := allRoundsPrime sep hi
  rw [he] at hd
  have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hd)
  have := (grahamLarge 1).1
  omega

end Googology.PFR
