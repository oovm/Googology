module
public import GoogologyProofs.PFR.PrivateSplit
public import GoogologyProofs.PFR.OrbitBranching

@[expose] public section

namespace Googology.PFR

/-! ## Room for a fixed stratum even before a second arbitrary deletion -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def freeSet (x : Finset ℕ) := Finset.range (forestFloor+1) ∪ x

noncomputable def highLayer (x : Finset ℕ) (i : ℕ) := stratum (survivors (after 52969 0) (freeSet x)) i

def diversityBudget (D : ℕ) := D*D+(D+1)+D

theorem horizonRoom : 4*(graham 1+1) ≤ longHorizon := by
  have h := horizon_large
  have h1 := (doubleExp horizon).trans_le (te _)
  have h2 := (doubleExp (T horizon)).trans_le (te _)
  have h3 : T (T horizon) ≤ longHorizon := by
    unfold horizon longHorizon
    rw [← Pstep,← Pstep];exact pm.monotone (by omega)
  omega

theorem freeBudget {x : Finset ℕ} (hx : x.card ≤ forestFloor) :
    (freeSet x).card ≤ T (longHorizon+4) ∧ diversityBudget forestFloor ≤ T (longHorizon+4) := by
  have h := edgeFloorSpec.1.trans forestFloorSpec.1.le
  have h1 := squareExpBound forestFloor (by omega)
  have h2 := doubleExp forestFloor
  have h3 := doubleExp (E forestFloor)
  have h4 := Finset.card_union_le (Finset.range (forestFloor+1)) x
  rw [Finset.card_range] at h4
  rw [show T (longHorizon+4) = E (E forestFloor) by unfold forestFloor;rw [Tstep,Tstep]]
  unfold freeSet diversityBudget;constructor <;> omega

theorem layerReach {x : Finset ℕ} {i p : ℕ} (hp : p ∈ highLayer x i) :
    p ∈ Reach (after 52969 0) ∧ forestFloor < p ∧ p ∉ x := by
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp (stratumSub _ _ hp)
  rw [freeSet,Finset.mem_union,Finset.mem_range] at hn
  exact ⟨hm,by omega,fun h => hn (.inr h)⟩

theorem secondLayer (gap : ClosureSeparation) (hl : after 52969 1 ≤ graham 2)
    {x : Finset ℕ} (hx : x.card ≤ forestFloor) :
    ∃ i < graham 1+1, Variation (highLayer x i) (diversityBudget forestFloor) := by
  let h := longHorizon+4+4*(graham 1+1)
  have hh : 257 ≤ T h := by
    have hv := edgeFloorSpec.1.trans forestFloorSpec.1.le
    unfold forestFloor at hv;exact hv.trans (tm.monotone (by unfold h;omega))
  have ht : sixCap (T h) ≤ T (2*longHorizon+85) := by
    rw [sixTower];exact tm.monotone (by have := horizonRoom;unfold h;omega)
  have hs := richHits (afterPos 0) (initialRich gap hh ht) 1
  obtain ⟨h1,h2⟩ := freeBudget hx
  rcases deletionAlternative (d:=graham 1+1) (afterPos 0) (by omega : 1 ≤ T h) h1 h2 hs with
    ⟨p,hp⟩ | hv
  · have he : survivors (after 52969 0) (freeSet x) ⊆ Reach (after 52969 0) :=
      fun _ hm => (Finset.mem_sdiff.mp hm).1
    exact (not_lt.mpr hl (oneChainEnough (pathForcesTall (afterPos 0) he hp))).elim
  · exact hv

end Googology.PFR
