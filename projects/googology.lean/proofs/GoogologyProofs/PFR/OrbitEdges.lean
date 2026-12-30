module
public import GoogologyProofs.PFR.LinkedMaximum

@[expose] public section

namespace Googology.PFR

/-! ## Alternatives for the actual rounds, including the initial and terminal outputs -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def edgeFloor := P (U+49)

theorem edgeFloorSpec : 257 ≤ edgeFloor ∧ graham 1 < edgeFloor ∧
    sixCap edgeFloor = T (longHorizon+6) := by
  rw [show edgeFloor = T longHorizon from Pstep (U+48)]
  have := orbitFloor.1
  exact ⟨(show 257 ≤ T 3 by decide).trans (tm.monotone (by omega)),orbitFloor.2,sixTower _⟩

theorem initialWideEdge (gap : SparseSeparation) :
    WideEdge edgeFloor (after 52969 0) ∨ edgeFloor < (LargeSet edgeFloor (after 52969 0)).card := by
  apply firstEdgeOrMany gap edgeFloorSpec.1
  rw [edgeFloorSpec.2.2];exact tm.monotone (by omega)

theorem initialAlternatives (gap : SparseSeparation) :
    RaisedPrime edgeFloor (after 52969 0) ∨ ManyFermat edgeFloor (after 52969 0) := by
  by_cases hr : RaisedPrime edgeFloor (after 52969 0)
  · exact Or.inl hr
  have hl := lowWithoutRaised hr
  exact Or.inr (lowMany edgeFloorSpec.1 hl ((initialWideEdge gap).resolve_left (noEdgeOfLow edgeFloorSpec.1 hl)))

theorem orbitAlternatives (sep : VariableSeparation) (gap : SparseSeparation) {i : ℕ}
    (hi : 6*i ≤ longHorizon+73) :
    RaisedPrime edgeFloor (after 52969 (i+1)) ∨ ManyFermat edgeFloor (after 52969 (i+1)) ∨
      LinkedMaximum edgeFloor (after 52969 i) (after 52969 (i+1)) := by
  have hb := edgeFloorSpec.1.trans ((capOrder edgeFloor).1.trans (capOrder edgeFloor).2)
  rw [edgeFloorSpec.2.2] at hb
  obtain ⟨p,hp,hd,hu⟩ := orbitPrime sep (i:=i) hb (by omega)
  rw [afterNext]
  apply nextAlternatives sep gap edgeFloorSpec.1 (afterPos i)
  intro hs
  rw [edgeFloorSpec.2.2] at hs
  exact (not_lt.mpr (hs p hp hd)) hu

theorem roundsAlternatives (sep : VariableSeparation) (gap : SparseSeparation) {i : ℕ} (hi : i ≤ 63) :
    RaisedPrime edgeFloor (after 52969 i) ∨ ManyFermat edgeFloor (after 52969 i) ∨
      (0 < i ∧ LinkedMaximum edgeFloor (after 52969 (i-1)) (after 52969 i)) := by
  cases i with
  | zero => exact (initialAlternatives gap).imp_right Or.inl
  | succ i =>
    have := orbitFloor.1
    exact (orbitAlternatives sep gap (i:=i) (by omega)).imp_right
      (Or.imp_right (fun hl => ⟨Nat.succ_pos _,hl⟩))

theorem finalAlternatives (sep : VariableSeparation) (gap : SparseSeparation) :
    RaisedPrime edgeFloor (F 52969) ∨ ManyFermat edgeFloor (F 52969) ∨
      LinkedMaximum edgeFloor (after 52969 62) (F 52969) := by
  have := orbitFloor.1
  exact orbitAlternatives sep gap (i:=62) (by omega)

theorem heightTwoOrFermat (sep : VariableSeparation) (gap : SparseSeparation) {i : ℕ} (hi : i ≤ 63)
    (hh : ¬ Tall 2 (after 52969 i)) :
    ManyFermat edgeFloor (after 52969 i) ∨
      (0 < i ∧ LinkedMaximum edgeFloor (after 52969 (i-1)) (after 52969 i)) := by
  apply (roundsAlternatives sep gap hi).resolve_left
  rintro ⟨p,hp,hd,_,ht⟩
  exact hh ⟨p,hp,hd,ht⟩

end Googology.PFR
