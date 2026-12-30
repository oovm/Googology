module

public import GoogologyProofs.GrahamCube.Cells
public import Mathlib.Data.Nat.Find

/-! The least forcing dimension, defined only given evidence of existence. -/

@[expose] public section
namespace GoogologyProofs.GrahamCube.Grid

def Forces (d : Nat) : Prop := ∀ c : Coloring d, Undirected c → HasPlane c

theorem force_budget (lemma6 : NineOne) : Forces (budget (258+1800)) := by
  intro f sym
  obtain ⟨s⟩ := four (l := 258+1800) f
  exact transfer lemma6 sym s

theorem minimum_lt (lemma6 : NineOne) : ∃ d, Forces d ∧ (∀ k, Forces k → d ≤ k) ∧ d < tower 8 := by
  classical
  have ex : ∃ d, Forces d := ⟨_,force_budget lemma6⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h,
    lt_of_le_of_lt (Nat.find_min' ex (force_budget lemma6)) eight_bound⟩

end GoogologyProofs.GrahamCube.Grid
