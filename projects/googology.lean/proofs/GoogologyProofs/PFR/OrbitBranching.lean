module
public import GoogologyProofs.PFR.BranchCapacity
public import GoogologyProofs.PFR.SparseLinear
public import GoogologyProofs.PFR.NonlinearCollision
public import GoogologyProofs.PFR.OrbitComposite

@[expose] public section

namespace Googology.PFR

/-! ## Apply the two sparse alternatives to consecutive actual outputs -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def SparseTransition (B n y : ℕ) : Prop :=
  ∃ f p : ℕ, 1 < f ∧ p.Prime ∧ n = f*p ∧ Supported p n ∧ sixCap (sixCap B) < p ∧
    1 < finish f 1 ∧ y = finish p (finish f 1) ∧
    ((FermatLink B p y ∧ p-1 ≤ finish f 1 * finish f 1) ∨
      (Tall 1 (p-1) ∧ Collision B (finish f 1+(p-1)) y))

theorem orbitBranching (sep : VariableSeparation) (gap : ClosureSeparation) {i : ℕ} (hi : i ≤ 62) :
    edgeFloor < (hitAbove edgeFloor (after 52969 (i+1)) 1).card ∨
      SparseTransition edgeFloor (after 52969 i) (after 52969 (i+1)) := by
  by_cases hr : Rich edgeFloor (after 52969 (i+1))
  · exact Or.inl (richHits (afterPos _) hr 1)
  right
  obtain ⟨f,p,hf,hp,he,hm,hu⟩ := orbitLargeSplit sep (i:=i) (by omega)
  have hf' : 1 < f := by
    by_contra! h
    rw [show f = 1 by omega,Nat.one_mul] at he
    exact (orbitComposite sep (i:=i) (by omega)).2 (he.symm ▸ hp)
  have hc := remainingCounter hf'
  rw [afterNext,topAct hf hp he hm] at hr ⊢
  refine ⟨f,p,hf',hp,he,hm,hu,hc,rfl,?_⟩
  by_cases ht : Tall 1 (p-1)
  · right
    refine ⟨ht,?_⟩
    have hw := (capOrder (sixCap edgeFloor)).1.trans (capOrder (sixCap edgeFloor)).2
    rw [prime hp] at hr ⊢
    exact sparseNonlinear gap edgeFloorSpec.1 (by omega) (by omega) (Nat.sub_pos_of_lt hp.one_lt) ht hr
  · exact Or.inl (sparseLinear gap edgeFloorSpec.1 hp hu ht hc hr)

theorem finalBranching (sep : VariableSeparation) (gap : ClosureSeparation) :
    edgeFloor < (hitAbove edgeFloor (F 52969) 1).card ∨
      SparseTransition edgeFloor (after 52969 62) (F 52969) :=
  orbitBranching sep gap (i:=62) le_rfl

end Googology.PFR
