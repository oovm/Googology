module

public import GoogologyProofs.GrahamCube.Geometry
public import Mathlib.Logic.Equiv.Fintype

/-! Selecting an arbitrary face of the cube. -/

@[expose] public section
namespace GoogologyProofs.GrahamCube
variable {k n : Nat} {slot : Fin k → Fin n}

noncomputable def face (slot : Fin k → Fin n) (x : Vertex k) : Vertex n :=
  Function.extend slot x (fun _ => false)

theorem face_box (inj : Function.Injective slot) {x y z w : Vertex k} (h : Box x y z w) :
    Box (face slot x) (face slot y) (face slot z) (face slot w) := by
  have mono : Function.Injective (face slot) := by
    intro u v e
    funext i
    simpa only [face,inj.extend_apply] using congrFun e (slot i)
  refine ⟨fun e => h.1 (mono e),fun e => h.2.1 (mono e),fun i => ?_⟩
  by_cases hi : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := hi
    simpa only [face,inj.extend_apply] using h.2.2 j
  · simp [face,Function.extend_apply' _ _ _ hi,Pattern]

end GoogologyProofs.GrahamCube
