import GoogologyProofs.GrahamCube.Face
import GoogologyProofs.GrahamCube.Slice
import GoogologyProofs.GrahamCube.Certificate

/-! From the restricted colour orbits to actual monochromatic complete graphs.
The ten coordinates may be selected in any order inside a larger cube. -/

namespace GoogologyProofs.GrahamCube
namespace Slice

/-- Seven-cube criterion: the only data needed are the colours of the orbits.
Any embedding of this box problem may use this result. -/
theorem orbit_plane (f : Nat → Bool) :
    ∃ x y z w b, Valid x y z w ∧ Six (fun u v => f (orbit u v)) x y z w b := by
  by_contra fail
  apply noAvoid (fun k => f k == f 1)
  refine ⟨by simp, ?_⟩
  intro x y z w ok b mono
  have unflip {a : Bool} (e : (a == f 1) = b) : a = (b == f 1) := by
    rw [← e]; cases a <;> cases f 1 <;> rfl
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := mono
  exact fail ⟨x,y,z,w,_,ok,unflip xy,unflip xz,unflip xw,unflip yz,unflip yw,unflip zw⟩

theorem local_ten {c : Coloring 10} (sym : Undirected c) (h : Local c) : HasPlane c := by
  obtain ⟨x,y,z,w,b,ok,xy,xz,xw,yz,yw,zw⟩ := orbit_plane (raw c)
  have box := valid_box ok
  obtain ⟨hx,hy,hz,hw,_⟩ := ok
  have lift {u t : Nat} (hu : u < 128) (ht : t < 128) (e : raw c (orbit u t) = b) :
      c (embed u) (embed t) = b := (factor sym h hu ht).symm.trans e
  exact ⟨_,_,_,_,b,box.distinct,box.coplanar,lift hx hy xy,lift hx hz xz,
    lift hx hw xw,lift hy hz yz,lift hy hw yw,lift hz hw zw⟩

theorem ten {c : Coloring 10} (sym : Undirected c) (h : ThreeSwaps c id) : HasPlane c :=
  local_ten sym (of_swaps h)

end Slice

variable {n : Nat} {slot : Fin 10 → Fin n}

private theorem face_swap (inj : Function.Injective slot) (a b : Fin 10) (x : Vertex 10) :
    face slot (x ∘ Equiv.swap a b) = face slot x ∘ Equiv.swap (slot a) (slot b) := by
  funext i
  by_cases hi : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := hi
    simp only [face,inj.extend_apply,Function.comp_apply,Equiv.swap_apply_def,inj.eq_iff]
    split_ifs <;> rw [inj.extend_apply]
  · rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (fun e => hi ⟨a,e.symm⟩) (fun e => hi ⟨b,e.symm⟩)]
    simp [face,Function.extend_apply' _ _ _ hi]

/-- Henriksson's three-transposition obstruction. The injection selects six
paired and four free coordinates. No symmetry is required on the free ones. -/
theorem three_swaps {c : Coloring n} (sym : Undirected c) (inj : Function.Injective slot)
    (h : ThreeSwaps c slot) : HasPlane c := by
  let d : Coloring 10 := fun x y => c (face slot x) (face slot y)
  have sd : Undirected d := fun _ _ => sym _ _
  have hd : ThreeSwaps d id := by
    intro i x y
    change c (face slot (x ∘ Equiv.swap (left i) (right i)))
      (face slot (y ∘ Equiv.swap (left i) (right i))) = _
    rw [face_swap inj,face_swap inj]
    exact h i _ _
  obtain ⟨x,y,z,w,b,box,m⟩ := (hasPlane_iff_boxes sd).mp (Slice.ten sd hd)
  exact (hasPlane_iff_boxes sym).mpr ⟨_,_,_,_,b,face_box inj box,m⟩

end GoogologyProofs.GrahamCube
