import GoogologyProofs.Y.One.TreePitch

namespace Googology.Y.One.Pitch
open Spine
open Prime (copies copies_succ)

variable {x y : Word} {j l q δ d : ℕ}

/-- The physical address and stride disappear from the returned data. -/
theorem Frame.blocks (h : Frame (initial x) (1+j) l q δ) (ok : Sequence.Legal x)
    (len : x.length = 1+j+l+1) (run : instruction x d = some y) :
    let f := fun i => (initial x).next.value (1+i)
    decode y = (List.range j).map f ++ copies ((List.range l).map (fun i => f (j+i))) d := by
  intro f
  let g := fun i => (initial y).next.value (1+i)
  have old : (List.range j).map g = (List.range j).map f := by
    have pre := unchanged ok (show raw.Step y x from
      ⟨d,List.length_pos_iff.mp (by rw [len];omega),run⟩)
    apply List.map_congr_left
    intro i hi
    have u : 1+i < x.dropLast.length := by
      rw [List.length_dropLast,len];have := List.mem_range.mp hi;omega
    exact (prefix_difference pre u).trans (prefix_difference (List.dropLast_prefix x) u).symm
  have part (b) (bd : b ≤ d) :
      (List.range l).map (fun i => g (j+b*l+i)) = (List.range l).map (fun i => f (j+i)) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    dsimp only [g,f]
    rw [show 1+(j+b*l+i) = 1+(j+i)+b*l by omega]
    exact h.arguments ok len run b bd _ (by omega) (by omega)
  have eq (b) (bd : b ≤ d) : (List.range (j+l+b*l)).map g =
      (List.range j).map f ++ copies ((List.range l).map (fun i => f (j+i))) b := by
    induction b with
    | zero =>
      have a := part 0 bd
      rw [Nat.zero_mul,Nat.add_zero] at a
      rw [Nat.zero_mul,Nat.add_zero,List.range_add,List.map_append,List.map_map,old,copies]
      exact congrArg (_ ++ ·) a
    | succ b ih =>
      have a := part (b+1) bd
      rw [show j+(b+1)*l = j+l+b*l by rw [Nat.succ_mul];omega] at a
      rw [Nat.succ_mul,← Nat.add_assoc,List.range_add,List.map_append,List.map_map,ih (by omega),
        copies_succ,← List.append_assoc]
      exact congrArg (_ ++ ·) a
  rw [decode,(h.translated ok len run).1,show 1+j+l+d*l-1 = j+l+d*l by omega]
  exact eq d le_rfl

/-- When the return address is visible in the difference row, the
physical instruction implements a plain step with the very same index. -/
theorem Frame.project (h : Frame (initial x) (1+j) l q δ) (ok : Sequence.Legal x)
    (len : x.length = 1+j+l+1)
    (seen : ∀ i, 1+j < i → i < 1+j+l →
      (initial x).next.value (1+j) < (initial x).next.value i)
    (run : instruction x d = some y) :
    Plain (decode x) ∧ instruction (decode x) d = some (decode y) := by
  let f := fun i => (initial x).next.value (1+i)
  let p := (List.range j).map f
  let v := (List.range l).map fun i => f (j+i)
  have pos : 0 < f j := (Layer.decreases ((initial x).edge _ 0 h.base)).1
  have last : f (j+l) = f j + 1 := by
    have a := (initial x).split_value (1+j+l) 1 (by rw [h.ht];decide)
    rw [show 1+1 = ((initial x).col (1+j+l)).height from h.ht.symm,(initial x).cap,h.top,h.hi] at a
    dsimp [f]
    rw [← Nat.add_assoc,Nat.add_comm _ 1]
    exact a
  have split : decode x = p ++ v ++ [f j+1] := by
    rw [decode,len,show 1+j+l+1-1 = (j+l)+1 by omega,List.range_succ,List.map_append,
      List.map_singleton,List.range_add,List.map_append,List.map_map,← last]
    rfl
  have out : decode y = p ++ copies v d := h.blocks ok len run
  have z := width h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
  let t := (List.range m).map fun i => f (j+(i+1))
  have block : v = f j :: t := by
    unfold v
    rw [List.range_succ_eq_map,List.map_cons,List.map_map];rfl
  have high : ∀ a ∈ t, f j < a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hi
    exact seen _ (by omega) (by omega)
  rw [split,out,block]
  exact ⟨⟨p,f j,t,pos,high,rfl⟩,plain_output pos high p d⟩

end Googology.Y.One.Pitch
