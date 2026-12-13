import GoogologyProofs.Y.One.RayFill

namespace Googology.Y.One.Ray

def front (k : ℕ) := (List.range (k*2)).map Cross.digit
def branch (k d : ℕ) := front k ++ (List.range (d+1)).map (fun i => 2^(k+i))

theorem split (k : ℕ) : Cross.branch k = front k ++ [2^k,2^(k+1)+1] := by
  unfold Cross.branch front
  rw [show 2+k*2 = k*2+1+1 by omega,List.range_succ,List.range_succ]
  simp [Cross.digit,show (k*2+1)/2 = k by omega]

theorem len (k) : (Cross.branch k).length = k*2+1+1 := by
  simp [Cross.branch];omega

theorem big (k) : 2 < (layer k).value (k*2+1) := by
  rw [(digits (le_refl k)).2,Nat.pow_succ]
  have z : 0 < 2^k := Nat.pow_pos (by decide)
  omega

theorem instruction_eq (k d) : instruction (Cross.branch k) d = some (branch k d) := by
  have a : Anchored (layer k) (k*2+1) := anchored (legal (Cross.child_standard k)) (len k)
  obtain ⟨o,run,root,read⟩ := values (shape k) a d
  have t := correct a (lt_trans (by decide : 1 < 2) (big k)) run
  have ne : (Cross.branch k)[k*2+1]?.getD 1 ≠ 1 := (lt_trans (by decide : 1 < 2) (big k)).ne'
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right ne]
  change (resolve (layer k) (k*2+1) d).map _ = _
  rw [run,Option.map_some]
  apply congrArg some
  simp only [emit,root,Nat.add_sub_cancel_left,Nat.mul_one,branch]
  have sz : (front k).length = k*2 := by simp [front]
  apply List.ext_getElem
  · simp [sz];omega
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  rcases lt_or_ge i (k*2) with l | l
  · have b : i < (front k).length := by omega
    rw [t.before _ (by omega),List.getElem_append_left b]
    simp [layer,initial,split k,List.getElem?_append_left b,List.getElem?_eq_getElem b]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [List.length_map,List.length_range] at hi
  rw [read i (by omega),List.getElem_append_right (by omega),List.getElem_map,List.getElem_range]
  simp [sz]

theorem next (k d) : branch k (d+1) = branch k d ++ [2^(k+(d+1))] := by
  simp [branch,List.range_succ (n := d+1)]

theorem next_front (k) : front (k+1) = Cross.branch k := by
  unfold front Cross.branch
  rw [show (k+1)*2 = 2+k*2 by omega]

theorem zero (k) : branch (k+1) 0 = Cross.branch k ++ [2^(k+1)] := by
  rw [branch,next_front];rfl

theorem first_pending (d) : instruction [1,3,2,5,4,9] d =
    some ([1,3,2,5] ++ (List.range (d+1)).map (fun i => 2^(2+i))) :=
  instruction_eq 2 d

end Googology.Y.One.Ray
