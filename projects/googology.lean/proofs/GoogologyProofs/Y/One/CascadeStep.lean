import GoogologyProofs.Y.One.CascadeShape

namespace Googology.Y.One.Cascade

def branch (k n d : ℕ) :=
  Ray.branch k n ++ (List.range d).map (fun i => entry (k+n) (i+1))

theorem length (k n) : (Ray.branch k n).length = k*2+n+1 := by
  simp [Ray.branch,Ray.front,Nat.add_assoc]

theorem instruction_eq (k n d) :
    instruction (Ray.branch k (n+1)) d = some (branch k n d) := by
  let j := k*2+n
  let m := source k (n+1)
  let o := terminal m (j+1) d
  have l : (Ray.branch k (n+1)).length = j+1+1 := length k (n+1)
  have a : Anchored m (j+1) := anchored (legal (Ray.node k (n+1)).property) l
  have u : Shape m j (k+n) := shape k n
  have live : 0 < (m.col (j+1)).height := by rw [u.ht];omega
  have b : Correct m (j+1) d o := terminal_correct a live u.top
  have ne : (Ray.branch k (n+1))[j+1]?.getD 1 ≠ 1 := by
    change m.value (j+1) ≠ 1
    intro f
    have g := Layer.stop f.le
    unfold Layer.col at live
    rw [Layer.climb,g] at live
    exact Nat.lt_irrefl 0 live
  simp only [instruction,l,Nat.add_sub_cancel,ite_eq_right ne]
  change (resolve m (j+1) d).map (emit (j+1) d) = _
  rw [resolve,dite_eq_left live,ite_eq_left u.top,Option.map_some]
  apply congrArg some
  change emit (j+1) d o = _
  rw [emit,show o.root = j from root u d,Nat.add_sub_cancel_left,Nat.mul_one,
    List.range_add,List.map_append,List.map_map,branch]
  congr 1
  · apply List.ext_getElem
    · rw [List.length_map,List.length_range,length]
    intro i _ h
    have t : i < j+1 := by rw [length] at h;exact h
    rw [List.getElem_map,List.getElem_range,b.before _ t]
    simp [m,source,initial,Ray.next k n,List.getElem?_append_left h,List.getElem?_eq_getElem h]
  · apply List.map_congr_left
    intro i l
    rw [List.mem_range] at l
    change o.value (j+1+i) = _
    rw [show j+1+i = j+(i+1) by omega]
    exact values u d (i+1) l

theorem next (k n d) : branch k n (d+1) = branch k n d ++ [entry (k+n) (d+1)] := by
  simp [branch,List.range_succ]

theorem quadratic (d) : instruction [1,3,2,5,4,8] d =
    some ([1,3,2,5,4] ++ (List.range d).map (fun i => ((i+3)*(i+4))/2 + 1)) := by
  change instruction (Ray.branch 2 (0+1)) d = _
  rw [instruction_eq,branch]
  apply congrArg some
  apply congrArg (Ray.branch 2 0 ++ ·)
  apply List.map_congr_left
  intro i _
  have h := height_two (i+1)
  change entry 2 (i+1) = _
  rw [show i+1+2 = i+3 by omega,show i+1+3 = i+4 by omega] at h
  omega

end Googology.Y.One.Cascade
