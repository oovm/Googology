import GoogologyProofs.Y.One.RibbonRank

namespace Googology.Y.One.Ribbon
open BM4 Period

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

theorem standard_eight : Standard [1,3,2,5,4,5,8] := by
  have top : Standard [1,3,2,5,4,9] := Cross.child_standard 2
  have down (k) (a : Standard [1,3,2,5,4,k+2]) : Standard [1,3,2,5,4,k+1] :=
    lower_last (w := [1,3,2,5,4]) a
  have start := down 5 (down 6 (down 7 top))
  let m := initial [1,3,2,5,4,6]
  have ht : (m.col 5).height = 2 := by decide +kernel
  have par : (m.col 5).parent 1 = 2 := by decide +kernel
  have roof : m.roof 5 = 1 := by decide +kernel
  let o := terminal m 5 1
  have rt : o.root = 2 := by simp [o,terminal,ht,par]
  have a : Correct m 5 1 o := terminal_correct
    (anchored (w := [1,3,2,5,4,6]) (legal start) rfl) (by omega) roof
  have five : o.value 5 = 5 := by
    have h : o.value 5 + 1 = 6 := a.down (by decide)
    omega
  have six : o.value 6 = 8 := by
    let t := BM4.expand (m.diagram 5) 1
    have h : (cell t 6).height = 2 := by decide +kernel
    have p : (cell t 6).parent 0 = 5 := by decide +kernel
    have q : (cell t 6).parent 1 = 5 := by decide +kernel
    have f : (cell t 5).height = 1 := by decide +kernel
    let g := fun i => m.roof (origin 5 o.root i)
    have high : g 6 = 2 := by unfold g;rw [rt];decide +kernel
    have base : g 5 = 1 := by unfold g;rw [rt];decide +kernel
    have low : integrate t g 5 0 = 5 := five
    change integrate t g 6 0 = 8
    rw [integrate,dite_eq_left (by omega),p,low,show 0+1 = (1 : ℕ) from rfl,integrate,dite_eq_left (by omega),
      q,integrate,dite_eq_right (by omega),integrate,dite_eq_right (by omega),high,base]
  have step : instruction [1,3,2,5,4,6] 1 = some [1,3,2,5,4,5,8,o.value 7] := by
    change (resolve m 5 1).map (emit 5 1) = _
    rw [resolve,dite_eq_left (by omega),ite_eq_left roof,Option.map_some]
    change some (emit 5 1 o) = _
    rw [emit,rt]
    change some [o.value 0,o.value 1,o.value 2,o.value 3,o.value 4,o.value 5,o.value 6,o.value 7] = _
    rw [a.before 0 (by decide),a.before 1 (by decide),a.before 2 (by decide),
      a.before 3 (by decide),a.before 4 (by decide),five,six]
    rfl
  have g : Standard [1,3,2,5,4,5,8,o.value 7] := .next start ⟨1,by decide,step⟩
  exact prefix_standard g ⟨[o.value 7],rfl⟩

theorem standard : Standard [1,3,2,5,4,5,7] :=
  lower_last (w := [1,3,2,5,4,5]) standard_eight

theorem stairs (d : ℕ) : instruction [1,3,2,5,4,5,7] d =
    some ([1,3] ++ block 0 (Flat.stair (d+1))) := by
  let w := [1,3,2,5,4]
  let j := w.length
  let m := initial (w ++ [5,7])
  have len : (w ++ [5,7]).length = j+1+1 := rfl
  have c : Anchored m (j+1) := anchored (legal standard) len
  have five : m.value j = 5 := rfl
  have seven : m.value (j+1) = 7 := rfl
  have base : (m.col j).height = 1 := by decide +kernel
  have cap : m.roof j = 1 := by decide +kernel
  have top : (m.col (j+1)).height = 2 ∧ m.roof (j+1) = 1 ∧
      ∀ i, i < 2 → (m.col (j+1)).parent i = j := by
    refine ⟨by decide +kernel,by decide +kernel,fun i h => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel
  have dest : [1,3] ++ block 0 (Flat.stair (d+1)) =
      w ++ (List.range (d+1)).map (fun i => i+5) := by
    rw [Flat.stair,List.range_succ_eq_map (n := d+1)]
    simp [w,block,Function.comp_def]
  rw [dest]
  change instruction (w ++ [5,7]) d = _
  let o := terminal m (j+1) d
  have root : o.root = j := by simp [o,terminal,top.1,top.2.2 1 (by decide)]
  have correct : Correct m (j+1) d o := terminal_correct c (by rw [top.1];decide) top.2.1
  have atCol (i) (l : i ≤ j+1) : cell (m.diagram (j+1)) i = m.col i := read_tab (by omega)
  have cols := stair_cols (j := j) (s := m.diagram (j+1)) (tab_length _ _)
    (by rw [atCol j (by omega)];exact base) (by rw [atCol _ le_rfl];exact top.1)
    (by rw [atCol _ le_rfl];exact top.2.2) d
  have stair (k) (l : k ≤ d) : o.value (j+k) = k+5 := by
    induction k with
    | zero => exact (correct.before j (by omega)).trans five
    | succ k ih =>
      obtain ⟨height,par⟩ := cols k l
      change integrate (BM4.expand (m.diagram (j+1)) d)
        (fun i => m.roof (origin (j+1) o.root i)) (j+(k+1)) 0 = _
      rw [show j+(k+1) = j+1+k by omega,integrate,dite_eq_left (by constructor <;> omega),
        par,integrate,dite_eq_right (by intro r;omega)]
      have orig : origin (j+1) o.root (j+1+k) = j := by simp [root,origin,Nat.mod_one];omega
      rw [orig,cap]
      change 1 + o.value (j+k) = _
      rw [ih (by omega)];omega
  have ne : (w ++ [5,7])[j+1]?.getD 1 ≠ 1 := seven.trans_ne (by decide)
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right ne]
  change (resolve m (j+1) d).map _ = _
  rw [resolve,dite_eq_left (by rw [top.1];decide),ite_eq_left top.2.1,Option.map_some]
  apply congrArg some
  change emit (j+1) d o = _
  simp only [emit,root,Nat.add_sub_cancel_left,Nat.mul_one]
  apply List.ext_getElem
  · simp [j];omega
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  by_cases h : i < j
  · rw [correct.before i (by omega),List.getElem_append_left h]
    simp [m,initial,List.getElem?_append_left h,List.getElem?_eq_getElem h]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    simp only [List.length_map,List.length_range] at hi
    rw [stair k (by omega)]
    simp [j,List.getElem_append_right (Nat.le_add_right w.length k)]

end Googology.Y.One.Ribbon
