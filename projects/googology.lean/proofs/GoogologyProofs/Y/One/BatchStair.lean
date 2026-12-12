import GoogologyProofs.Y.One.BatchAction

namespace Googology.Y.One.Batch
open BM4 Period

theorem stairs {p : List ℕ} (a : Sequence.Legal (p ++ [2,5,3,5])) (d : ℕ) :
    instruction (p ++ [2,5,3,5]) d = some (p ++ tile (Flat.stair d)) := by
  let w := p ++ [2,5]
  let j := w.length
  let m := initial (w ++ [3,5])
  have len : (w ++ [3,5]).length = j+1+1 := by simp [j]
  have hw : Sequence.Legal (w ++ [3,5]) := by simpa [w] using a
  have c : Anchored m (j+1) := anchored hw len
  have three : m.value j = 3 := by simp [m,initial,j]
  have five : m.value (j+1) = 5 := by simp [m,initial,j]
  let q := p.length
  have two : m.value q = 2 := by simp [m,w,initial,q]
  have mid : m.value (q+1) = 5 := by simp [m,w,initial,q]
  have h : m.parent j = some q := by
    have f : m.prior j = q+1 := by change j-1 = q+1;simp [j,w,q]
    have v : m.prior (q+1) = q := rfl
    have eq : j = q+2 := by simp [j,w,q]
    rw [Layer.parent,Layer.seek,f,dite_eq_left (by omega),mid,three,ite_eq_right (by decide),
      Layer.seek,v,dite_eq_left (by omega),two,ite_eq_left (by decide)]
  obtain ⟨base,_,cap⟩ := tip h (by omega)
  have goal : p ++ tile (Flat.stair d) = w ++ ((Flat.stair d).map Nat.succ).map Nat.succ := by
    simp [w,tile]
  rw [goal,show p ++ [2,5,3,5] = w ++ [3,5] by simp [w]]
  have u : m.parent (j+1) = some j := by
    have p : m.prior (j+1) = j := rfl
    rw [Layer.parent,Layer.seek,p,dite_eq_left (by omega),five,three,ite_eq_left (by decide)]
  have b : m.next.value j = 1 := by simp [Layer.next,h,three,two]
  have t : m.next.value (j+1) = 2 := by simp [Layer.next,u,five,three]
  have edge : m.next.parent (j+1) = some j := by
    have p : m.next.prior (j+1) = j := by simp [Layer.next,u]
    rw [Layer.parent,Layer.seek,p,dite_eq_left (by omega),t,b,ite_eq_left (by decide)]
  have f : m.next.next.value (j+1) = 1 := by
    change (match m.next.parent (j+1) with
      | none => 0 | some i => m.next.value (j+1) - m.next.value i) = 1
    rw [edge];simp [t,b]
  have top : (m.col (j+1)).height = 2 ∧ m.roof (j+1) = 1 ∧
      ∀ i, i < 2 → (m.col (j+1)).parent i = j := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,u]
    simp only
    rw [Layer.climb,edge]
    simp only
    rw [Layer.climb,Layer.stop f.le]
    exact ⟨rfl,f,fun i l => by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl⟩
  let o := terminal m (j+1) d
  have root : o.root = j := by simp [o,terminal,top.1,top.2.2 1 (by decide)]
  have correct : Correct m (j+1) d o := terminal_correct c (by rw [top.1];decide) top.2.1
  have atCol (i) (l : i ≤ j+1) : cell (m.diagram (j+1)) i = m.col i := read_tab (by omega)
  have cols := stair_cols (j := j) (s := m.diagram (j+1)) (tab_length _ _)
    (by rw [atCol j (by omega)];exact base) (by rw [atCol _ le_rfl];exact top.1)
    (by rw [atCol _ le_rfl];exact top.2.2) d
  have stair (k) (l : k ≤ d) : o.value (j+k) = k+3 := by
    induction k with
    | zero => exact (correct.before j (by omega)).trans three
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
  have ne : (w ++ [3,5])[j+1]?.getD 1 ≠ 1 := five.trans_ne (by decide)
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right ne]
  change (resolve m (j+1) d).map _ = _
  rw [resolve,dite_eq_left (by rw [top.1];decide),ite_eq_left top.2.1,Option.map_some]
  apply congrArg some
  change emit (j+1) d o = _
  simp only [emit,root,Nat.add_sub_cancel_left,Nat.mul_one,Flat.stair]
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


end Googology.Y.One.Batch
