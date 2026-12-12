import GoogologyProofs.Y.One.FlatRank

namespace Googology.Y.One.Period
open BM4

/-- The pending column has two links to its left neighbour. Each copy
replaces it by a one-link column and moves the pending column right. -/
theorem stair_cols {s : Tape} {j : ℕ} (len : s.length = j+2)
    (base : (cell s j).height = 1) (h : (cell s (j+1)).height = 2) (p : ∀ i, i < 2 → (cell s (j+1)).parent i = j)
    (d : ℕ) : ∀ k, k < d →
      (cell (BM4.expand s d) (j+1+k)).height = 1 ∧
      (cell (BM4.expand s d) (j+1+k)).parent 0 = j+k := by
  induction d generalizing s j with
  | zero => intros;omega
  | succ d ih =>
    have g : grow s = BM4.insert s (j+1) j 1 := by simp [grow,len,h,p 1 (by decide)]
    have l : (grow s).length = j+1+2 := by simp [g,BM4.insert]
    have tip : cell (grow s) (j+1+1) = shift j 1 (cell s (j+1)) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      simp
    have head : cell (grow s) (j+1) = splice 1 (cell s j) (cell s (j+1)) := by
      rw [g]
      unfold BM4.insert
      rw [read_tab (by omega),ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    intro k b
    rw [BM4.expand,Function.iterate_succ_apply]
    cases k with
    | succ k =>
      have v := ih (s := grow s) (j := j+1) l (by rw [head];simp [splice,base]) (by rw [tip];exact h)
        (fun i a => by rw [tip];simp [shift,bump,p i a]) k (by omega)
      rw [show j+1+(k+1) = j+1+1+k by omega,show j+(k+1) = j+1+k by omega]
      exact v
    | zero =>
      have pre : (grow s).dropLast <+: BM4.expand (grow s) d := by
        clear ih b
        induction d with
        | zero => exact List.prefix_rfl
        | succ d step =>
          unfold BM4.expand
          rw [Function.iterate_succ_apply']
          exact step.trans (grow_prefix _)
      have same : cell (BM4.expand (grow s) d) (j+1) = cell (grow s) (j+1) := by
        unfold cell
        rw [List.prefix_iff_getElem?.mp pre _ (by simp [l]),List.getElem_dropLast,List.getElem?_eq_getElem (by omega)]
      change (cell (BM4.expand (grow s) d) (j+1)).height = 1 ∧
        (cell (BM4.expand (grow s) d) (j+1)).parent 0 = j
      rw [same,head]
      simp [splice,base,p 0 (by decide)]

theorem stair_instruction {w : List ℕ} (a : Sequence.Legal (w ++ [2,4])) (d : ℕ) :
    instruction (w ++ [2,4]) d = some (push w (Flat.stair d)) := by
  let j := w.length
  let m := initial (w ++ [2,4])
  have len : (w ++ [2,4]).length = j+1+1 := by simp [j]
  have c : Anchored m (j+1) := anchored a len
  have two : m.value j = 2 := by simp [m,initial,j]
  have four : m.value (j+1) = 4 := by simp [m,initial,j]
  obtain ⟨q,h⟩ := seek_hit c (i := j) (by omega) (by omega) le_rfl
  change m.parent j = some q at h
  have v := Layer.hit h
  have one : m.value q = 1 := by omega
  obtain ⟨base,_,cap⟩ := tip h (by omega)
  have u : m.parent (j+1) = some j := by
    have p : m.prior (j+1) = j := rfl
    rw [Layer.parent,Layer.seek,p,dite_eq_left (by omega),four,two,ite_eq_left (by decide)]
  have b : m.next.value j = 1 := by simp [Layer.next,h,two,one]
  have t : m.next.value (j+1) = 2 := by simp [Layer.next,u,four,two]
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
  have stair (k) (l : k ≤ d) : o.value (j+k) = k+2 := by
    induction k with
    | zero => exact (correct.before j (by omega)).trans two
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
  have ne : (w ++ [2,4])[j+1]?.getD 1 ≠ 1 := four.trans_ne (by decide)
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right ne]
  change (resolve m (j+1) d).map _ = _
  rw [resolve,dite_eq_left (by rw [top.1];decide),ite_eq_left top.2.1,Option.map_some]
  apply congrArg some
  change emit (j+1) d o = _
  simp only [emit,root,Nat.add_sub_cancel_left,Nat.mul_one,push,Flat.stair]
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

end Googology.Y.One.Period
