import GoogologyProofs.Y.One.ShiftCopy

namespace Googology.Y.One.ShiftRows
open BM4 Offset Period

variable {s t : Tape} {k n : ℕ}

theorem fill {f : ℕ → ℕ} {g} (m : Marked s g) (hk : 0 < k)
    (a : Paired (Wrapped k) k s t s.length) (one : integrate t f 0 0 = 1)
    (cap : ∀ j, j < s.length → f (k+j) = 1) {i : ℕ} (h : i < s.length) (r : ℕ) :
    integrate t f (k+i) r = Zero.read s i r + (if r = 0 then 1 else 0) := by
  have b := a _ h
  by_cases z : (cell s i).height = 0
  · rw [Wrapped,ite_eq_left z] at b
    rw [Zero.past (by omega),integrate,b.1]
    cases r with
    | zero =>
      rw [b.2,dite_eq_left (by omega),one,integrate,dite_eq_right (by rw [b.1];omega),cap _ h]
      rfl
    | succ r => rw [dite_eq_right (by omega),cap _ h];simp
  · have u := (wrapLaw hk).active b (by omega)
    by_cases lt : r < (cell s i).height
    · have l := (m.back i h r lt).1
      rw [integrate,u.ht,u.par _ lt,dite_eq_left (by omega),Zero.active m h lt,
        fill m hk a one cap h (r+1),fill m hk a one cap (l.trans h) r]
      simp [Nat.add_assoc]
    · rw [integrate,dite_eq_right (by rw [u.ht];omega),cap _ h,Zero.past (by omega),
        ite_eq_right (by omega),Nat.add_zero]
termination_by (i, (cell s i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem instruction_eq (p : Prime.State) (c : Chart s) (len : s.length = n+1)
    (live : 0 < (cell s n).height) (d : ℕ) :
    instruction (push (head p) (Zero.word s)) d =
      some (push (head p) (Zero.word (BM4.expand s d))) := by
  let k := off p
  let m := dst p s
  let r := (cell s n).height-1
  let j := (cell s n).parent r
  have z : (cell s n).height = r+1 := by omega
  have l : j < n := (c.marked.choose_spec.back _ (by omega) r (by omega)).1
  have sz : (push (head p) (Zero.word s)).length = k+n+1 := by simp [push,len,k,off,Nat.add_assoc]
  have h : n < s.length := by omega
  have high : m.value (k+n) ≠ 1 := by
    rw [at_dst p h]
    have := Zero.positive s n 0
    omega
  obtain ⟨roof,b⟩ := moved p c h live
  have ht : (m.col (k+n)).height = r+1 := b.ht.trans z
  have par : (m.col (k+n)).parent r = k+j := b.par r (by omega)
  have root : (terminal m (k+n) d).root = k+j := by simp [terminal,ht,par]
  have anc : Anchored m (k+n) := by
    refine ⟨?_,?_⟩
    · intro i hi
      by_cases lo : i < k
      · simp only [m,initial,push,List.getElem?_append_left lo,
          List.getElem?_eq_getElem lo,Option.getD_some]
        exact (legal p.val.property).1 _ (List.getElem_mem _)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lo)
      rw [at_dst p (by omega : i < s.length)]
      omega
    · intro i _ u
      have f : m.value 0 = 1 := first p s
      change i-1 < i
      cases i <;> omega
  have old := (terminal_correct (d := d) anc (by omega) roof).before
  let t := BM4.expand (m.diagram (k+n)) d
  let f := fun i => m.roof (origin (k+n) (k+j) i)
  have out (i) : (terminal m (k+n) d).value i = integrate t f i 0 := by
    simp only [terminal,ht,Nat.add_sub_cancel,par];rfl
  have hk : 0 < k := pos p
  have one : integrate t f 0 0 = 1 := by rw [← out,old _ (by omega)];exact first p s
  have top (i) (_ : i < (BM4.expand s d).length) : f (k+i) = 1 := by
    unfold f
    rw [Offset.source]
    exact (wrapped p c (by have := origin_lt l i;omega : origin n j i < s.length)).1
  have a : Paired (Wrapped k) k s (m.diagram (k+n)) (n+1) := by
    intro i hi
    unfold Layer.diagram
    rw [read_tab (by omega)]
    exact (wrapped p c (by omega : i < s.length)).2
  have size := copy_length len z (j := j) rfl l d
  have copy : Paired (Wrapped k) k (BM4.expand s d) t (BM4.expand s d).length := by
    rw [size]
    exact (wrapLaw hk).expanded a len (tab_length _ _) z rfl l d
  have mk := (c.expand (List.length_pos_iff.mp (by omega)) d).marked.choose_spec
  simp only [instruction,sz,Nat.add_sub_cancel]
  change (if m.value (k+n) = 1 then _ else (resolve m (k+n) d).map _) = _
  rw [ite_eq_right high,resolve,dite_eq_left (by omega),ite_eq_left roof,Option.map_some]
  apply congrArg some
  rw [emit,root]
  apply List.ext_getElem
  · simp [push,size,Nat.add_sub_add_left,k,off,Nat.add_assoc]
  intro i hi hi'
  rw [List.getElem_map,List.getElem_range]
  by_cases lo : i < k
  · rw [old _ (by omega)]
    simp only [m,initial,push,List.getElem?_append_left lo,
      List.getElem?_eq_getElem lo,Option.getD_some,List.getElem_append_left lo]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lo)
  have hi : i < (BM4.expand s d).length := by
    simp only [push,List.length_append,List.length_map,Zero.word_length] at hi'
    change k+i < k+_ at hi'
    omega
  rw [out,fill mk hk copy one top hi]
  simp [push,List.getElem_append_right (Nat.le_add_right k i),show (head p).length = k from rfl,
    Zero.word_get]

end Googology.Y.One.ShiftRows
