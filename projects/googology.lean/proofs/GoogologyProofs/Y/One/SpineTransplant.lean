import GoogologyProofs.Y.One.SpineBase

namespace Googology.Y.One.Spine
open Graft

variable {s : Word} {p : Prime.State} {n d : ℕ} {o : Output}

theorem Tail.transplant (h : Tail s) (len : (1 :: 2 :: s).length = n+1) (l : 1 < n)
    (e : resolve (initial (1 :: 2 :: s)) n d = some o)
    (g : Standard (word p ++ 2 :: s)) :
    instruction (word p ++ 2 :: s) d = some (attach p (emit n d o)) := by
  let k := gap p
  let m := initial (1 :: 2 :: s)
  let t := initial (word p ++ 2 :: s)
  have pos : 0 < n := by omega
  have pk : (word p).length = k+1 := size p
  have len' : (word p ++ 2 :: s).length = k+n+1 := by
    simp only [List.length_append,List.length_cons] at len ⊢
    omega
  have big : 2 < m.value n := h.above l (by omega)
  have big' : 2 < t.value (k+n) := by
    have b := (h.pair p).val n
    rw [Graft.positive _ pos] at b
    exact big.trans_eq b.symm
  have anc := anchored h.legal len
  have low := h.root len big e
  have lt := (correct anc (by omega : 1 < m.value n) e).root
  obtain ⟨q,eq,root,v⟩ := pair_resolve (h.pair p) anc e low lt
  have old := (correct (anchored (One.legal g) len') (by omega : 1 < t.value (k+n)) eq).before
  simp only [instruction,len',Nat.add_sub_cancel]
  change (if t.value (k+n) = 1 then _ else (resolve t (k+n) d).map _) = _
  change resolve t (k+n) d = some q at eq
  rw [ite_eq_right (by omega),eq,Option.map_some]
  apply congrArg some
  change q.root = k+o.root at root
  simp only [emit,root,Nat.add_sub_add_left,attach]
  apply List.ext_getElem
  · simp only [List.length_append,List.length_map,List.length_range,List.length_tail];omega
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  by_cases b : i < (word p).length
  · rw [old i (by omega),List.getElem_append_left b]
    simp only [initial,List.getElem?_append_left b,List.getElem?_eq_getElem b,Option.getD_some]
  rw [List.getElem_append_right (by omega),List.getElem_tail,List.getElem_map,List.getElem_range]
  simp only [List.length_map,List.length_range] at hi
  have u := v (i-(word p).length+1) (by omega)
  rw [Graft.positive _ (by omega),show gap p+(i-(word p).length+1) = i by unfold k at *;omega] at u
  exact u

theorem Tail.synchronize (h : Tail s) (ne : s ≠ []) (d : ℕ) :
    ∃ v : Word, (∀ p : Prime.State, Standard (word p ++ 2 :: s) →
      instruction (word p ++ 2 :: s) d = some (word p ++ 2 :: v)) ∧
      (3 < tip (1 :: 2 :: s) → Tail v) := by
  let n := s.length+1
  have len : (1 :: 2 :: s).length = n+1 := rfl
  have l : 1 < n := by have := List.length_pos_iff.mpr ne;omega
  let m := initial (1 :: 2 :: s)
  have big : 2 < m.value n := h.above l (by omega)
  obtain ⟨o,e,lt⟩ := resolve_ok d (anchored h.legal len) (by omega : 1 < m.value n)
  have old := (correct (anchored h.legal len) (by omega : 1 < m.value n) e).before
  let v := (emit n d o).drop 2
  have out : emit n d o = 1 :: 2 :: v := by
    have first : o.value 0 = 1 := old 0 (by omega)
    have second : o.value 1 = 2 := old 1 l
    have a : (emit n d o)[0]? = some 1 := by
      simp only [emit,List.getElem?_map,List.getElem?_range (by omega : 0 < n+d*(n-o.root)),
        Option.map_some,first]
    have b : (emit n d o)[1]? = some 2 := by
      simp only [emit,List.getElem?_map,List.getElem?_range (by omega : 1 < n+d*(n-o.root)),
        Option.map_some,second]
    unfold v
    generalize emit n d o = y at a b ⊢
    match y with
    | [] | [_] => simp at b
    | u::w::y => simp at a b;rw [a,b];rfl
  refine ⟨v,fun p g => ?_,?_⟩
  · rw [h.transplant len l e g,out];rfl
  intro high a mem
  obtain ⟨i,b,rfl⟩ := List.mem_iff_getElem.mp mem
  have ex : instruction (1 :: 2 :: s) d = some (1 :: 2 :: v) := by
    rw [← out]
    simp only [instruction,len,Nat.add_sub_cancel]
    change (if m.value n = 1 then _ else (resolve m n d).map _) = _
    rw [ite_eq_right (by omega),e];rfl
  have u := h.boundary.output h.legal len l (show 3 < m.value n from high)
    ex (by omega : 1 < i+2) (by simp;omega)
  change 2 < (initial (1 :: 2 :: v)).value (i+2) at u
  simpa only [initial,List.getElem?_cons_succ,List.getElem?_eq_getElem b,Option.getD_some] using u

end Googology.Y.One.Spine
