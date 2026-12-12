import GoogologyProofs.Y.One.GraftLast

namespace Googology.Y.One.Graft
open Prime

variable {x y p : State} {n : ℕ}

theorem commute (l : word x < [1,3]) (e : word y = attach p (word x))
    (len : (word x).length = n+1) (h : 2 < (initial (word x)).value n) (d : ℕ) :
    instruction (word y) d = (instruction (word x) d).map (attach p) := by
  let k := gap p
  let m := initial (word x)
  let t := initial (word y)
  have pos : 0 < n := by
    by_contra! b
    rw [show n = 0 by omega,first] at h;omega
  have sz : (word y).length = k+n+1 := by rw [length e,len,Nat.add_assoc]
  have a : Pair k m t := aligned e (second l (by omega))
  have u : 0 < (m.col n).height := (anchored (legal x.val.property) len).active le_rfl (lt_trans (by decide : 1 < 2) h)
  have o : m.roof n = 1 := roof l n (by omega)
  have b := a.summit n
  have eq := a.val n
  rw [positive k pos] at b eq
  have u' : 0 < (t.col (k+n)).height := by rw [b.2.ht];exact u
  have o' : t.roof (k+n) = 1 := b.1.trans o
  have old := (terminal_correct (d := d) (anchored (legal y.val.property) sz) u' o').before
  have lo := nonzero h (first x) u o
  obtain ⟨root,v⟩ := last a u lo d
  have big : t.value (k+n) ≠ 1 := by rw [eq];exact (show 1 < m.value n from lt_trans (by decide) h).ne'
  simp only [instruction,len,sz,Nat.add_sub_cancel]
  change (if t.value (k+n) = 1 then _ else (resolve t (k+n) d).map _) =
    (if m.value n = 1 then _ else (resolve m n d).map _).map _
  rw [ite_eq_right big,ite_eq_right (by change 2 < m.value n at h;omega),
    resolve,dite_eq_left u',ite_eq_left o',resolve,dite_eq_left u,ite_eq_left o]
  simp only [Option.map_some]
  apply congrArg some
  simp only [emit,root,Nat.add_sub_add_left,attach]
  have pk : (word p).length = k+1 := size p
  apply List.ext_getElem
  · simp only [List.length_append,List.length_map,List.length_range,List.length_tail];omega
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  by_cases b : i < (word p).length
  · rw [old i (by omega),List.getElem_append_left b]
    simp only [initial,e,attach,List.getElem?_append_left b,List.getElem?_eq_getElem b,Option.getD_some]
  rw [List.getElem_append_right (by omega),List.getElem_tail,List.getElem_map,List.getElem_range]
  simp only [List.length_map,List.length_range] at hi
  have q := v (i-(word p).length+1) (by omega)
  rw [positive k (by omega),show k+(i-(word p).length+1) = i by omega] at q
  exact q

theorem end_two {u : State} (s : machine.Step u x) (len : (word x).length = n+1)
    (pos : 0 < n) (h : (initial (word x)).value n = 2) :
    word u = (word x).dropLast := by
  obtain ⟨d,e⟩ := s
  let v : Term := ⟨_,prefix_standard x.val.property (List.dropLast_prefix _)⟩
  have id : word u = copies v.val d :=
    Option.some.inj (e.2.symm.trans (two (legal x.val.property) x.property len h d))
  have le := cap (x := u) (u := v) (d := d) u.val id (single_drop x.property len pos) le_rfl
  have pre : v.val <+: word u := by
    rw [id];cases d with
    | zero => exact List.prefix_rfl
    | succ d => exact ⟨_,rfl⟩
  exact le_antisymm le ((below_iff (x := v) (y := u.val)).mpr (reach_prefix (legal u.val.property) pre))

theorem drop (e : word y = attach p (word x)) (len : (word x).length = n+1) (pos : 0 < n) :
    (word y).dropLast = attach p (word x).dropLast := by
  have ne : (word x).tail ≠ [] := List.length_pos_iff.mp (by rw [List.length_tail,len];omega)
  rw [e,attach,attach,List.dropLast_append_of_ne_nil ne]
  apply congrArg (word p ++ ·)
  apply List.ext_getElem
  · simp
  · intro i _ _
    rw [List.getElem_dropLast,List.getElem_tail,List.getElem_tail,List.getElem_dropLast]

end Googology.Y.One.Graft
