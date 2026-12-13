import GoogologyProofs.Y.One.Tower

namespace Googology.Y.One.Tower
open Batch Prime Graft

variable {u w v p : List ℕ} {k n : ℕ}

theorem nonempty (r : Rooted v k) : 0 < v.length :=
  List.length_pos_iff.mpr (by intro e;have := r.2.1;simp [e] at this)

theorem root_value (r : Rooted v k) (p u : List ℕ) :
    (initial (p ++ v ++ u)).value p.length = k := by
  have h := nonempty r
  simp only [initial,List.getElem?_append_left (show p.length < (p ++ v).length by simp [h])]
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,← List.head?_eq_getElem?,r.2.1];rfl

theorem find_root (r : Rooted v k) (p u : List ℕ) :
    (initial (p ++ v ++ u)).seek (p ++ v).length (k+1) = some p.length := by
  let m := initial (p ++ v ++ u)
  have go (i) (l : i < v.length) : m.seek (p.length+i+1) (k+1) = some p.length := by
    have prior : m.prior (p.length+i+1) = p.length+i := rfl
    rw [Layer.seek,prior,dite_eq_left (by omega)]
    induction i with
    | zero => rw [Nat.add_zero,show m.value p.length = k from root_value r p u,ite_eq_left ⟨r.1,by omega⟩]
    | succ i ih =>
      have gt : k < m.value (p.length+(i+1)) := by
        have f : p.length+(i+1) < (p ++ v).length := by simp [l]
        simp only [m,initial,List.getElem?_append_left f,List.getElem?_append_right (Nat.le_add_right p.length (i+1)),
          Nat.add_sub_cancel_left]
        exact r.2.2 _ (by omega) l
      rw [ite_eq_right (by omega)]
      have e : m.prior (p.length+i+1) = p.length+i := rfl
      rw [show p.length+(i+1) = p.length+i+1 by omega,Layer.seek,e,dite_eq_left (by omega)]
      exact ih (by omega) rfl
  have b := nonempty r
  rw [show (p ++ v).length = p.length+(v.length-1)+1 by rw [List.length_append];omega]
  exact go _ (by omega)

theorem root_shape (r : Rooted v (n+2)) (a : Context n p)
    (hw : Sequence.Legal (p ++ v ++ u)) :
    let m := initial (p ++ v ++ u)
    (m.col p.length).height = 1 ∧ m.roof p.length = 1 := by
  let m := initial (p ++ v ++ u)
  have f : m.value p.length = n+2 := root_value r p u
  have link : ∃ i, m.parent p.length = some i ∧ m.value i = n+1 := by
    rw [Layer.parent,f]
    cases n with
    | zero =>
      have l := nonempty r
      have b : Anchored m ((p ++ v ++ u).length-1) := anchored hw (by simp;omega)
      obtain ⟨i,e⟩ := seek_hit b (i := p.length) (z := 2) (by simp;omega) (by decide) f.ge
      have := Layer.seek_spec e
      exact ⟨i,e,by omega⟩
    | succ n =>
      obtain ⟨q,t,rfl,b⟩ := a
      refine ⟨q.length,?_,?_⟩
      · simpa only [m,List.append_assoc] using find_root b q (v ++ u)
      · simpa only [m,List.append_assoc] using root_value b q (v ++ u)
  obtain ⟨i,e,g⟩ := link
  have h := Period.tip e (by omega)
  exact ⟨h.1,h.2.2⟩

end Googology.Y.One.Tower
