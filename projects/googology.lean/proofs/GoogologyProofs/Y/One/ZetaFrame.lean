import GoogologyProofs.Y.One.EvenLimit

namespace Googology.Y.One.Zeta
open Nest Tower Ribbon

variable {p v : Word} {k : ℕ}
theorem append_one (k v) : block k (v ++ [1]) = block k v ++ [k+4] := by
  simp [block,show 1+(k+3) = k+4 by omega]

theorem frame (a : Positive v) (ctx : Context k p)
    (hw : Sequence.Legal (p ++ block k (v ++ [1]) ++ [k+6])) :
    Pitch.Frame (initial (p ++ block k (v ++ [1]) ++ [k+6]))
      p.length (block k (v ++ [1])).length (block k v).length 3 := by
  let u := block k v
  let j := p.length
  let q := u.length
  have pv : Positive (v ++ [1]) := append_positive a (by
    intro i l;change i < 1 at l;rw [show i = 0 by omega];decide)
  let m := initial (p ++ block k (v ++ [1]) ++ [k+6])
  have base : (m.col j).height = 1 ∧ m.roof j = 1 := root_shape (Ribbon.rooted k pv) ctx hw
  have val : m.value j = k+2 := root_value (Ribbon.rooted k pv) p _
  have pos : 0 < q := nonempty (Ribbon.rooted k a)
  have len : (block k (v ++ [1])).length = q+1 := by rw [append_one,List.length_append];rfl
  have tall (i) (l : j < i) (h : i < j+(q+1)) : k+4 ≤ m.value i := by
    have b : i < (p ++ block k (v ++ [1])).length := by rw [List.length_append,len];exact h
    simp only [m,initial,List.getElem?_append_left b,List.getElem?_append_right l.le]
    exact Ribbon.tall k pv (i-j) (by omega) (by omega)
  have mid : m.value (j+q) = k+4 := by
    rw [show j+q = (p ++ block k v).length from List.length_append.symm]
    simp [m,append_one,← List.append_assoc,initial]
  have tip : m.value (j+q+1) = k+6 := by
    rw [show j+q+1 = (p ++ block k (v ++ [1])).length by rw [List.length_append,len];unfold j;omega]
    simp [m,initial]
  have link : m.parent (j+q) = some j := by
    obtain ⟨b,e,_,f⟩ := Ribbon.search (m := m) (fun _ => rfl) val tall (j+q) (k+4)
      (by omega) (by omega) le_rfl
    rw [f rfl] at e
    rw [Layer.parent,mid];exact e
  have after : m.parent (j+q+1) = some (j+q) := by
    have e : m.prior (j+q+1) = j+q := rfl
    rw [Layer.parent,Layer.seek,e,dite_eq_left (by omega),tip,mid,ite_eq_left (by omega)]
  have first : m.next.value j = 1 := by
    have t := base.2
    rw [← Layer.cap,base.1] at t;exact t
  have second : m.next.value (j+q) = 2 := by simp only [Layer.next,link,mid,val];omega
  have last : m.next.value (j+q+1) = 2 := by simp only [Layer.next,after,tip,mid];omega
  have upper : m.next.parent (j+q+1) = some j := by
    have e : m.next.prior (j+q+1) = j+q := by simp [Layer.next,after]
    have f : m.next.prior (j+q) = j := by simp [Layer.next,link]
    rw [Layer.parent,Layer.seek,e,dite_eq_left (by omega),second,last,ite_eq_right (by decide),
      Layer.seek,f,dite_eq_left (by omega),first,ite_eq_left (by decide)]
  obtain ⟨ht,par,roof⟩ := Period.tip upper (by omega)
  have col : (m.col (j+q+1)).height = 2 ∧ (m.col (j+q+1)).parent 0 = j+q ∧
      (m.col (j+q+1)).parent 1 = j ∧ m.roof (j+q+1) = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,after];exact ⟨congrArg Nat.succ ht,rfl,par,roof⟩
  change Pitch.Frame m j _ q 3
  rw [len]
  rw [Nat.add_assoc j q 1] at col
  refine ⟨by omega,by rw [base.1];decide,col.1,col.2.1,col.2.2.1,col.2.2.2,by rw [first];omega,?_⟩
  intro i l h
  obtain ⟨b,e,ge,_⟩ := Ribbon.search (m := m) (fun _ => rfl) val tall i _ l h.le (tall i l h)
  unfold Layer.col
  rw [Layer.climb,show m.parent i = some b from e]
  exact ⟨Nat.succ_pos _,ge⟩

end Googology.Y.One.Zeta
