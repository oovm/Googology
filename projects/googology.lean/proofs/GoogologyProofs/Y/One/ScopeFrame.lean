import GoogologyProofs.Y.One.ScopeSpine

namespace Googology.Y.One.Scope
open Nest Ribbon Tower Pitch

variable {v p : Word} {n k : ℕ}

theorem frame (a : Spine n v) (ctx : Context k p)
    (hw : Sequence.Legal (p ++ block k v ++ [k+4+2*n])) :
    ∃ q, Pitch.Frame (initial (p ++ block k v ++ [k+4+2*n]))
      p.length (block k v).length q (2*n+1) := by
  let m := initial (p ++ block k v ++ [k+4+2*n])
  let j := p.length
  let w := (block k v).length
  have r := Ribbon.rooted k a.pos
  have base : (m.col j).height = 1 ∧ m.roof j = 1 := root_shape r ctx hw
  have root : m.next.value j = 1 := by
    have t := base.2
    rw [← Layer.cap,base.1] at t;exact t
  have val : m.value j = k+2 := root_value r p _
  have tip : m.value (j+w) = k+4+2*n := by
    rw [show j+w = (p ++ block k v).length from List.length_append.symm]
    simp [m,initial]
  obtain ⟨q,l,e,b,c⟩ := locate (p := p) (k := k) a [k+4+2*n] rfl root
  change m.value (j+q) = k+2+2*n at b
  have par : m.parent (j+w) = some (j+q) := by rw [Layer.parent,tip];exact e
  obtain ⟨d,g⟩ := upper_hit root par (by omega) (by
    rcases c with rfl | t;exact .inl rfl;exact .inr t)
  have upper : m.next.parent (j+w) = some j := by rw [Layer.parent,d];exact g
  obtain ⟨ht,back,cap⟩ := Period.tip upper (by omega)
  have col : (m.col (j+w)).height = 2 ∧ (m.col (j+w)).parent 0 = j+q ∧
      (m.col (j+w)).parent 1 = j ∧ m.roof (j+w) = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,par];exact ⟨congrArg Nat.succ ht,rfl,back,cap⟩
  refine ⟨q,l,by rw [base.1];decide,col.1,col.2.1,col.2.2.1,col.2.2.2,?_,?_⟩
  · change m.value (j+q)+m.next.value j = m.value j+(2*n+1)
    omega
  have high (i) (l : j < i) (h : i < j+w) : k+4 ≤ m.value i := by
    have u : i < (p ++ block k v).length := by rw [List.length_append];exact h
    simp only [m,initial,List.getElem?_append_left u,List.getElem?_append_right l.le]
    exact tall k a.pos (i-j) (by omega) (by unfold w at h;omega)
  intro i u h
  obtain ⟨z,link,ge,_⟩ := Ribbon.search (m := m) (fun _ => rfl) val high i _ u h.le (high i u h)
  unfold Layer.col
  rw [Layer.climb,show m.parent i = some z from link]
  exact ⟨Nat.succ_pos _,ge⟩

theorem shifted_block (k : ℕ) (v : Word) : up k (block 0 v) = block k v := by
  rw [up,← Ribbon.raised,Nat.zero_add]

theorem runs (a : Spine n v) (k) :
    Runs k (block k (v ++ [2*n+1])) (fun d => chunks (block k v) (2*n+1) d) := by
  intro s p ctx hw d
  have f : block (k+s) (v ++ [2*n+1]) = block (k+s) v ++ [k+s+4+2*n] := by
    rw [Ribbon.join];simp [Ribbon.moved];omega
  rw [up,← Ribbon.raised,f,← List.append_assoc] at hw ⊢
  obtain ⟨q,h⟩ := frame a ctx hw
  rw [Even.shift_chunks,up,← Ribbon.raised]
  exact Pitch.instruction_eq h (by omega) hw d

end Googology.Y.One.Scope
