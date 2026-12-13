import GoogologyProofs.Y.One.SpineLiftCompare

namespace Googology.Y.One.Spine
open Prime (copies)

variable {x : ℕ → Word} {i r : ℕ → ℕ} {p s w u : Word} {n l k j q d row y h : ℕ}

/-- With marker three the search budget already pins the root at zero.
A direct row-one search cannot use it, since its first difference vanishes. -/
theorem Fault.three_plan (fault : Fault x i r p u 3 k j q d row) :
    q = 0 ∧ d = 1 ∧ row = 0 := by
  obtain ⟨g,left,plan,_,⟨cost,bound⟩,_,v,z,form,_⟩ := fault
  rw [form,eraseAt_eq] at g plan
  have pre : p <+: p ++ 3 :: v := ⟨_,rfl⟩
  have inside := left.trans_le pre.length_le
  rw [← prefix_value_eq pre left] at bound
  have pos := (anchored (legal g.std)
    (show (p ++ 3 :: v).length = (p ++ 3 :: v).length-1+1 by omega)).pos q (by omega)
  have zero : q = 0 := by
    by_contra! ne
    have := g.single.2 q (Nat.pos_of_ne_zero ne) inside
    omega
  subst q
  have nz : d ≠ 0 := by
    rintro rfl
    rw [show row = 1 by omega] at plan
    obtain ⟨ht,par,_⟩ := plan.direct
    let m := initial (p ++ 3 :: v)
    let last := (p ++ 3 :: v).length-1
    have edge : m.next.parent last = some 0 := by
      rw [← par]
      exact m.edge _ 1 (by rw [ht];decide)
    have stop : m.parent 0 = none := by
      rw [Layer.parent,Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
    have live := (Layer.hit edge).2.1
    simp [Layer.next,stop] at live
  exact ⟨rfl,by omega,by omega⟩

theorem Fault.lift_read (fault : Fault x i r p (copies (3 :: s) h) 3 k j q d row)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (lk : l < k)
    (floor : AboveFrom x 3 (l+1)) (sub : w ++ [y] <+: s) (pos : 3 < r l) (cap : r l ≤ y)
    (ins : ∀ z ∈ copies (3 :: s) h, 3 ≤ z)
    (out : x (l+1) = p ++ copies (3 :: s) h ++ 3 :: (w ++ [r l])) :
    j = p.length+(w.length+1) ∧
      digit (eraseAt p (copies (3 :: s) h) (x k)) j + y ≤ digit (x k) j + (r l-1) := by
  obtain ⟨rfl,rfl,rfl⟩ := fault.three_plan
  obtain ⟨g,_,plan,other,_,_,v,z,form,_,ne,hi,mismatch⟩ := fault
  have current := t.node seed k
  obtain ⟨u,b,id,_,_,_,first,lower⟩ := t.choice_at seed lk floor sub out form ne hi
  rw [form,eraseAt_eq] at g plan ⊢
  rw [form] at current other
  exact g.lift_split current plan other (by decide) ins hi id first lower (by omega)
    (by simp) mismatch.earlier mismatch.different

end Googology.Y.One.Spine
