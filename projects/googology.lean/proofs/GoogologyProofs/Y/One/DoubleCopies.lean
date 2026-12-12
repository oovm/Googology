import GoogologyProofs.Y.One.DoubleRank

namespace Googology.Y.One.Double
open Prime

/-- Each extra copy appends the same two columns; the last 3 is removed. -/
theorem repeat_eq (w : List ℕ) (d : ℕ) :
    instruction (w ++ [2,5,3]) d = some (w ++ copies [2,5] d) := by
  let j := w.length
  let m := initial (w ++ [2,5,3])
  have len : (w ++ [2,5,3]).length = j+2+1 := by simp [j]
  have v : m.value j = 2 := by simp [m,j,initial]
  have u : m.value (j+1) = 5 := by simp [m,j,initial]
  have t : m.value (j+2) = 3 := by simp [m,j,initial]
  have e : m.parent (j+2) = some j := by
    have p : m.prior (j+2) = j+1 := rfl
    have q : m.prior (j+1) = j := rfl
    rw [Layer.parent,Layer.seek,p,dite_eq_left (by omega),u,t,ite_eq_right (by decide),
      Layer.seek,q,dite_eq_left (by omega),v,ite_eq_left (by decide)]
  obtain ⟨ht,par,top⟩ := Period.tip e (by rw [t,v])
  rw [Period.output len ht par top]
  apply congrArg some
  let g := fun i => m.value (origin (j+2) j i)
  rw [Nat.add_sub_cancel_left]
  change (List.range (j+2+d*2)).map g = _
  have pair (i : ℕ) : g (j+2+i*2) = 2 ∧ g (j+2+i*2+1) = 5 := by
    have a : origin (j+2) j (j+2+i*2) = j := by
      simp [origin]
    have b : origin (j+2) j (j+2+i*2+1) = j+1 := by
      unfold origin
      rw [ite_eq_right (by omega),show j+2+i*2+1-(j+2) = 1+i*2 by omega,
        Nat.add_sub_cancel_left,Nat.add_mul_mod_self_right]
    exact ⟨by unfold g;rw [a,v],by unfold g;rw [b,u]⟩
  induction d with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,copies]
    apply List.ext_getElem
    · simp [j]
    intro i h _
    simp only [List.length_map,List.length_range] at h
    rw [List.getElem_map,List.getElem_range]
    unfold g
    rw [origin,ite_eq_left h]
    by_cases l : i < j
    · rw [List.getElem_append_left l]
      simp [m,initial,List.getElem?_append_left l,List.getElem?_eq_getElem l]
    · rcases (show i = j ∨ i = j+1 by omega) with rfl | rfl
      · rw [v];simp [j]
      · rw [u];simp [j]
  | succ d ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,List.range_succ,List.range_succ (n := j+2+d*2),
      List.map_append,List.map_append,ih,copies_succ]
    simp only [List.map_cons,List.map_nil,(pair d).1,(pair d).2,List.append_assoc]
    rfl

end Googology.Y.One.Double
