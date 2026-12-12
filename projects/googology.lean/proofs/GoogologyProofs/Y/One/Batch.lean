import GoogologyProofs.Y.One.CrossRank

namespace Googology.Y.One.Batch
open Prime

/-- The first letter is the unique minimum in this block. -/
def Rooted (v : List ℕ) (k : ℕ) : Prop :=
  0 < k ∧ v.head? = some k ∧ ∀ i, 0 < i → i < v.length → k < v[i]?.getD 1

variable {v : List ℕ} {k : ℕ} (r : Rooted v k)
include r

theorem repeat_eq (w : List ℕ) (d : ℕ) :
    instruction (w ++ v ++ [k+1]) d = some (w ++ copies v d) := by
  let j := w.length
  let n := j+v.length
  let m := initial (w ++ v ++ [k+1])
  have len : (w ++ v ++ [k+1]).length = n+1 := by simp [n,j,Nat.add_assoc]
  have nz : 0 < v.length := List.length_pos_iff.mpr (by
    intro eq
    have b := r.2.1
    simp [eq] at b)
  have digit (i) (hi : i < v.length) : m.value (j+i) = v[i]?.getD 1 := by
    have b : j+i < (w ++ v).length := by simp [j,hi]
    simp only [m,initial,List.getElem?_append_left b]
    simp [j,List.getElem?_append_right]
  have base : m.value j = k := by
    have h := digit 0 nz
    rw [Nat.add_zero,← List.head?_eq_getElem?,r.2.1] at h
    exact h
  have tip : m.value n = k+1 := by
    rw [show n = (w ++ v).length by simp [n,j]]
    simp [m,initial]
  have seek (i) (hi : i < v.length) : m.seek (j+i+1) (k+1) = some j := by
    have prior : m.prior (j+i+1) = j+i := rfl
    rw [Layer.seek,prior,dite_eq_left (by omega)]
    clear prior
    induction i with
    | zero => rw [Nat.add_zero,base,ite_eq_left ⟨r.1,Nat.lt_succ_self _⟩]
    | succ i ih =>
      have gt : k < m.value (j+(i+1)) := (r.2.2 _ (by omega) hi).trans_eq (digit _ hi).symm
      rw [ite_eq_right (by omega)]
      have g : m.prior (j+i+1) = j+i := rfl
      rw [show j+(i+1) = j+i+1 by omega,Layer.seek,g,dite_eq_left (by omega)]
      exact ih (by omega)
  have edge : m.parent n = some j := by
    rw [Layer.parent,tip]
    exact (show j+(v.length-1)+1 = n by omega) ▸ seek (v.length-1) (by omega)
  obtain ⟨ht,par,top⟩ := Period.tip edge (by rw [tip,base,Nat.add_comm])
  rw [Period.output len ht par top]
  apply congrArg some
  let g := fun i => m.value (origin n j i)
  rw [show n-j = v.length by omega]
  change (List.range (n+d*v.length)).map g = _
  induction d with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,copies]
    apply List.ext_getElem
    · simp [n,j]
    intro i hi b
    simp only [List.length_map,List.length_range] at hi
    rw [List.getElem_map,List.getElem_range]
    unfold g
    rw [origin,ite_eq_left hi]
    simp only [m,initial,List.getElem?_append_left b,List.getElem?_eq_getElem b,Option.getD_some]
  | succ d ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,List.range_add,List.map_append,ih,copies_succ,← List.append_assoc]
    apply congrArg ((w ++ copies v d) ++ ·)
    apply List.ext_getElem
    · simp
    intro i _ hi
    rw [List.getElem_map,List.getElem_map,List.getElem_range]
    have q : origin n j (n+d*v.length+i) = j+i := by
      unfold origin
      rw [ite_eq_right (by omega),show n+d*v.length+i-n = i+d*v.length by omega,
        show n-j = v.length by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
    change m.value (origin n j (n+d*v.length+i)) = _
    rw [q,digit _ hi,List.getElem?_eq_getElem hi];rfl

end Googology.Y.One.Batch
