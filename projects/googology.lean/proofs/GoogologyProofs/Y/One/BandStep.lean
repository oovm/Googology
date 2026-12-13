import GoogologyProofs.Y.One.BandRead

namespace Googology.Y.One.Band
open Tower

def chain : ℕ → ℕ → ℕ → List ℕ
  | k, n, 0 => block k n
  | k, n, d+1 => block k n ++ chain (k+1) n d

theorem next (k n d) : chain k n (d+1) = chain k n d ++ block (k+(d+1)) n := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    conv => rhs; lhs; rw [chain]
    rw [chain,ih,List.append_assoc,show k+1+(d+1) = k+(d+1+1) by omega]

theorem instruction_eq {p : List ℕ} {k n : ℕ} (ctx : Context k p)
    (hw : Sequence.Legal (p ++ block k (n+1))) (d : ℕ) :
    instruction (p ++ block k (n+1)) d = some (p ++ chain k n d) := by
  let w := n+2
  let j := p.length
  let o := result p k n d
  have len : (p ++ block k (n+1)).length = j+w+1 := by rw [List.length_append,size];unfold j w;omega
  obtain ⟨a,b,c⟩ := run ctx hw d
  have ne : (p ++ block k (n+1))[j+w]?.getD 1 ≠ 1 := by
    change (input p k n).value (p.length+(n+2)) ≠ 1
    rw [digit p k n _ le_rfl];omega
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right ne]
  change (resolve (input p k n) (p.length+(n+2)) d).map _ = _
  rw [a,Option.map_some]
  apply congrArg some
  change emit (j+w) d o = _
  rw [emit,show o.root = j from b,Nat.add_sub_cancel_left]
  have part (r) (l : r ≤ d) :
      (List.range w).map (fun i => o.value (j+r*w+i)) = block (k+r) n := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_range,size]
    intro i _ h
    rw [List.getElem_map,List.getElem_range]
    have v := read ctx hw d r i l (by rw [size] at h;exact h)
    rw [List.getElem?_eq_getElem h] at v
    exact v
  have pre : (List.range j).map o.value = p := by
    apply List.ext_getElem
    · simp [j]
    intro i _ h
    rw [List.getElem_map,List.getElem_range,show o.value i = _ from c.before i (by omega)]
    simp [input,initial,List.getElem?_append_left h,List.getElem?_eq_getElem h]
  suffices ∀ r, r ≤ d → (List.range (j+w+r*w)).map o.value = p ++ chain k n r from this d le_rfl
  intro r l
  induction r with
  | zero =>
    have g := part 0 (by omega)
    simp only [Nat.zero_mul,Nat.add_zero] at g
    rw [Nat.zero_mul,Nat.add_zero,List.range_add,List.map_append,pre,List.map_map,chain]
    exact congrArg (p ++ ·) g
  | succ r ih =>
    rw [show j+w+(r+1)*w = j+w+r*w+w by rw [Nat.succ_mul];omega,
      List.range_add,List.map_append,ih (by omega),List.map_map,next,← List.append_assoc]
    have g := part (r+1) l
    rw [show j+(r+1)*w = j+w+r*w by rw [Nat.succ_mul];omega] at g
    exact congrArg ((p ++ chain k n r) ++ ·) g

end Googology.Y.One.Band
