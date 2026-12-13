import GoogologyProofs.Y.One.RibbonShape

namespace Googology.Y.One.Ribbon
open Tower

def chain : ℕ → List ℕ → ℕ → List ℕ
  | k, n, 0 => block k n
  | k, n, d+1 => block k n ++ chain (k+1) n d

theorem next (k n d) : chain k n (d+1) = chain k n d ++ block (k+(d+1)) n := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    conv => rhs; lhs; rw [chain]
    rw [chain,ih,List.append_assoc,show k+1+(d+1) = k+(d+1+1) by omega]

theorem raised (k b v) : block (k+b) v = (block k v).map (· + b) := by
  simp only [block,List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def]
  have g : (fun x : ℕ => x+(k+b+3)) = (fun x => x+(k+3)+b) := by funext;omega
  rw [g,show k+b+2 = k+2+b by omega,show k+b+5 = k+5+b by omega]

theorem instruction_eq {p v : List ℕ} {k : ℕ} (a : Positive v) (ctx : Context k p)
    (hw : Sequence.Legal (p ++ (block k v ++ [k+4]))) (d : ℕ) :
    instruction (p ++ (block k v ++ [k+4])) d = some (p ++ chain k v d) := by
  rw [← List.append_assoc] at hw ⊢
  let w := (block k v).length
  let j := p.length
  let m := input p k v
  let o := terminal m (j+w) d
  have len : (p ++ block k v ++ [k+4]).length = j+w+1 := by simp [j,w,Nat.add_assoc]
  have h : Shape m j w := shape a ctx hw
  have top : m.value (j+w) = k+4 := by
    rw [show j+w = (p ++ block k v).length from List.length_append.symm]
    simp [m,initial]
  have ne : (p ++ block k v ++ [k+4])[j+w]?.getD 1 ≠ 1 := top.trans_ne (by omega)
  have live : 0 < (m.col (j+w)).height := by rw [h.tip.1];decide
  have c := terminal_correct (d := d) (m := m) (anchored hw len) live h.top
  have root : o.root = j := by simp [o,terminal,h.tip.1,h.tip.2 1 (by decide)]
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right ne]
  change (resolve m (j+w) d).map _ = _
  rw [resolve,dite_eq_left live,ite_eq_left h.top,Option.map_some]
  apply congrArg some
  change emit (j+w) d o = _
  rw [emit,root,Nat.add_sub_cancel_left]
  have part (r) (l : r ≤ d) :
      (List.range w).map (fun i => o.value (j+r*w+i)) = block (k+r) v := by
    rw [raised]
    apply List.ext_getElem
    · rw [List.length_map,List.length_range,List.length_map]
    intro i hi _
    rw [List.length_map,List.length_range] at hi
    rw [List.getElem_map,List.getElem_range,List.getElem_map]
    have e := read h d r l (j+i) (by omega) 0 (Nat.zero_le _)
    rw [BM4.bump,ite_eq_right (by omega),ite_eq_left ⟨by omega,rfl⟩,show j+i+r*w = j+r*w+i by omega] at e
    have val : o.value (j+r*w+i) = m.value (j+i) + r := by
      change integrate (tape m j w d) (fun x => m.roof (origin (j+w) o.root x)) _ _ = _
      rw [root];exact e
    have u : j+i < (p ++ block k v).length := by rw [List.length_append];exact Nat.add_lt_add_left hi _
    change i < (block k v).length at hi
    rw [val]
    simp only [m,initial,List.getElem?_append_left u,List.getElem?_append_right (Nat.le_add_right j i),
      show j+i-p.length = i by unfold j;omega,List.getElem?_eq_getElem hi,Option.getD_some]
  have pre : (List.range j).map o.value = p := by
    apply List.ext_getElem
    · simp [j]
    intro i _ h
    rw [List.getElem_map,List.getElem_range,show o.value i = _ from c.before i (by omega)]
    have b : i < (p ++ block k v).length := by simp;omega
    simp only [m,initial,List.getElem?_append_left b,List.getElem?_append_left h,List.getElem?_eq_getElem h];rfl
  suffices ∀ r, r ≤ d → (List.range (j+w+r*w)).map o.value = p ++ chain k v r from this d le_rfl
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
    exact congrArg ((p ++ chain k v r) ++ ·) g

end Googology.Y.One.Ribbon
