import GoogologyProofs.Y.One.Pitch

namespace Googology.Y.One.Pitch
open Ribbon Nest

def chunks (v : Word) (δ : ℕ) : ℕ → Word
  | 0 => v
  | d+1 => chunks v δ d ++ up ((d+1)*δ) v

theorem instruction_eq {p v : Word} {x q δ : ℕ}
    (h : Frame (initial (p ++ v ++ [x])) p.length v.length q δ)
    (hx : 1 < x) (hw : Sequence.Legal (p ++ v ++ [x])) (d : ℕ) :
    instruction (p ++ v ++ [x]) d = some (p ++ chunks v δ d) := by
  let j := p.length
  let w := v.length
  let m := initial (p ++ v ++ [x])
  let o := terminal m (j+w) d
  have len : (p ++ v ++ [x]).length = j+w+1 := by simp [j,w,Nat.add_assoc]
  have endVal : m.value (j+w) = x := by rw [show j+w = (p ++ v).length from List.length_append.symm];simp [m,initial]
  have ht : (m.col (j+w)).height = 2 := h.ht
  have hi : (m.col (j+w)).parent 1 = j := h.hi
  have live : 0 < (m.col (j+w)).height := by omega
  have cap : m.roof (j+w) = 1 := h.top
  have rt : o.root = j := by simp [o,terminal,ht,hi]
  have c : Correct m (j+w) d o := terminal_correct (anchored hw len) live cap
  simp only [instruction,len,Nat.add_sub_cancel]
  change (if m.value (j+w) = 1 then _ else (resolve m (j+w) d).map _) = _
  rw [ite_eq_right (by omega),resolve,dite_eq_left live,ite_eq_left cap,Option.map_some]
  apply congrArg some
  change emit (j+w) d o = _
  rw [emit,rt,Nat.add_sub_cancel_left]
  have part (b) (le : b ≤ d) :
      (List.range w).map (fun i => o.value (j+b*w+i)) = up (b*δ) v := by
    unfold up
    apply List.ext_getElem
    · simp [w]
    intro i hi _
    rw [List.getElem_map,List.getElem_range,List.getElem_map]
    rw [List.length_map,List.length_range] at hi
    have a : j+i < j+w := by omega
    have u := value h d b le (j+i) (Nat.le_add_right _ _) a
    change integrate (tape m j w d) (fun t => m.roof (origin (j+w) o.root t)) (j+b*w+i) 0 = _
    rw [rt,show j+b*w+i = j+i+b*w by omega]
    change integrate (tape m j w d) (Ribbon.roof m j w) (j+i+b*w) 0 = _
    rw [u]
    have l : j+i < (p ++ v).length := by rw [List.length_append];exact a
    simp only [initial,List.getElem?_append_left l,List.getElem?_append_right (Nat.le_add_right j i),
      show j+i-p.length = i by unfold j;omega,List.getElem?_eq_getElem hi,Option.getD_some]
  have pre : (List.range j).map o.value = p := by
    apply List.ext_getElem
    · simp [j]
    intro i _ g
    rw [List.getElem_map,List.getElem_range,show o.value i = _ from c.before i (by unfold j;omega)]
    have l : i < (p ++ v).length := by simp;omega
    simp [m,initial,List.getElem?_append_left g,List.getElem?_eq_getElem g]
  suffices ∀ b, b ≤ d → (List.range (j+w+b*w)).map o.value = p ++ chunks v δ b from this d le_rfl
  intro b l
  induction b with
  | zero =>
    have g := part 0 (by omega)
    simp [up] at g
    rw [Nat.zero_mul,Nat.add_zero,List.range_add,List.map_append,pre,List.map_map,chunks]
    exact congrArg (p ++ ·) g
  | succ b ih =>
    rw [show j+w+(b+1)*w = j+w+b*w+w by rw [Nat.succ_mul];omega,
      List.range_add,List.map_append,ih (by omega),List.map_map,chunks,← List.append_assoc]
    have g := part (b+1) l
    rw [show j+(b+1)*w = j+w+b*w by rw [Nat.succ_mul];omega] at g
    exact congrArg ((p ++ chunks v δ b) ++ ·) g

end Googology.Y.One.Pitch
