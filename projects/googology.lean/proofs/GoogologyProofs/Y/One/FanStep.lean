import GoogologyProofs.Y.One.FanRead

namespace Googology.Y.One.Fan
open BM4 Ribbon Nest

def group (v : ℕ → ℕ) (h n b : ℕ) :=
  [sum v h b] ++ List.replicate n (sum v h (b+1)+1)

def groups (v : ℕ → ℕ) (h n : ℕ) : ℕ → Word
  | 0 => group v h n 0
  | d+1 => groups v h n d ++ group v h n (d+1)

variable {n h j : ℕ} {m : Layer} {v : ℕ → ℕ}

theorem root (a : Shape m j (n+1) h v) (d) :
    (terminal m (j+(n+1)) d).root = j := by
  obtain ⟨⟨ht,par⟩,_⟩ := a.inner _ (Nat.succ_pos n) le_rfl
  simp [terminal,ht,par h (by omega)]

theorem part (a : Shape m j (n+1) h v) (d b) (le : b ≤ d) :
    (List.range (n+1)).map (fun i => (terminal m (j+(n+1)) d).value (j+b*(n+1)+i)) =
      group v h n b := by
  apply List.ext_getElem
  · simp [group]
  intro i hi _
  rw [List.getElem_map,List.getElem_range]
  rw [List.length_map,List.length_range] at hi
  change integrate (tape m j (n+1) d)
    (fun t => m.roof (origin (j+(n+1)) (terminal m (j+(n+1)) d).root t)) _ 0 = _
  rw [root a]
  change integrate _ (Ribbon.roof m j (n+1)) _ 0 = _
  cases i with
  | zero =>
    exact read a d b 0 le (Nat.zero_le _)
  | succ i =>
    rw [filled a d b (i+1) 0 le (by omega) hi (Nat.zero_le _),Nat.sub_zero]
    simp [group]

theorem instruction_eq {p u : Word} {x : ℕ} (length : u.length = n+1)
    (a : Shape (initial (p ++ u ++ [x])) p.length (n+1) h v)
    (hx : 1 < x) (hw : Sequence.Legal (p ++ u ++ [x])) (d : ℕ) :
    instruction (p ++ u ++ [x]) d = some (p ++ groups v h n d) := by
  let j := p.length
  let w := n+1
  let m := initial (p ++ u ++ [x])
  let o := terminal m (j+w) d
  have len : (p ++ u ++ [x]).length = j+w+1 := by simp [j,w,length,Nat.add_assoc]
  have endVal : m.value (j+w) = x := by
    rw [show j+w = (p ++ u).length by rw [List.length_append,length]];simp [m,initial]
  obtain ⟨⟨ht,_⟩,cap⟩ := a.inner w (Nat.succ_pos _) le_rfl
  have live : 0 < (m.col (j+w)).height := by rw [ht];omega
  have rt : o.root = j := root a d
  have c : Correct m (j+w) d o := terminal_correct (anchored hw len) live cap
  simp only [instruction,len,Nat.add_sub_cancel]
  change (if m.value (j+w) = 1 then _ else (resolve m (j+w) d).map _) = _
  rw [ite_eq_right (by omega),resolve,dite_eq_left live,ite_eq_left cap,Option.map_some]
  apply congrArg some
  change emit (j+w) d o = _
  rw [emit,rt,Nat.add_sub_cancel_left]
  have pre : (List.range j).map o.value = p := by
    apply List.ext_getElem
    · simp [j]
    intro i _ g
    rw [List.getElem_map,List.getElem_range,show o.value i = _ from c.before i (by unfold j;omega)]
    have l : i < (p ++ u).length := by simp;omega
    simp [m,initial,List.getElem?_append_left g,List.getElem?_eq_getElem g]
  suffices ∀ b, b ≤ d → (List.range (j+w+b*w)).map o.value = p ++ groups v h n b from this d le_rfl
  intro b l
  induction b with
  | zero =>
    have g := part a d 0 (by omega)
    rw [Nat.zero_mul,Nat.add_zero] at g
    rw [Nat.zero_mul,Nat.add_zero,List.range_add,List.map_append,pre,List.map_map,groups]
    exact congrArg (p ++ ·) g
  | succ b ih =>
    rw [show j+w+(b+1)*w = j+w+b*w+w by rw [Nat.succ_mul];omega,
      List.range_add,List.map_append,ih (by omega),List.map_map,groups,← List.append_assoc]
    have g := part a d (b+1) l
    rw [show j+(b+1)*(n+1) = j+w+b*w by unfold w;rw [Nat.succ_mul];omega] at g
    exact congrArg ((p ++ groups v h n b) ++ ·) g

end Googology.Y.One.Fan
