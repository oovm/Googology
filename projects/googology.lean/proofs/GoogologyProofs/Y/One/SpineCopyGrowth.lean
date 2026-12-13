import GoogologyProofs.Y.One.SpineCopyValue

namespace Googology.Y.One.Spine

variable {w : Word} {n j k h d i : ℕ} {o : Output}

theorem Node.read_resolved (g : Node w) (len : w.length = n+1)
    (e : resolve (initial w) n d = some o) (lt : i < d*(n-o.root)) :
    digit w i = o.value (n+i) := by
  have live := g.active
  rw [Active,len,Nat.add_sub_cancel] at live
  have out : instruction w d = some (emit n d o) := by
    unfold instruction
    rw [len,Nat.add_sub_cancel,ite_eq_right (show w[n]?.getD 1 ≠ 1 from ne_of_gt live),e]
    rfl
  have size : (emit n d o).length = n+d*(n-o.root) := by simp [emit]
  have fit : w.length-1+(i+1) ≤ (emit n d o).length := by omega
  rw [digit,agree g.std g.active out fit,len,Nat.add_sub_cancel,
    List.getElem?_take_of_lt (by omega),List.getElem?_eq_getElem (by omega)]
  simp [emit]

/-- Offset zero is the lowered tip. All later copy heads, at a
fixed spacing determined by the native root, are strict suffix minima. -/
theorem Node.head_strict (g : Node w) (hard : ¬Plain w) (root : RowScan.root w = some j)
    (lt : h * (w.length-1-j) < i) :
    digit w (h * (w.length-1-j)) < digit w i := by
  let n := w.length-1
  have len : w.length = n+1 := by have := List.length_pos_iff.mpr g.single.1;omega
  obtain ⟨o,e,le⟩ := resolve_ok (i+1) (anchored (legal g.std) len) g.active
  rw [RowScan.root_eq (legal g.std) (i+1),len,Nat.add_sub_cancel,e,Option.map_some] at root
  obtain rfl := Option.some.inj root
  have big : i < (i+1)*(n-o.root) :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_mul_of_pos_right _ (by omega))
  rw [g.read_resolved len e (lt.trans big),g.read_resolved len e big]
  exact g.copy_strict (h := h) len e hard (Nat.add_lt_add_left lt _) (Nat.add_lt_add_left big _)

theorem Node.head_lower (g : Node w) (hard : ¬Plain w) (root : RowScan.root w = some j)
    (h : ℕ) : tip w - 1 + h ≤ digit w (h * (w.length-1-j)) := by
  have len : w.length = w.length-1+1 := by have := List.length_pos_iff.mpr g.single.1;omega
  obtain ⟨q,eq,lo,_⟩ := RowScan.active (legal g.std) len g.active
  obtain rfl := Option.some.inj (eq.symm.trans root)
  induction h with
  | zero => simp only [Nat.zero_mul,Nat.add_zero];have := g.digit_zero_eq;omega
  | succ h ih =>
    have lt : h*(w.length-1-q) < (h+1)*(w.length-1-q) := by rw [Nat.succ_mul];omega
    exact lt_of_le_of_lt ih (g.head_strict hard eq lt)

theorem Node.copy_lower (g : Node w) (hard : ¬Plain w) (root : RowScan.root w = some j)
    (le : h * (w.length-1-j) ≤ i) : tip w - 1 + h ≤ digit w i := by
  rcases le.eq_or_lt with rfl|lt
  · exact g.head_lower hard root h
  exact (g.head_lower hard root h).trans (g.head_strict hard root lt).le

end Googology.Y.One.Spine
