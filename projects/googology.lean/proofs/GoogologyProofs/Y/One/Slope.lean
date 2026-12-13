import GoogologyProofs.Y.One.ScopeFixed

namespace Googology.Y.One.Slope
open Nest Ribbon Pitch

variable {p w : Word} {a z : ℕ}

/-- The delimiter starts at z, and its fillers are at least z+a+1. -/
def strip (z a : ℕ) (w : Word) := [z] ++ up (z+a) w

theorem high (p : Word) (z a : ℕ) {w : Word} (h : Positive w) (tail : Word)
    (i) (lo : p.length < i) (hi : i < p.length + (strip z a w).length) :
    z+a+1 ≤ (initial (p ++ strip z a w ++ tail)).value i := by
  have b : i < (p ++ strip z a w).length := by rw [List.length_append];exact hi
  simp only [strip,List.length_append,List.length_singleton,up,List.length_map] at hi
  have l : i-(p.length+1) < w.length := by omega
  have f := h _ l
  simp only [initial,List.getElem?_eq_getElem l,Option.getD_some] at f
  simp only [initial,List.getElem?_append_left b]
  rw [strip,← List.append_assoc,List.getElem?_append_right (show (p ++ [z]).length ≤ i by simp;omega)]
  simp only [List.length_append,List.length_singleton,up,List.getElem?_map,List.getElem?_eq_getElem l,
    Option.map_some,Option.getD_some]
  omega

theorem base (p : Word) (z a : ℕ) (w tail : Word) :
    (initial (p ++ strip z a w ++ tail)).value p.length = z := by
  simp [initial,strip,List.append_assoc]

/-- Two adjacent differences a and a+1 force both links of the last column
to point to the delimiter. No bound on the delimiter's height is needed. -/
theorem frame (pos : 2 ≤ z) (gap : 0 < a) (h : Positive w)
    (prev : (initial (p ++ strip z a w ++ [z+a+1])).next.value p.length = a) :
    Pitch.Frame (initial (p ++ strip z a w ++ [z+a+1])) p.length (strip z a w).length 0 a := by
  let j := p.length
  let u := strip z a w
  let m := initial (p ++ u ++ [z+a+1])
  have l : 0 < u.length := by simp [u,strip]
  have b : m.value j = z := base _ _ _ _ _
  have tip : m.value (j+u.length) = z+a+1 := by
    rw [show j+u.length = (p ++ u).length from List.length_append.symm];simp [m,initial]
  have tall : ∀ i, j < i → i < j+u.length → z+a+1 ≤ m.value i := high p z a h _
  have par : m.parent (j+u.length) = some j := by
    rw [Layer.parent,tip]
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le l
    rw [e,← Nat.add_assoc] at tall ⊢
    exact Scope.skip (m := m) (fun _ => rfl) (by omega) tall
  change m.next.value j = a at prev
  have top : m.next.value (j+u.length) = a+1 := by simp only [Layer.next,par,b,tip];omega
  have upper : m.next.parent (j+u.length) = some j := by
    have e : m.next.prior (j+u.length) = j := by simp [Layer.next,par]
    rw [Layer.parent,Layer.seek,e,dite_eq_left (by omega),top,prev,ite_eq_left (by omega)]
  obtain ⟨ht,back,cap⟩ := Period.tip upper (by omega)
  have col : (m.col (j+u.length)).height = 2 ∧ (m.col (j+u.length)).parent 0 = j ∧
      (m.col (j+u.length)).parent 1 = j ∧ m.roof (j+u.length) = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,par];exact ⟨congrArg Nat.succ ht,rfl,back,cap⟩
  have live : 0 < (m.col j).height := by
    unfold Layer.col
    rw [Layer.climb]
    cases e : m.parent j with
    | none => simp [Layer.next,e] at prev;omega
    | some q => exact Nat.succ_pos _
  refine ⟨l,live,col.1,col.2.1,col.2.2.1,col.2.2.2,by change m.value j + m.next.value j = m.value j + a;rw [prev],?_⟩
  intro i lo hi
  have r : m.value j = z-2+2 := by omega
  have f : ∀ i, j < i → i < j+u.length → z-2+4 ≤ m.value i :=
    fun i x y => by have := tall i x y;omega
  obtain ⟨q,e,g,_⟩ := Ribbon.search (m := m) (fun _ => rfl) r f i _ lo hi.le (f i lo hi)
  unfold Layer.col
  rw [Layer.climb,show m.parent i = some q from e]
  exact ⟨Nat.succ_pos _,g⟩

theorem step (pos : 2 ≤ z) (gap : 0 < a) (h : Positive w)
    (prev : (initial (p ++ strip z a w ++ [z+a+1])).next.value p.length = a)
    (hw : Sequence.Legal (p ++ strip z a w ++ [z+a+1])) (d) :
    instruction (p ++ strip z a w ++ [z+a+1]) d = some (p ++ chunks (strip z a w) a d) :=
  Pitch.instruction_eq (frame pos gap h prev) (by omega) hw d

end Googology.Y.One.Slope
