import GoogologyProofs.Y.One.Multiples

namespace Googology.Y.One.Prime
open BM4

/-- A single block starts with the only unit. -/
def Single (w : List ℕ) : Prop :=
  w ≠ [] ∧ ∀ i, 0 < i → i < w.length → 1 < (initial w).value i

variable {n : ℕ} {m : Layer}

theorem single_drop {w : List ℕ} (p : Single w) (len : w.length = n+1) (l : 0 < n) :
    Single w.dropLast := by
  refine ⟨List.length_pos_iff.mp (by simp [len,l]),fun i lo hi => ?_⟩
  rw [List.length_dropLast] at hi
  simp only [initial,List.getElem?_dropLast,ite_eq_left hi]
  exact p.2 i lo (by omega)

theorem echo {s : Tape} (len : s.length = n+1) (l : 0 < n)
    (z : (cell s 0).height = 0) (u : (cell s n).height = 1)
    (p : (cell s n).parent 0 = 0) (d : ℕ) :
    Offset.Columns n (BM4.expand s d) (BM4.expand s (d+1)) (n+d*n) := by
  have g : grow s = BM4.insert s n 0 0 := by simp [grow,len,u,p]
  have c : Offset.Columns n s (grow s) (n+1) := by
    intro i hi
    rw [g]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (show ¬n+i < n by omega)]
    by_cases b : i = 0
    · subst i
      rw [Nat.add_zero,ite_eq_left rfl]
      exact ⟨by simp [splice],fun _ h => (by omega)⟩
    · rw [ite_eq_right (show n+i ≠ n by omega),Nat.sub_zero,Nat.add_sub_cancel_left]
      refine ⟨rfl,fun r _ => ?_⟩
      simp [shift,bump,Nat.add_comm]
  have next := Offset.expanded c len (by simp [g,BM4.insert]) u p l d
  rw [Nat.sub_zero] at next
  simp only [BM4.expand,Function.iterate_succ_apply]
  exact next

theorem echo_value (l : 0 < n) (z : (m.col 0).height = 0) (u : (m.col n).height = 1)
    (p : (m.col n).parent 0 = 0) (d i) (hi : i < n+d*n) :
    (terminal m n (d+1)).value (n+i) = (terminal m n d).value i := by
  have c (a) (ha : a ≤ n) : cell (m.diagram n) a = m.col a := read_tab (by omega)
  have e := echo (s := m.diagram n) (tab_length _ _) l
    (by rw [c _ l.le,z]) (by rw [c _ le_rfl,u]) (by rw [c _ le_rfl,p]) d
  simp only [terminal,u,show 1-1 = (0 : ℕ) from rfl,p]
  apply Offset.read_eq e _ hi
  intro a _
  have eq : origin n 0 (n+a) = origin n 0 a := by
    simp only [origin,Nat.sub_zero,Nat.zero_add,ite_eq_right (show ¬ n+a < n by omega),
      Nat.add_sub_cancel_left]
    split
    next lt => exact Nat.mod_eq_of_lt lt
    next ge =>
      conv => lhs;rw [← Nat.add_sub_of_le (le_of_not_gt ge),Nat.add_mod_left]
  rw [eq]

theorem echo_word (a : Anchored m n) (l : 0 < n) (z : (m.col 0).height = 0)
    (u : (m.col n).height = 1) (p : (m.col n).parent 0 = 0) (one : m.roof n = 1) (d) :
    emit n (d+1) (terminal m n (d+1)) =
      (List.range n).map m.value ++ emit n d (terminal m n d) := by
  have root (k) : (terminal m n k).root = 0 := by simp [terminal,u,p]
  have t := terminal_correct (d := d+1) a (by omega) one
  simp only [emit,root,Nat.sub_zero]
  apply List.ext_getElem
  · simp [Nat.succ_mul];omega
  intro i hi hj
  rw [List.getElem_map,List.getElem_range]
  by_cases b : i < n
  · rw [List.getElem_append_left (by simpa using b),List.getElem_map,List.getElem_range,
      t.before i b]
  · simp only [List.length_append,List.length_map,List.length_range] at hj
    rw [List.getElem_append_right (by simpa using le_of_not_gt b),List.getElem_map,
      List.getElem_range,List.length_map,List.length_range]
    exact (congrArg (terminal m n (d+1)).value (Nat.add_sub_of_le (le_of_not_gt b)).symm).trans
      (echo_value l z u p d _ (by omega))

def copies (w : List ℕ) : ℕ → List ℕ
  | 0 => w
  | d+1 => w ++ copies w d

theorem two {w : List ℕ} (hw : Sequence.Legal w) (s : Single w) (len : w.length = n+1)
    (v : (initial w).value n = 2) (d) :
    instruction w d = some (copies w.dropLast d) := by
  let m := initial w
  have a : Anchored m n := anchored hw len
  have first : m.value 0 = 1 := by
    simp only [m,initial,← List.head?_eq_getElem?,hw.2.resolve_left s.1,Option.getD_some]
  have hit : ∃ p, m.parent n = some p := seek_hit a le_rfl (by change 1 < (initial w).value n;omega) le_rfl
  obtain ⟨p,edge⟩ := hit
  have e : p = 0 := by
    have b := Layer.hit edge
    by_contra! h
    have large := s.2 p (by omega) (by omega)
    change 1 < m.value p at large
    change m.value n = 2 at v
    omega
  subst p
  have l := (Layer.hit edge).1
  have z : (m.col 0).height = 0 := by
    unfold Layer.col
    rw [Layer.climb,Layer.stop first.le];rfl
  change m.value n = 2 at v
  have next : m.next.value n = 1 := by simp [Layer.next,edge,v,first]
  have top : (m.col n).height = 1 ∧ (m.col n).parent 0 = 0 ∧ m.roof n = 1 := by
    unfold Layer.col Layer.roof
    rw [Layer.climb,edge]
    simp only
    rw [Layer.climb,Layer.stop next.le]
    exact ⟨rfl,rfl,next⟩
  have out (i) : instruction w i = some (emit n i (terminal m n i)) := by
    simp only [instruction,len,Nat.add_sub_cancel]
    change (if m.value n = 1 then _ else (resolve m n i).map _) = _
    rw [ite_eq_right (by omega),resolve,dite_eq_left (by rw [top.1];decide),ite_eq_left top.2.2]
    rfl
  have pre : (List.range n).map m.value = w.dropLast := by
    apply List.ext_getElem
    · simp [len]
    intro i hi hj
    rw [List.getElem_map,List.getElem_range,List.getElem_dropLast]
    rw [List.length_dropLast] at hj
    simp [m,initial,List.getElem?_eq_getElem (by omega : i < w.length)]
  induction d with
  | zero => exact zero hw s.1
  | succ d ih =>
    rw [out d] at ih
    rw [out,echo_word a l z top.1 top.2.1 top.2.2,pre,Option.some.inj ih,copies]

end Googology.Y.One.Prime
