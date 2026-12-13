import GoogologyProofs.Y.One.SpineCopyTest

namespace Googology.Y.One.Spine

variable {p u v w s z : Word} {a b j n c d : ℕ}

/-- Starting with the floor marker, a suffix minimum b already has
an occurrence of b+1 in the fixed part to its right. -/
def Shield (a : ℕ) (s : Word) (b : ℕ) : Prop :=
  ∃ z t : Word, a :: s = z ++ b :: t ∧ b+1 ∈ t ∧ ∀ y ∈ t, b < y

theorem Shield.extend (sh : Shield a s b) (hi : ∀ y ∈ v, b < y) : Shield a (s ++ v) b := by
  obtain ⟨z,t,e,mem,high⟩ := sh
  exact ⟨z,t ++ v,by rw [← List.cons_append,e,List.append_assoc,List.cons_append],
    List.mem_append_left _ mem,List.forall_mem_append.mpr ⟨high,hi⟩⟩

theorem Shield.root (sh : Shield a s b) (big : b < d)
    (g : Node (p ++ a :: (s ++ [d+1]))) (hit : RowScan.root (p ++ a :: (s ++ [d+1])) = some j) :
    p.length ≤ j := by
  obtain ⟨z,t,e,mem,high⟩ := sh
  let q := p ++ z
  let v := t ++ [d+1]
  have eq : p ++ a :: (s ++ [d+1]) = q ++ b :: v := by
    rw [← List.cons_append,e,List.append_assoc,List.cons_append]
    simp [q,v]
  rw [eq] at g hit
  have val : (initial (q ++ b :: v)).value q.length = b := by simp [initial]
  have hi : ∀ y ∈ v, b < y := List.forall_mem_append.mpr ⟨high,by simp;omega⟩
  have minimum (k) (l : q.length < k) (h : k < (q ++ b :: v).length) :
      (initial (q ++ b :: v)).value q.length < (initial (q ++ b :: v)).value k := by
    rw [val];exact Insert.above hi l h
  have top : (initial (q ++ b :: v)).value q.length + 1 < tip (q ++ b :: v) := by
    rw [val,show q ++ b :: v = q ++ (b :: t) ++ [d+1] by simp [v],tip_end];omega
  obtain ⟨r,hr,key⟩ := List.mem_iff_getElem.mp (show b+1 ∈ v from List.mem_append_left _ mem)
  have idx : q.length+(r+1) < (q ++ b :: v).length := by simp [hr]
  by_contra! lt
  have left : j ≤ q.length := by simp [q];omega
  have sep := g.suffix_separation hit left minimum top (by omega) idx
  rw [val] at sep
  simp [initial,List.getElem?_append_right,List.getElem?_eq_getElem hr,key] at sep

/-- The marked prefix is already present before the current read
starts. Its last digit and the whole subsequent read stay above b. -/
theorem PairedRead.shield_digit (h : Runway p u a n) (src : PairedRead p u a s j)
    (pos : 0 < j) (early : w.length+j ≤ s.length) (sh : Shield a w b)
    (form : s = w ++ z) (high : ∀ y ∈ z, b < y) :
    ∃ d : ℕ, (∀ y, Standard (p ++ u ++ (a :: s) ++ [y]) → y ≤ d) ∧
      (∀ y, 0 < y → y ≤ d → Standard (p ++ (a :: s) ++ [y])) ∧
      PairedRead p u a (s ++ [d]) (j+1) := by
  obtain ⟨v,ne,hi,g,l,e,f⟩ := src.source
  have safe (q) (hit : RowScan.root (p ++ u ++ a :: v) = some q) : p.length ≤ q := by
    obtain ⟨t,d,rfl⟩ : ∃ t : Word, ∃ d, v = t ++ [d+1] := by
      obtain ⟨t,d,rfl⟩ : ∃ t : Word, ∃ d, v = t ++ [d] :=
        ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
      have bd := hi d (by simp)
      have := h.floor
      exact ⟨t,d-1,by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]⟩
    have len := length g.std g.active j
    rw [e] at len
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    have first := nested g.std g.active (show 1 ≤ j from pos)
    have low : Standard (p ++ (a :: t) ++ [d+1]) := by simpa using g.std
    rw [e,← List.cons_append,← List.append_assoc,one low (by have := hi (d+1) (by simp);have := h.floor;omega)] at first
    obtain ⟨r,eq⟩ := first
    rw [List.append_assoc,List.append_assoc,List.cons_append] at eq
    have part := (List.cons.inj (List.append_cancel_left eq)).2
    have sub := shorter_prefix (show w <+: s from ⟨z,form.symm⟩)
      (show t <+: s from ⟨_,part⟩) (by omega)
    obtain ⟨x,rfl⟩ := sub
    rw [form,List.append_assoc] at part
    have tall := high
    rw [← List.append_cancel_left part,List.forall_mem_append] at tall
    have edge := (sh.extend tall.1).root (tall.2 d (by simp)) l hit
    exact le_trans (by simp : p.length ≤ (p ++ u).length) edge
  obtain ⟨t,left,right⟩ := Insert.replay (Nat.zero_lt_of_lt h.floor) hi h.inserted g l ne safe (j+1)
  rw [next g.std g.active,e,List.append_assoc,List.cons_append] at left
  rw [next l.std l.active,f,List.append_assoc (p ++ u),List.cons_append] at right
  have same := List.singleton_inj.mp (List.append_cancel_left
    (((List.cons.inj (List.append_cancel_left left)).2).trans
      ((List.cons.inj (List.append_cancel_left right)).2).symm))
  refine ⟨digit (p ++ a :: v) j,?_,?_,v,ne,hi,g,l,?_,?_⟩
  · intro y std
    rw [same]
    exact maximal l.std l.active pos (by rw [f];exact std)
  · intro y yp le
    rw [← e]
    exact contains g.std g.active yp le
  · rw [next g.std g.active,e,List.append_assoc,List.cons_append]
  · rw [next l.std l.active,f,same,List.append_assoc (p ++ u),List.cons_append]

end Googology.Y.One.Spine
