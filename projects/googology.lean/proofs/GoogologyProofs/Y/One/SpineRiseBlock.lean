import GoogologyProofs.Y.One.SpineTransferTest

namespace Googology.Y.One.Spine

variable {p u v w s : Word} {a b j n c : ℕ}

/-- A block beginning after c entries, followed by at least n entries
strictly above its first digit. The later entries need not be ordered. -/
def RiseBlock (v : Word) (c n : ℕ) : Prop :=
  ∃ z : Word, ∃ d : ℕ, ∃ t : Word, z ++ d :: t <+: v ∧ c ≤ z.length ∧
    n ≤ t.length ∧ ∀ y ∈ t, d < y

theorem RiseBlock.extend (h : RiseBlock v c n) (pre : v <+: w) : RiseBlock w c n := by
  obtain ⟨z,d,t,sub,rest⟩ := h
  exact ⟨z,d,t,sub.trans pre,rest⟩

theorem Node.read_high (g : Node w) (hard : ¬Plain w) (pos : 0 < j) :
    ∃ t : Word, read w j = w.dropLast ++ ((tip w - 1) :: t) ∧
      t.length+1 = j ∧ ∀ y ∈ t, tip w ≤ y := by
  obtain ⟨t,e⟩ := nested g.std g.active (show 1 ≤ j from pos)
  rw [show 1 = 0+1 from rfl,next g.std g.active,zero g.std g.active,
    show digit w 0 = tip w - 1 from by have := g.digit_zero_eq;omega,
    List.append_assoc,List.singleton_append] at e
  have len := length g.std g.active j
  rw [← e,List.length_append,List.length_dropLast,List.length_cons] at len
  refine ⟨t,e.symm,by omega,fun y hy => ?_⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨_,out,pre,_⟩ := observed g.std g.active j
  let i := w.dropLast.length + (k+1)
  have inside : i < (read w j).length := by rw [← e];simp [i,hk]
  have hi := (g.output_min out.2 (show w.length-1 < i by simp [i])
    (inside.trans_le pre.length_le)).resolve_right fun h => hard h.1
  rw [prefix_value_eq pre inside,← e] at hi
  simpa [i,initial,List.getElem?_append_right,List.getElem?_eq_getElem hk] using hi

theorem PairedRead.common_digit (h : Runway p u a n) (src : PairedRead p u a s j)
    (pos : 0 < j) (early : c+j ≤ s.length) (high : ∀ y ∈ s, a < y)
    (no : ¬RiseBlock s c n) :
    ∃ d : ℕ, (∀ y, Standard (p ++ u ++ (a :: s) ++ [y]) → y ≤ d) ∧
      (∀ y, 0 < y → y ≤ d → Standard (p ++ (a :: s) ++ [y])) ∧
      PairedRead p u a (s ++ [d]) (j+1) := by
  obtain ⟨v,ne,hi,g,l,e,f⟩ := src.source
  have same : digit (p ++ a :: v) j = digit (p ++ u ++ a :: v) j := by
    by_cases short : j ≤ n
    · exact h.digit_eq hi g l ne short
    by_cases hit : ∃ q < p.length, RowScan.root (p ++ u ++ a :: v) = some q
    · obtain ⟨q,lt,root⟩ := hit
      have hard : ¬Plain (p ++ u ++ a :: v) := by
        intro pl
        have r := l.root_minimum root (lt.trans_le (show p.length ≤ (p ++ u).length by simp))
          (by simp)
        rw [show (initial (p ++ u ++ a :: v)).value (p ++ u).length = a by simp [initial]] at r
        have first := nested l.std l.active (show 1 ≤ j from pos)
        rw [show 1 = 0+1 from rfl,next l.std l.active,zero l.std l.active,f,
          List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil ne] at first
        obtain ⟨t,eq⟩ := first
        rw [List.append_assoc (p ++ u),List.append_assoc (p ++ u),List.cons_append] at eq
        have mem := high (digit (p ++ u ++ a :: v) 0) (by
          rw [← (List.cons.inj (List.append_cancel_left eq)).2];simp)
        have hx := l.digit_zero_eq
        have htip := pl.root_value l root
        omega
      obtain ⟨t,eq,len,gt⟩ := l.read_high hard pos
      let d := tip (p ++ u ++ a :: v)-1
      have sz : s = v.dropLast ++ d :: t := by
        rw [f,List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil ne,
          List.append_assoc (p ++ u),List.cons_append] at eq
        exact (List.cons.inj (List.append_cancel_left eq)).2
      have lenS := congrArg List.length sz
      rw [List.length_append,List.length_cons] at lenS
      exact (no ⟨_,_,_,⟨[],by rw [List.append_nil];exact sz.symm⟩,by omega,by omega,
        fun y hy => by have := gt y hy;have := l.tip_large;unfold d;omega⟩).elim
    push Not at hit
    obtain ⟨t,left,right⟩ := Insert.replay (Nat.zero_lt_of_lt h.floor) hi h.inserted g l ne
      (fun q r => le_of_not_gt fun lt => hit q lt r) (j+1)
    rw [next g.std g.active,e,List.append_assoc,List.cons_append] at left
    rw [next l.std l.active,f,List.append_assoc (p ++ u),List.cons_append] at right
    exact List.singleton_inj.mp (List.append_cancel_left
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
