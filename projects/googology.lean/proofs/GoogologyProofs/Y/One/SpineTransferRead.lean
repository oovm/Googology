import GoogologyProofs.Y.One.SpineFloorTest

namespace Googology.Y.One.Spine

variable {p u v s w : Word} {a b j n : ℕ}

/-- The last n entries of the old prefix and all inserted columns
are at least a. A crossing root must start before these n entries. -/
structure Runway (p u : Word) (a n : ℕ) : Prop where
  floor : 1 < a
  single : Prime.Single p
  longer : Prime.Single (p ++ u)
  inserted : ∀ y ∈ u, a ≤ y
  before : ∃ f v : Word, p = f ++ v ∧ f ≠ [] ∧ n ≤ v.length ∧ ∀ y ∈ v, a ≤ y

theorem Runway.reads (h : Runway p u a n) (hi : ∀ y ∈ s, a ≤ y)
    (g : Node (p ++ a :: s)) (l : Node (p ++ u ++ a :: s)) (ne : s ≠ [])
    (le : j ≤ n+1) : Matched p u a s j := by
  by_cases hit : ∃ q < p.length, RowScan.root (p ++ u ++ a :: s) = some q
  · obtain ⟨q,lt,root⟩ := hit
    obtain ⟨d,row,plan⟩ := l.profile root
    have pos := Nat.zero_lt_of_lt h.floor
    have short := (plan.shorten pos h.inserted hi h.single.1 l lt).2
    have e := short.hit (legal g.std)
    have dist : n < p.length-q := by
      obtain ⟨f,v,rfl,nonempty,size,high⟩ := h.before
      have bound := root_gap pos high hi nonempty g e lt
      rw [List.length_append];omega
    exact Matched.run g l ne fun k kj => early_digit g l pos h.inserted hi e (by omega)
  push Not at hit
  exact Insert.replay (Nat.zero_lt_of_lt h.floor) hi h.inserted g l ne
    (fun q e => le_of_not_gt fun lt => hit q lt e) j

theorem Runway.digit_eq (h : Runway p u a n) (hi : ∀ y ∈ s, a ≤ y)
    (g : Node (p ++ a :: s)) (l : Node (p ++ u ++ a :: s)) (ne : s ≠ [])
    (le : j ≤ n) : digit (p ++ a :: s) j = digit (p ++ u ++ a :: s) j := by
  obtain ⟨v,e,f⟩ := h.reads hi g l ne (show j ≤ n+1 by omega)
  obtain ⟨w,c,d⟩ := h.reads hi g l ne (Nat.succ_le_succ le)
  rw [next g.std g.active,e,List.append_assoc,List.cons_append] at c
  rw [next l.std l.active,f,List.append_assoc (p ++ u),List.cons_append] at d
  have left := (List.cons.inj (List.append_cancel_left c)).2
  have right := (List.cons.inj (List.append_cancel_left d)).2
  exact List.singleton_inj.mp (List.append_cancel_left (left.trans right.symm))

/-- A restart uses the digit immediately above the chosen value.
Its first read is the desired prefix on both sides. -/
structure PairedRead (p u : Word) (a : ℕ) (s : Word) (j : ℕ) : Prop where
  source : ∃ v : Word, v ≠ [] ∧ (∀ y ∈ v, a ≤ y) ∧
    Node (p ++ a :: v) ∧ Node (p ++ u ++ a :: v) ∧
    read (p ++ a :: v) j = p ++ a :: s ∧ read (p ++ u ++ a :: v) j = p ++ u ++ a :: s

theorem Runway.restart (h : Runway p u a n) (hi : ∀ y ∈ s, a ≤ y) (big : a < b)
    (g : Standard (p ++ (a :: s) ++ [b+1]))
    (l : Standard (p ++ u ++ (a :: s) ++ [b+1])) :
    PairedRead p u a (s ++ [b]) 1 := by
  have top := h.floor
  have hs : ∀ y ∈ a :: s, 1 < y :=
    List.forall_mem_cons.mpr ⟨top,fun y hy => top.trans_le (hi y hy)⟩
  have node {q : Word} (one : Prime.Single q) (std : Standard (q ++ (a :: s) ++ [b+1])) :
      Node (q ++ (a :: s) ++ [b+1]) :=
    ⟨std,single_append (single_extend one hs) (by omega),high_append (by omega)⟩
  refine ⟨s ++ [b+1],by simp,List.forall_mem_append.mpr ⟨hi,by simp;omega⟩,?_,?_,?_,?_⟩
  · rw [← List.cons_append,← List.append_assoc];exact node h.single g
  · rw [← List.cons_append,← List.append_assoc];exact node h.longer l
  · simp only [← List.cons_append,← List.append_assoc,one g (by omega)]
  · simp only [← List.cons_append,← List.append_assoc,one l (by omega)]

end Googology.Y.One.Spine
