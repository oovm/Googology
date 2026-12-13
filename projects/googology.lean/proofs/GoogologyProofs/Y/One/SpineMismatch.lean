import GoogologyProofs.Y.One.SpineTailTest

namespace Googology.Y.One.Spine

variable {p u s v w : Word} {a n b d j : ℕ}

/-- A short and a long input have the same pending digit. A common
read leaves exactly the same suffix after the marked column. -/
def Matched (p u : Word) (a : ℕ) (s : Word) (n : ℕ) : Prop :=
  ∃ t : Word, read (p ++ a :: s) n = p ++ a :: t ∧
    read (p ++ u ++ a :: s) n = p ++ u ++ a :: t

theorem Matched.zero (g : Node (p ++ a :: s)) (h : Node (p ++ u ++ a :: s))
    (ne : s ≠ []) : Matched p u a s 0 := by
  obtain ⟨t,b,rfl⟩ : ∃ t : Word, ∃ b, s = t ++ [b] :=
    ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
  refine ⟨t,?_,?_⟩
  · rw [Spine.zero g.std g.active,← List.cons_append,← List.append_assoc,List.dropLast_concat]
  · rw [Spine.zero h.std h.active,← List.cons_append,← List.append_assoc,List.dropLast_concat]

theorem Matched.succ (g : Node (p ++ a :: s)) (h : Node (p ++ u ++ a :: s))
    (matchAt : Matched p u a s n) (eq : digit (p ++ a :: s) n = digit (p ++ u ++ a :: s) n) :
    Matched p u a s (n+1) := by
  obtain ⟨t,e,f⟩ := matchAt
  refine ⟨t ++ [digit (p ++ u ++ a :: s) n],?_,?_⟩
  · rw [next g.std g.active,e,eq,List.append_assoc,List.cons_append]
  · rw [next h.std h.active,f,List.append_assoc (p ++ u),List.cons_append]

theorem Matched.run (g : Node (p ++ a :: s)) (h : Node (p ++ u ++ a :: s))
    (ne : s ≠ []) (agree : ∀ j < n, digit (p ++ a :: s) j = digit (p ++ u ++ a :: s) j) :
    Matched p u a s n := by
  induction n with
  | zero => exact Matched.zero g h ne
  | succ n ih => exact (ih (fun j lt => agree j (by omega))).succ g h (agree n (by omega))

theorem Matched.step (same : Matched p u a s n)
    (long : machine.exec (p ++ u ++ a :: s) (n,b) (p ++ u ++ a :: v))
    (le : b ≤ digit (p ++ a :: s) n) :
    machine.exec (p ++ a :: s) (n,b) (p ++ a :: v) := by
  obtain ⟨t,e,f⟩ := same
  obtain ⟨lo,hi,_,out⟩ := long
  change p ++ u ++ a :: v = read (p ++ u ++ a :: s) n ++ [b] at out
  rw [f,List.append_assoc (p ++ u),List.cons_append] at out
  have eq := (List.cons.inj (List.append_cancel_left out)).2
  exact ⟨lo,hi,le,by change _ = read _ n ++ [b];rw [e,List.append_assoc,List.cons_append,eq]⟩

/-- The first difference matters only before the selected position,
or there if the selected digit is too large for the shorter machine. -/
structure Mismatch (p u : Word) (a : ℕ) (s v : Word) (n b j : ℕ) : Prop where
  common : Matched p u a s j
  earlier : ∀ l < j, digit (p ++ a :: s) l = digit (p ++ u ++ a :: s) l
  different : digit (p ++ a :: s) j ≠ digit (p ++ u ++ a :: s) j
  used : j < n ∨ (j = n ∧ digit (p ++ a :: s) n < b)
  long : machine.exec (p ++ u ++ a :: s) (n,b) (p ++ u ++ a :: v)
  failed : ¬machine.exec (p ++ a :: s) (n,b) (p ++ a :: v)

theorem first_mismatch (g : Node (p ++ a :: s)) (h : Node (p ++ u ++ a :: s))
    (ne : s ≠ []) (long : machine.exec (p ++ u ++ a :: s) (n,b) (p ++ u ++ a :: v))
    (failed : ¬machine.exec (p ++ a :: s) (n,b) (p ++ a :: v)) :
    ∃ j, Mismatch p u a s v n b j := by
  classical
  by_cases ex : ∃ j, j < n ∧ digit (p ++ a :: s) j ≠ digit (p ++ u ++ a :: s) j
  · obtain ⟨lt,diff⟩ := Nat.find_spec ex
    have before (l) (ll : l < Nat.find ex) : digit (p ++ a :: s) l = digit (p ++ u ++ a :: s) l :=
      Classical.byContradiction fun ne => Nat.find_min ex ll ⟨by omega,ne⟩
    exact ⟨_,Matched.run g h ne before,before,diff,.inl lt,long,failed⟩
  push Not at ex
  have same := Matched.run g h ne ex
  have over := lt_of_not_ge (fun le => failed (same.step long le))
  have le : b ≤ digit (p ++ u ++ a :: s) n := long.2.2.1
  exact ⟨n,same,ex,(over.trans_le le).ne,.inr ⟨rfl,over⟩,long,failed⟩

end Googology.Y.One.Spine
