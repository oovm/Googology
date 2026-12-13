import GoogologyProofs.Y.One.SpineRecordRoute

namespace Googology.Y.One.Spine

variable {w v p s : Word} {b c j y : ℕ}

/-- A path of actual instructions whose outputs stay above the floor. -/
def AboveSteps (y : ℕ) :=
  Relation.TransGen (fun v w => machine.Step v w ∧ y < tip v)

theorem AboveSteps.steps (h : AboveSteps y v w) : machine.Steps v w := by
  induction h with
  | single e => exact .single e.1
  | tail _ e ih => exact ih.tail e.1

/-- At a nonmaximal digit d choose d+1, which settles d on the next
instruction. A maximal digit just advances the current read clock. -/
theorem Node.follow (g : Node w) (pos : 0 < j) (lo : 1 < y) (big : y < c)
    (high : ∀ d ∈ s, y ≤ d) (std : Standard (read w j ++ s ++ [c])) :
    AboveSteps y (read w j ++ s ++ [c]) w := by
  induction s generalizing w j with
  | nil =>
    rw [List.append_nil] at std ⊢
    exact .single ⟨⟨(j,c),pos,by change 2 < c;omega,maximal g.std g.active pos std,rfl⟩,
      by rw [tip_end];exact big⟩
  | cons d s ih =>
    rw [List.forall_mem_cons] at high
    have cap := maximal g.std g.active pos (b := d)
      (prefix_standard std ⟨s ++ [c],by simp⟩)
    rcases cap.eq_or_lt with eq|lt
    · have e : read w (j+1) ++ s = read w j ++ d :: s := by
        rw [next g.std g.active,← eq,List.append_assoc,List.singleton_append]
      rw [← e] at std ⊢
      exact ih g (Nat.succ_pos _) high.2 std
    have step : machine.Step (read w j ++ [d+1]) w :=
      ⟨(j,d+1),pos,by change 2 < d+1;omega,lt,rfl⟩
    have child := g.child step
    have e : read (read w j ++ [d+1]) 1 ++ s = read w j ++ d :: s := by
      rw [one child.std (by omega),List.append_assoc,List.singleton_append]
    rw [← e] at std ⊢
    exact (ih child (by decide) high.2 std).tail ⟨step,by rw [tip_end];omega⟩

theorem Node.of_steps (g : Node w) (path : machine.Steps v w) : Node v := by
  induction path with
  | single e => exact g.child e
  | tail _ e ih => exact ih (g.child e)

/-- Exact endpoint criterion in a fixed history. -/
theorem Node.follow_iff (g : Node (p ++ [b+1])) (lo : 1 < y) (big : y < c)
    (high : ∀ d ∈ s, y ≤ d) :
    AboveSteps y (p ++ (b :: s) ++ [c]) (p ++ [b+1]) ↔ Standard (p ++ (b :: s) ++ [c]) := by
  constructor
  · exact fun path => (g.of_steps path.steps).std
  have bp := g.tip_large
  rw [tip_end] at bp
  have e : read (p ++ [b+1]) 1 ++ s = p ++ b :: s := by
    rw [one g.std (by omega),List.append_assoc,List.singleton_append]
  rw [← e]
  exact g.follow (by decide) lo big high

end Googology.Y.One.Spine
