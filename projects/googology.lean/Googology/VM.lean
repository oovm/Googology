/-!
A notation owns its states and instructions. One transition may depend on
an arbitrary index or on a choice of redex. There is no global fuel counter.
-/

namespace Googology

universe u v w

/-- A relational VM. Use a subtype for the admissible states of a notation. -/
structure VM (State : Type u) (Instruction : Type v) where
  exec : State → Instruction → State → Prop

namespace VM

variable {S : Type u} {I : Type v} {T : Type w} (M : VM S I)

/-- Lean's well-founded relations put the *result* of an instruction first. -/
def Step (next current : S) : Prop := ∃ i, M.exec current i next

/-- One or more instructions. A zero-step simulation cannot certify descent. -/
abbrev Steps := Relation.TransGen M.Step

/-- Accessibility for all instruction choices, including unbounded indices. -/
abbrev Terminates := WellFounded M.Step

/-- A ranking need not be numeric, total, or computable. -/
theorem terminates_of_rank {r : T → T → Prop} (wf : WellFounded r)
    (rank : S → T) (decreases : ∀ {s i t}, M.exec s i t → r (rank t) (rank s)) :
    M.Terminates := by
  apply Subrelation.wf _ (InvImage.wf rank wf)
  rintro t s ⟨i, h⟩
  exact decreases h

/-- Local coverage suffices: for any smaller target, one instruction can
reach it or leave it strictly below the next state. Induct on execution,
so no well-foundedness of the symbol order is assumed here. -/
theorem steps_of_cover (h : M.Terminates) {lt : S → S → Prop}
    (cover : ∀ {a b}, lt a b → ∃ c, M.Step c b ∧ (a = c ∨ lt a c))
    {a b : S} (hab : lt a b) : M.Steps a b := by
  induction b using h.induction with
  | h b ih =>
    obtain ⟨c, step, eq | smaller⟩ := cover hab
    · subst c
      exact .single step
    · exact .tail (ih c step smaller) step

/-- Transfer VM termination back to a symbol relation only when every
strict comparison is implemented by a nonempty run. -/
theorem wellFounded_of_simulation (h : M.Terminates) {lt : T → T → Prop}
    (encode : T → S)
    (simulate : ∀ {a b}, lt a b → M.Steps (encode a) (encode b)) :
    WellFounded lt :=
  Subrelation.wf (fun hab => simulate hab) (InvImage.wf encode h.transGen)

/-- No infinite trace, even if a different instruction is chosen at each step. -/
theorem no_infinite_run (h : M.Terminates) (run : Nat → S) :
    ¬ ∀ n, M.Step (run (n + 1)) (run n) := by
  intro steps
  suffices ∀ s, ∀ n, run n = s → False from this (run 0) 0 rfl
  intro s
  induction s using h.induction with
  | h s ih =>
    rintro n rfl
    exact ih _ (steps n) (n + 1) rfl

end VM
end Googology
