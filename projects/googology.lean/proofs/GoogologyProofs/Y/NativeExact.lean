import GoogologyProofs.Y.Native

namespace Googology.Y.Zero.Native
open BM4 Ordinal

/-- An exact schedule, including its empty case and failed continuation
from a terminal state. -/
def Route {α : Type} (M : VM α ℕ) (x : α) : List ℕ → α → Prop
  | [], y => y = x
  | d :: ds, y => ∃ z, M.exec x d z ∧ Route M z ds y

theorem schedule_iff (ds : List ℕ) (x y : State) :
    Route program (showWord x) ds (showWord y) ↔ Route vm x ds y := by
  induction ds generalizing x with
  | nil =>
    change showWord y = showWord x ↔ y = x
    exact ⟨fun h => faithful (congrArg Subtype.val h),congrArg showWord⟩
  | cons d ds ih =>
    rw [Route,Route]
    constructor
    · rintro ⟨v,e,h⟩
      obtain ⟨z,rfl⟩ := onto v
      exact ⟨z,(exec_iff x z d).mp e,(ih z).mp h⟩
    · rintro ⟨z,e,h⟩
      exact ⟨showWord z,(exec_iff x z d).mpr e,(ih z).mpr h⟩

theorem seed_schedule (h : ℕ) (ds : List ℕ) (y : State) :
    Route program (seedTerm h) ds (showWord y) ↔ Route vm (seedAt h) ds y := by
  rw [show seedTerm h = showWord (seedAt h) from Subtype.ext (seed_word h).symm]
  exact schedule_iff _ _ _

noncomputable def dynamicsIso : vm.Steps ≃r program.Steps where
  toEquiv := orderIso.toEquiv
  map_rel_iff' := by
    intro a b
    rw [paths]
    exact orderIso.map_rel_iff

theorem zero_eq_bm4 : type Earlier = type vm.Steps :=
  Ordinal.type_eq.mpr ⟨orderIso.symm⟩

end Googology.Y.Zero.Native
