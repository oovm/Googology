import Mathlib.SetTheory.Ordinal.Basic

/-! A semantic upper bound alone cannot identify the order type: the
range must have no gaps, even inside each principal initial segment. -/

noncomputable section
namespace Googology
open Ordinal
open scoped Ordinal

structure Calibration {A : Type} (r : A → A → Prop) (value : A → Ordinal.{0})
    (bound : Ordinal.{0}) : Prop where
  compare : ∀ a b, r a b ↔ value a < value b
  below : ∀ a, value a < bound
  covers : ∀ x, x < bound → ∃ a, value a = x

namespace Calibration
variable {A : Type} {r : A → A → Prop} [IsWellOrder A r]
    {value : A → Ordinal.{0}} {bound : Ordinal.{0}} (c : Calibration r value bound)
include c

theorem rank (a : A) : typein r a = value a := by
  induction a using (IsWellOrder.wf (α := A) (r := r)).induction with
  | h a ih =>
    apply le_antisymm <;> apply le_of_not_gt
    · intro lt
      obtain ⟨b, hb⟩ := typein_surj r (lt.trans (typein_lt_type r a))
      have ba := (typein_lt_typein r).mp (hb.trans_lt lt)
      exact ((c.compare b a).mp ba).ne ((ih b ba).symm.trans hb)
    · intro lt
      obtain ⟨b, hb⟩ := c.covers _ (lt.trans (c.below a))
      have ba := (c.compare b a).mpr (hb.trans_lt lt)
      exact ((typein_lt_typein r).mpr ba).ne ((ih b ba).trans hb)

theorem orderType : type r = bound := by
  apply le_antisymm <;> apply le_of_not_gt
  · intro lt
    obtain ⟨a, ha⟩ := typein_surj r lt
    exact (c.below a).ne ((c.rank a).symm.trans ha)
  · intro lt
    obtain ⟨a, ha⟩ := c.covers _ lt
    exact (typein_lt_type r a).ne ((c.rank a).trans ha)

end Calibration

end Googology
