module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A cut argument shared by the order proof and the nested real recursion. -/

public section
namespace Googology.Fusible

/-- A failure cannot first occur at a limit from the right either.
The step must cover a nonempty interval, not just its left endpoint. -/
theorem rightInduction {P : ℝ → Prop} (base : ∀ x < 0, P x)
    (step : ∀ x : ℝ, 0 ≤ x → (∀ y < x, P y) → ∃ b > x, ∀ z, x ≤ z → z < b → P z)
    (x : ℝ) : P x := by
  by_contra hx
  let bad := {y | ¬ P y}
  have ne : bad.Nonempty := ⟨x, hx⟩
  have lb : (0 : ℝ) ∈ lowerBounds bad := by
    intro y hy
    exact le_of_not_gt fun h => hy (base y h)
  have before : ∀ y < sInf bad, P y := by
    intro y hy
    by_contra h
    exact hy.not_ge (csInf_le ⟨0, lb⟩ (show y ∈ bad from h))
  obtain ⟨b, hb, cover⟩ := step (sInf bad) (le_csInf ne lb) before
  obtain ⟨y, hy, lt⟩ := exists_lt_of_csInf_lt ne hb
  exact hy (cover y (csInf_le ⟨0, lb⟩ hy) lt)

end Googology.Fusible
