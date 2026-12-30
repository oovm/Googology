module

public import GoogologyProofs.Fusible.Limits
public import GoogologyProofs.Fusible.Intervals
public import GoogologyProofs.Fusible.Agreement
public import GoogologyProofs.Fusible.WeightedLog
public import GoogologyProofs.Fusible.Burn
public import GoogologyProofs.Fusible.TowerUpper
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Fusible numbers and recurrences

* Numbers and Height: legal fusion, well-founded order and the exact gap theorem.
* Recursion and Logarithm: finite evaluations on ℝ for arbitrary positive scales,
  and the logarithmic half-delay variant.
* Tame, Separation and Intervals: comparison and a strict, certified separation.
* Closure, Successors and Limits: closedness, predecessors, exact limit criterion.
* Meek and Agreement: corrected rational recursion and agreement below one.
* Geometry, Weighted, Points, Ladder and WeightedLog: the strict-gap criterion,
  the associated closed well-ordered sets and all points below the first limit.
* Burn: finite legal ignition trees with two different rates.
* Dyadic through TowerUpper: the exact integer recurrence at 3–6,
  adjacent tetration levels at 4 and lower bounds on the reciprocals at 5–6.
-/

public section
namespace Googology.Fusible

/-- The three values are established independently. No global equality between
Xu's corrected recursion and the true gap is assumed. -/
theorem three_way : gap (33/16) = 1/4096 ∧ f (33/16) = 1/2048 ∧
    Meek.Eval (33/16) (1/4096) := ⟨gap_counterexample, f_counterexample, Meek.counterexample⟩

/-- The next endpoint in the greedy recursion is exactly twice as far away. -/
theorem twice_gap : f (33/16) = 2 * gap (33/16) := by
  rw [gap_counterexample, f_counterexample]; norm_num

/-- The other checked interval at 2 also has a matching legal upper endpoint. -/
theorem gap_two : gap 2 = 1/1024 := by
  have spec := (successor_spec 2).1
  have lo := Exclusion.sound Exclusion.checked spec.1 (8192,8196)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  norm_num only [Nat.cast_ofNat] at lo
  have lt : 2 < successor 2 := spec.2
  refine le_antisymm ((gap_le_f 2).trans f_two.le) ?_
  unfold gap
  rcases lo with h | h <;> linarith

theorem tame_strict : tame ⊂ numbers := by
  refine ⟨fun _ h => h.1, fun sub => ?_⟩
  have le := (sub wild_mem).2 (33/16) (by norm_num)
  rw [f_counterexample] at le
  norm_num at le

end Googology.Fusible
