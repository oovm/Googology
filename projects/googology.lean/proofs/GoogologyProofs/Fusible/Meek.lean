module

public import Mathlib.Data.Int.Log
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

/-! Xu's corrected *distance* recursion on rationals (arXiv:1202.5614, (3)).
No assumption that the resulting subset exhausts all genuine fusible numbers. -/

@[expose] public section
namespace Googology.Fusible.Meek

/-- u is the distance returned at x−1. The denominator belongs to its endpoint. -/
def next (x u : ℚ) : ℚ :=
  x - u - 1 / ((x - 1 + u).den : ℚ) + 2 ^ Int.clog 2 u

inductive Eval : ℚ → ℚ → Prop
  | neg {x} (hx : x < 0) : Eval x (-x)
  | step {x u v} (hx : 0 ≤ x) (left : Eval (x-1) u)
      (right : Eval (next x u) v) : Eval x (v/2)

variable {x y : ℚ}

theorem Eval.unique (e : Eval x y) {z} (d : Eval x z) : y = z := by
  induction e generalizing z with
  | neg hx => cases d with
    | neg => rfl
    | step h => exact (hx.not_ge h).elim
  | step hx _ _ il ir => cases d with
    | neg h => exact (h.not_ge hx).elim
    | step _ l r => cases il l; rw [ir r]

theorem Eval.pos (e : Eval x y) : 0 < y := by
  induction e with
  | neg h => exact neg_pos.mpr h
  | step _ _ _ _ ih => exact half_pos ih

/-- Budget is recursion depth, not an alternative mathematical base case. -/
def run : ℕ → ℚ → Option ℚ
  | 0, _ => none
  | n+1, t => if t < 0 then some (-t) else do
      let u ← run n (t-1)
      let v ← run n (next t u)
      return v/2

theorem run_sound {n : ℕ} (h : run n x = some y) : Eval x y := by
  induction n generalizing x y with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run] at h
    split at h
    · cases h; exact .neg (by assumption)
    next hx =>
      cases l : run n (x-1) with
      | none => simp [l] at h
      | some u =>
        cases r : run n (next x u) with
        | none => simp [l, r] at h
        | some v =>
          simp [l, r] at h
          exact h ▸ Eval.step (le_of_not_gt hx) (ih l) (ih r)

theorem Eval.eventually (e : Eval x y) : ∃ n, ∀ m ≥ n, run m x = some y := by
  induction e with
  | neg h =>
    refine ⟨1, ?_⟩
    rintro (_ | m) hm
    · omega
    simp [run, h]
  | step hx _ _ il ir =>
    obtain ⟨i, l⟩ := il
    obtain ⟨j, r⟩ := ir
    refine ⟨max i j + 1, ?_⟩
    rintro (_ | m) hm
    · omega
    simp [run, hx.not_gt, l m (by omega), r m (by omega)]

/-- The correction changes the second query from 2 to 31/16. -/
theorem counterexample_step : next (33/16) (1/16) = 31/16 := by decide +kernel

theorem counterexample : Eval (33/16) (1/4096) := by
  apply run_sound (n := 12)
  decide +kernel

end Googology.Fusible.Meek
