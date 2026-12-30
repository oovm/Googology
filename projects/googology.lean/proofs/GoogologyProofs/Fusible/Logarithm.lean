module

public import GoogologyProofs.Fusible.Recursion
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Logarithmic coordinates. The recurrence specifies the function independently
of the formula used to construct it. -/

@[expose] public noncomputable section
namespace Googology.Fusible

variable {a b c x : ℝ}

/-- Shift a, base b, increment c. -/
def LogRule (a b c : ℝ) (q : ℝ → ℝ) : Prop :=
  (∀ x < 0, q x = -Real.logb b (-x)) ∧
  ∀ x, 0 ≤ x → q x = c + q (x - b ^ (-q (x-a)))

def logValue (ha : 0 < a) (hb : 1 < b) (c x : ℝ) : ℝ :=
  -Real.logb b (value ha (Real.rpow_pos_of_pos (zero_lt_one.trans hb) (-c)) x)

theorem decode (ha : 0 < a) (hb : 1 < b) (c x : ℝ) :
    b ^ (-logValue ha hb c x) = value ha (Real.rpow_pos_of_pos (zero_lt_one.trans hb) (-c)) x := by
  rw [logValue, neg_neg, Real.rpow_logb (zero_lt_one.trans hb) hb.ne']
  exact (eval_value _ _ _).pos (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _)

theorem logRule (ha : 0 < a) (hb : 1 < b) (c : ℝ) : LogRule a b c (logValue ha hb c) := by
  have hb₀ := zero_lt_one.trans hb
  have hr := Real.rpow_pos_of_pos hb₀ (-c)
  constructor
  · intro x hx
    rw [logValue, value_neg ha hr hx]
  intro x hx
  rw [decode, logValue, value_step ha hr hx, Real.logb_mul hr.ne'
    ((eval_value ha hr _).pos hr).ne', Real.logb_rpow hb₀ hb.ne', logValue]
  ring

/-- Even a function specified only by the equations agrees with every finite evaluation. -/
theorem LogRule.of_eval {q : ℝ → ℝ} (h : LogRule a b c q) (hb : 1 < b) {y : ℝ}
    (e : Eval a (b ^ (-c)) x y) : q x = -Real.logb b y := by
  have hb₀ := zero_lt_one.trans hb
  have hr := Real.rpow_pos_of_pos hb₀ (-c)
  induction e with
  | neg hx => exact h.1 _ hx
  | step hx l m il ir =>
    rw [h.2 _ hx, il, neg_neg, Real.rpow_logb hb₀ hb.ne' (l.pos hr), ir,
      Real.logb_mul hr.ne' (m.pos hr).ne', Real.logb_rpow hb₀ hb.ne']
    ring

theorem logRule_unique (ha : 0 < a) (hb : 1 < b) (c : ℝ) : ∃! q, LogRule a b c q := by
  refine ⟨logValue ha hb c, logRule ha hb c, fun q h => ?_⟩
  funext x
  exact h.of_eval hb (eval_value ha (Real.rpow_pos_of_pos (zero_lt_one.trans hb) (-c)) x)

/-- The half-unit logarithmic variant. -/
def p := logValue (a := 1/2) (b := 2) (by norm_num) (by norm_num) 1

theorem p_rule : LogRule (1/2) 2 1 p := logRule _ _ _

theorem p_step (hx : 0 ≤ x) : p x = 1 + p (x - (2 : ℝ) ^ (-p (x-1/2))) :=
  p_rule.2 x hx

theorem p_eq (x : ℝ) : p x = 1 - Real.logb 2 (f (2*x)) := by
  have e := (eval_f (2*x)).scale (c := 1/2) (by norm_num)
  rw [mul_one, show (1:ℝ)/2*(2*x) = x by ring] at e
  have ht : (2:ℝ) ^ (-(1:ℝ)) = 1/2 := by rw [Real.rpow_neg_one, one_div]
  have e' : Eval (1/2) ((2:ℝ) ^ (-(1:ℝ))) x ((2:ℝ) ^ (-(1:ℝ)) * f (2*x)) := by
    rw [ht]; exact e
  rw [p_rule.of_eval (by norm_num) e', Real.logb_mul
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).ne'
    ((eval_f _).pos (by norm_num)).ne', Real.logb_rpow (by norm_num) (by norm_num)]
  ring

end Googology.Fusible
