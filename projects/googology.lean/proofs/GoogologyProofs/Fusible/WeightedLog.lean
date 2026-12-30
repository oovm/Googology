module

public import GoogologyProofs.Fusible.Ladder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Logarithmic coordinates for a weighted step, including a ternary example. -/

@[expose] public noncomputable section
namespace Googology.Fusible.Weighted

variable {a k b c x y : ℝ}

def LogRule (a k b c : ℝ) (q : ℝ → ℝ) : Prop :=
  (∀ x < 0, q x = -Real.logb b (-x)) ∧
    ∀ x, 0 ≤ x → q x = c + q (x - k * b ^ (-q (x-a)))

variable (ha : 0 < a) (hk : 0 < k) (hb : 1 < b)

def logValue (c x : ℝ) : ℝ :=
  -Real.logb b (value ha hk (Real.rpow_pos_of_pos (zero_lt_one.trans hb) (-c)) x)

theorem decode (c x : ℝ) : b ^ (-logValue ha hk hb c x) =
    value ha hk (Real.rpow_pos_of_pos (zero_lt_one.trans hb) (-c)) x := by
  have hr := Real.rpow_pos_of_pos (zero_lt_one.trans hb) (-c)
  rw [logValue,neg_neg,Real.rpow_logb (zero_lt_one.trans hb) hb.ne' ((eval ha hk hr x).pos hr)]

theorem log_rule (c : ℝ) : LogRule a k b c (logValue ha hk hb c) := by
  have hb₀ := zero_lt_one.trans hb
  have hr := Real.rpow_pos_of_pos hb₀ (-c)
  constructor
  · intro x hx; rw [logValue,neg ha hk hr hx]
  intro x hx
  rw [decode,logValue,step ha hk hr hx,Real.logb_mul hr.ne' ((eval ha hk hr _).pos hr).ne',
    Real.logb_rpow hb₀ hb.ne',logValue]
  ring

include hb in
theorem LogRule.of_eval {q : ℝ → ℝ} (rule : LogRule a k b c q)
    (e : Eval a k (b ^ (-c)) x y) : q x = -Real.logb b y := by
  have hb₀ := zero_lt_one.trans hb
  have hr := Real.rpow_pos_of_pos hb₀ (-c)
  induction e with
  | neg hx => exact rule.1 _ hx
  | step hx l m il ir =>
    rw [rule.2 _ hx,il,neg_neg,Real.rpow_logb hb₀ hb.ne' (l.pos hr),ir,
      Real.logb_mul hr.ne' (m.pos hr).ne',Real.logb_rpow hb₀ hb.ne']
    ring

include ha hk hb in
theorem log_unique (c : ℝ) : ∃! q, LogRule a k b c q := by
  refine ⟨_,log_rule ha hk hb c,fun q rule => ?_⟩
  funext x
  exact rule.of_eval hb (eval ha hk (Real.rpow_pos_of_pos (zero_lt_one.trans hb) (-c)) x)

theorem log_isGap_iff (c : ℝ) : IsGap (fun t => b ^ (-logValue ha hk hb c t)) ↔
    c = Real.logb b (1+k) := by
  have pos := zero_lt_one.trans hb
  have pk := add_pos one_pos hk
  simp_rw [decode, isGap_iff ha hk (Real.rpow_pos_of_pos pos (-c))]
  rw [Real.rpow_neg pos.le,inv_mul_eq_one₀ (Real.rpow_pos_of_pos pos c).ne']
  exact (Real.logb_eq_iff_rpow_eq pos hb.ne' pk).symm.trans eq_comm

theorem unit_log (c x : ℝ) : logValue ha one_pos hb c x = Fusible.logValue ha hb c x := by
  rw [logValue, unit_weight, Fusible.logValue]

/-- A different increment-one model: twice the step, base three. -/
def ternary := logValue (a := 1) (k := 2) (b := 3) one_pos (by norm_num) (by norm_num) 1

theorem ternary_rule : LogRule 1 2 3 1 ternary := log_rule _ _ _ _

theorem ternary_gap : IsGap (fun x => (3:ℝ) ^ (-ternary x)) := by
  apply (log_isGap_iff (a := 1) (k := 2) (b := 3) one_pos (by norm_num) (by norm_num) 1).mpr
  rw [show (1:ℝ)+2 = 3 by norm_num,Real.logb_self_eq_one (by norm_num)]

/-- At every rung, the log value increases by one; the initial offset is log₃(3/2). -/
theorem ternary_rung (n : ℕ) : ternary (1-(1/3)^n) = n+1-Real.logb 3 2 := by
  have ht : (3:ℝ)^(-(1:ℝ)) = 1/3 := by rw [Real.rpow_neg_one,one_div]
  have hr := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) (-(1:ℝ))
  have s := rung_step (a := 1) (k := 2) one_pos (by norm_num) hr (by rw [ht]; norm_num) n
  have rn : ∀ j, rung 1 ((3:ℝ)^(-(1:ℝ))) j = 1-(1/3)^j := by intro j; rw [rung,ht,one_mul]
  rw [rn,rn] at s
  have e : value (a := 1) (k := 2) one_pos (by norm_num) hr (1-(1/3)^n) =
      2 / (3:ℝ)^(n+1) := by
    rw [show 2 / (3:ℝ)^(n+1) = 2*(1/3)^(n+1) by rw [one_div_pow]; ring]
    rw [pow_succ] at s ⊢; linarith
  unfold ternary logValue
  rw [e,Real.logb_div (by norm_num) (by positivity),Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 3)]
  push_cast; ring

end Googology.Fusible.Weighted
