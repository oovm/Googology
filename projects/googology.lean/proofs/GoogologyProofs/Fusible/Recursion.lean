module

public import GoogologyProofs.Fusible.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite evaluations for a delay a and output multiplier r. No fuel or default output. -/

@[expose] public noncomputable section
namespace Googology.Fusible

inductive Eval (a r : ℝ) : ℝ → ℝ → Prop
  | neg {x} (hx : x < 0) : Eval a r x (-x)
  | step {x u v} (hx : 0 ≤ x) (left : Eval a r (x - a) u)
      (right : Eval a r (x - u) v) : Eval a r x (r * v)

variable {a r x y : ℝ}

theorem Eval.unique (e : Eval a r x y) {w} (e' : Eval a r x w) : y = w := by
  induction e generalizing w with
  | neg hx => cases e' with
    | neg => rfl
    | step h => exact (hx.not_ge h).elim
  | step hx _ _ il ir => cases e' with
    | neg h => exact (h.not_ge hx).elim
    | step _ l' r' =>
      cases il l'
      rw [ir r']

theorem Eval.pos (hr : 0 < r) (e : Eval a r x y) : 0 < y := by
  induction e with
  | neg h => exact neg_pos.mpr h
  | step _ _ _ _ ih => exact mul_pos hr ih

/-- The same finite computation works just to the right. The two recursive inputs
move by t and (1 + k)t respectively, where -k is the left child's slope. -/
theorem Eval.right_affine (hr : 0 < r) (e : Eval a r x y) :
    ∃ k > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < ε → Eval a r (x+t) (y-k*t) := by
  induction e with
  | @neg x hx =>
    refine ⟨1, one_pos, -x, neg_pos.mpr hx, fun t _ ht => ?_⟩
    rw [show -x - 1*t = -(x+t) by ring]
    exact .neg (by linarith)
  | @step x u v hx _ _ il ir =>
    obtain ⟨k, hk, d, hd, L⟩ := il
    obtain ⟨j, hj, b, hb, R⟩ := ir
    have hp : 0 < 1+k := add_pos one_pos hk
    refine ⟨r*j*(1+k), mul_pos (mul_pos hr hj) hp, min d (b/(1+k)),
      lt_min hd (div_pos hb hp), fun t ht h => ?_⟩
    obtain ⟨hd', hb'⟩ := lt_min_iff.mp h
    have l := L t ht hd'
    have m := R ((1+k)*t) (mul_nonneg hp.le ht) (by
      rw [mul_comm]; exact (lt_div_iff₀ hp).mp hb')
    rw [show x-a+t = x+t-a by ring] at l
    rw [show x-u+(1+k)*t = x+t-(u-k*t) by ring] at m
    rw [show r*v-r*j*(1+k)*t = r*(v-j*((1+k)*t)) by ring]
    exact .step (add_nonneg hx ht) l m

theorem eval_total (ha : 0 < a) (hr : 0 < r) (x : ℝ) : ∃ y, Eval a r x y := by
  apply rightInduction (P := fun z => ∃ w, Eval a r z w) (fun _ h => ⟨_, .neg h⟩) _ x
  intro z hz ih
  obtain ⟨u, l⟩ := ih (z-a) (sub_lt_self _ ha)
  obtain ⟨v, m⟩ := ih (z-u) (sub_lt_self _ (l.pos hr))
  obtain ⟨k, _, d, hd, locally⟩ := (Eval.step hz l m).right_affine hr
  refine ⟨z+d, by linarith, fun w hw hw' => ⟨r*v-k*(w-z), ?_⟩⟩
  simpa only [add_sub_cancel] using locally (w-z) (by linarith) (by linarith)

/-- The value is selected only after termination; uniqueness makes the choice immaterial. -/
def value (ha : 0 < a) (hr : 0 < r) (x : ℝ) : ℝ := (eval_total ha hr x).choose

theorem eval_value (ha : 0 < a) (hr : 0 < r) (x : ℝ) : Eval a r x (value ha hr x) :=
  (eval_total ha hr x).choose_spec

theorem value_neg (ha : 0 < a) (hr : 0 < r) (hx : x < 0) : value ha hr x = -x :=
  (eval_value ha hr x).unique (.neg hx)

theorem value_step (ha : 0 < a) (hr : 0 < r) (hx : 0 ≤ x) :
    value ha hr x = r * value ha hr (x - value ha hr (x-a)) :=
  (eval_value ha hr x).unique (.step hx (eval_value ha hr _) (eval_value ha hr _))

/-- Scaling the delay and all distances transports the evaluation tree. -/
theorem Eval.scale {c : ℝ} (hc : 0 < c) (e : Eval a r x y) :
    Eval (c*a) r (c*x) (c*y) := by
  induction e with
  | neg h => rw [mul_neg]; exact .neg (mul_neg_of_pos_of_neg hc h)
  | step hx _ _ il ir =>
    rw [mul_sub] at il ir
    rw [mul_left_comm]
    exact .step (mul_nonneg hc.le hx) il ir

theorem value_scale (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    value ha hr x = a * value (a := 1) one_pos hr (x / a) := by
  have h := (eval_value (a := 1) one_pos hr (x/a)).scale ha
  rw [mul_one, mul_div_cancel₀ _ ha.ne'] at h
  exact (eval_value ha hr x).unique h

/-- The original tame recursion (Erickson–Nivasch–Xu's M). -/
def f := value (a := 1) (r := 1/2) one_pos (by norm_num)

theorem eval_f (x : ℝ) : Eval 1 (1/2) x (f x) := eval_value _ _ _

end Googology.Fusible
