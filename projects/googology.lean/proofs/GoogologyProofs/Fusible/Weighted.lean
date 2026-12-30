module

public import GoogologyProofs.Fusible.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! With a weighted step k*u, a different output multiplier can preserve the
strict-successor interpretation. All parameters below are real. -/

@[expose] public noncomputable section
namespace Googology.Fusible.Weighted

inductive Eval (a k r : ℝ) : ℝ → ℝ → Prop
  | neg {x} (hx : x < 0) : Eval a k r x (-x)
  | step {x u v} (hx : 0 ≤ x) (left : Eval a k r (x-a) u)
      (right : Eval a k r (x-k*u) v) : Eval a k r x (r*v)

variable {a k r x y : ℝ}

theorem Eval.unique (e : Eval a k r x y) {w} (m : Eval a k r x w) : y = w := by
  induction e generalizing w with
  | neg hx => cases m with
    | neg => rfl
    | step h => exact (hx.not_ge h).elim
  | step hx _ _ il ir => cases m with
    | neg h => exact (h.not_ge hx).elim
    | step _ l d => cases il l; rw [ir d]

theorem Eval.pos (hr : 0 < r) (e : Eval a k r x y) : 0 < y := by
  induction e with
  | neg h => exact neg_pos.mpr h
  | step _ _ _ _ ih => exact mul_pos hr ih

theorem Eval.right_affine (hk : 0 < k) (hr : 0 < r) (e : Eval a k r x y) :
    ∃ s > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < ε → Eval a k r (x+t) (y-s*t) := by
  induction e with
  | @neg x hx =>
    refine ⟨1, one_pos, -x, neg_pos.mpr hx, fun t _ ht => ?_⟩
    rw [show -x - 1*t = -(x+t) by ring]
    exact .neg (by linarith)
  | @step x u v hx _ _ il ir =>
    obtain ⟨s, hs, d, hd, L⟩ := il
    obtain ⟨j, hj, b, hb, R⟩ := ir
    have hp : 0 < 1+k*s := add_pos one_pos (mul_pos hk hs)
    refine ⟨r*j*(1+k*s), mul_pos (mul_pos hr hj) hp, min d (b/(1+k*s)),
      lt_min hd (div_pos hb hp), fun t ht h => ?_⟩
    obtain ⟨hd',hb'⟩ := lt_min_iff.mp h
    have l := L t ht hd'
    have m := R ((1+k*s)*t) (mul_nonneg hp.le ht) (by
      rw [mul_comm]; exact (lt_div_iff₀ hp).mp hb')
    rw [show x-a+t = x+t-a by ring] at l
    rw [show x-k*u+(1+k*s)*t = x+t-k*(u-s*t) by ring] at m
    rw [show r*v-r*j*(1+k*s)*t = r*(v-j*((1+k*s)*t)) by ring]
    exact .step (add_nonneg hx ht) l m

variable (ha : 0 < a) (hk : 0 < k) (hr : 0 < r)

include ha hk hr in
theorem total (x : ℝ) : ∃ y, Eval a k r x y := by
  apply rightInduction (P := fun z => ∃ w, Eval a k r z w) (fun _ h => ⟨_, .neg h⟩) _ x
  intro z hz ih
  obtain ⟨u,l⟩ := ih (z-a) (sub_lt_self _ ha)
  obtain ⟨v,m⟩ := ih (z-k*u) (sub_lt_self _ (mul_pos hk (l.pos hr)))
  obtain ⟨s,_,d,hd,loc⟩ := (Eval.step hz l m).right_affine hk hr
  refine ⟨z+d, by linarith, fun w hw hw' => ⟨r*v-s*(w-z), ?_⟩⟩
  simpa only [add_sub_cancel] using loc (w-z) (by linarith) (by linarith)

def value (x : ℝ) : ℝ := (total ha hk hr x).choose

theorem eval (x : ℝ) : Eval a k r x (value ha hk hr x) := (total ha hk hr x).choose_spec

theorem neg (hx : x < 0) : value ha hk hr x = -x := (eval ha hk hr x).unique (.neg hx)

theorem step (hx : 0 ≤ x) : value ha hk hr x = r * value ha hk hr
    (x-k*value ha hk hr (x-a)) := (eval ha hk hr x).unique (.step hx (eval ha hk hr _) (eval ha hk hr _))

theorem unit_weight (x : ℝ) : value ha one_pos hr x = Fusible.value ha hr x := by
  suffices ∀ {u v}, Fusible.Eval a r u v → Eval a 1 r u v from
    (eval ha one_pos hr x).unique (this (eval_value ha hr x))
  intro u v e
  induction e with
  | neg h => exact .neg h
  | step h _ _ il ir => exact .step h il (by rw [one_mul]; exact ir)

theorem first (hx : 0 ≤ x) (l : x < a) (t : (1+k)*x < k*a) :
    value ha hk hr x = r*(k*a-(1+k)*x) := by
  rw [step ha hk hr hx, neg ha hk hr (by linarith : x-a < 0), neg ha hk hr (by linarith)]
  ring

theorem necessary (g : IsGap (value ha hk hr)) : r*(1+k) = 1 := by
  have pos := mul_pos hk ha
  have h0 : value ha hk hr 0 = r*(k*a) := by
    rw [first ha hk hr le_rfl ha (by simpa)]; ring
  have hp := add_pos one_pos hk
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min (lt_min ha (div_pos pos hp)) (mul_pos hr pos))
  obtain ⟨left,right⟩ := lt_min_iff.mp lt
  obtain ⟨ta,tk⟩ := lt_min_iff.mp left
  have eq := g.interval ht.le (by rw [h0,zero_add]; exact right)
  rw [h0,first ha hk hr ht.le ta (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp tk)] at eq
  apply (mul_right_cancel₀ ht.ne' : ∀ {u v : ℝ}, u*t = v*t → u = v)
  linarith

private def Stable (d : ℝ → ℝ) (x u : ℝ) := ∀ t : ℝ, 0 ≤ t → t < u → d (x+t) = u-t

/-- The right query has moved left by k*u. At its preceding query, either
that much space is available in a single gap, or the preceding gap is smaller. -/
private theorem stable (bal : r*(1+k) = 1) (e : Eval a k r x y) :
    Stable (value ha hk hr) x y ∧
    (0 ≤ x → Stable (value ha hk hr) (x-a) (value ha hk hr (x-a)) ∧ y < value ha hk hr (x-a)) := by
  induction e with
  | @neg x hx =>
    refine ⟨?_,fun h => (hx.not_ge h).elim⟩
    intro t _ ht; rw [neg ha hk hr (by linarith)]; ring
  | @step x u v hx l m il ir =>
    have hu := l.pos hr
    have ku := mul_pos hk hu
    have eu := (eval ha hk hr _).unique l
    have ev := (eval ha hk hr _).unique m
    have lt : v < (1+k)*u := by
      by_cases h : x-k*u < 0
      · rw [neg ha hk hr h] at ev; linarith
      obtain ⟨stay,small⟩ := ir.2 (le_of_not_gt h)
      by_cases hi : k*u < value ha hk hr (x-k*u-a)
      · have eq := stay (k*u) ku.le hi
        rw [show x-k*u-a+k*u = x-a by ring, eu] at eq
        linarith
      linarith
    have shrink : r*v < u := by
      calc
        _ < r*((1+k)*u) := mul_lt_mul_of_pos_left lt hr
        _ = u := by rw [← mul_assoc,bal,one_mul]
    refine ⟨?_, by intro _; rw [eu]; exact ⟨il.1,shrink⟩⟩
    intro t ht ht'
    have ht'' : (1+k)*t < v := by
      apply (mul_lt_mul_iff_right₀ hr).mp
      rwa [← mul_assoc,bal,one_mul]
    rw [step ha hk hr (add_nonneg hx ht),show x+t-a = x-a+t by ring,
      il.1 t ht (ht'.trans shrink),show x+t-k*(u-t) = x-k*u+(1+k)*t by ring,
      ir.1 _ (mul_nonneg (add_pos one_pos hk).le ht) ht'',mul_sub,← mul_assoc,bal,one_mul]

theorem interval (bal : r*(1+k) = 1) (hy : 0 ≤ y) (lt : y < value ha hk hr x) :
    value ha hk hr (x+y) = value ha hk hr x - y :=
  (stable ha hk hr bal (eval ha hk hr x)).1 _ hy lt

theorem shrink (bal : r*(1+k) = 1) (hx : 0 ≤ x) :
    value ha hk hr x < value ha hk hr (x-a) :=
  ((stable ha hk hr bal (eval ha hk hr x)).2 hx).2

/-- Include all cuts not skipped by a jump, so limit points are retained. -/
def points : Set ℝ := {z | ∀ t < z, t + value ha hk hr t ≤ z}

theorem successor_spec (bal : r*(1+k) = 1) (x : ℝ) :
    IsLeast {z | z ∈ points ha hk hr ∧ x < z} (x + value ha hk hr x) := by
  have pos := (eval ha hk hr x).pos hr
  refine ⟨⟨?_,lt_add_of_pos_right _ pos⟩,fun _ hz => hz.1 x hz.2⟩
  intro t ht
  rcases le_total x t with le | le
  · have e := interval ha hk hr bal (x := x) (y := t-x) (by linarith) (by linarith)
    rw [add_sub_cancel] at e; linarith
  by_cases low : t + value ha hk hr t ≤ x
  · linarith
  have e := interval ha hk hr bal (x := t) (y := x-t) (by linarith) (by linarith)
  rw [add_sub_cancel] at e; linarith

theorem isGap_iff : IsGap (value ha hk hr) ↔ r*(1+k) = 1 :=
  ⟨necessary ha hk hr,fun h => ⟨_,successor_spec ha hk hr h⟩⟩

end Googology.Fusible.Weighted
