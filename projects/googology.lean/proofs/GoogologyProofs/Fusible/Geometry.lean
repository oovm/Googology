module

public import GoogologyProofs.Fusible.Logarithm
public import GoogologyProofs.Fusible.Tame
public import GoogologyProofs.Fusible.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When is the value of a terminating recurrence actually a distance to a
strict successor? The answer does not depend on the scale a. -/

@[expose] public noncomputable section
namespace Googology.Fusible

variable {a b r c x : ℝ}

/-- Distance to the strict successor in some subset of the real line. -/
def IsGap (d : ℝ → ℝ) := ∃ S : Set ℝ, ∀ t, IsLeast {z | z ∈ S ∧ t < z} (t + d t)

theorem gap_isGap : IsGap gap := by
  refine ⟨numbers, fun t => ?_⟩
  simpa only [gap, add_sub_cancel] using successor_spec t

theorem f_isGap : IsGap f := ⟨tame, tame_successor⟩

theorem IsGap.interval {d : ℝ → ℝ} (g : IsGap d) {x y : ℝ}
    (le : x ≤ y) (lt : y < x+d x) : y+d y = x+d x := by
  obtain ⟨s,h⟩ := g
  exact (h y).unique ⟨⟨(h x).1.1,lt⟩, fun _ hz => (h x).2 ⟨hz.1,le.trans_lt hz.2⟩⟩

theorem IsGap.scale {d : ℝ → ℝ} (g : IsGap d) (ha : 0 < a) :
    IsGap (fun t => a * d (t/a)) := by
  obtain ⟨s,h⟩ := g
  refine ⟨{u | u/a ∈ s}, fun t => ?_⟩
  have spec := h (t/a)
  have eq : (t + a*d (t/a))/a = t/a + d (t/a) := by
    rw [add_div, mul_div_cancel_left₀ _ ha.ne']
  refine ⟨⟨?_, ?_⟩, fun u hu => ?_⟩
  · change (t + a*d (t/a))/a ∈ s
    rw [eq]; exact spec.1.1
  · apply (div_lt_div_iff_of_pos_right ha).mp
    rw [eq]; exact spec.1.2
  apply (div_le_div_iff_of_pos_right ha).mp
  rw [eq]; exact spec.2 ⟨hu.1,(div_lt_div_iff_of_pos_right ha).mpr hu.2⟩

/-- Before a/2 both child inputs are negative, so the slope is exactly -2r. -/
theorem value_first (ha : 0 < a) (hr : 0 < r) (hx : 0 ≤ x) (h : x < a/2) :
    value ha hr x = r*(a-2*x) := by
  rw [value_step ha hr hx, value_neg ha hr (by linarith : x-a < 0),
    value_neg ha hr (by linarith)]
  ring

theorem value_isGap_iff (ha : 0 < a) (hr : 0 < r) : IsGap (value ha hr) ↔ r = 1/2 := by
  constructor
  · intro g
    have h0 : value ha hr 0 = r*a := by
      rw [value_first ha hr le_rfl (by linarith)]; ring
    obtain ⟨t,ht,lt⟩ := exists_between (lt_min (by linarith : 0 < a/2) (mul_pos hr ha))
    obtain ⟨ta,tr⟩ := lt_min_iff.mp lt
    have eq := g.interval ht.le (by rw [h0,zero_add]; exact tr)
    rw [h0,value_first ha hr ht.le ta] at eq
    apply (mul_right_cancel₀ ht.ne' : ∀ {u v : ℝ}, u*t = v*t → u = v)
    linarith
  rintro rfl
  have eq : value ha hr = fun t => a*f (t/a) := funext (value_scale ha hr)
  rw [eq]; exact f_isGap.scale ha

/-- Changing the logarithm base requires changing the increment as well. -/
theorem log_isGap_iff (ha : 0 < a) (hb : 1 < b) (c : ℝ) :
    IsGap (fun t => b ^ (-logValue ha hb c t)) ↔ c = Real.logb b 2 := by
  simp_rw [decode, value_isGap_iff ha (Real.rpow_pos_of_pos (zero_lt_one.trans hb) (-c))]
  rw [Real.rpow_neg (zero_lt_one.trans hb).le, one_div, inv_inj]
  exact (Real.logb_eq_iff_rpow_eq (zero_lt_one.trans hb) hb.ne' (by norm_num)).symm.trans eq_comm

theorem p_isGap : IsGap (fun t => (2:ℝ)^(-p t)) := by
  apply (log_isGap_iff (a := 1/2) (b := 2) (by norm_num) (by norm_num) 1).mpr
  exact (Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)).symm

end Googology.Fusible
