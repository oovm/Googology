module

public import GoogologyProofs.Fusible.Numbers
public import GoogologyProofs.Fusible.Recursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tame recursion gives a legal upper bound, not necessarily the nearest point.
Compare Erickson, Nivasch and Xu, Lemma 6.3 and Claims 6.4–6.5. -/

@[expose] public noncomputable section
namespace Googology.Fusible

variable {x y : ℝ}

theorem f_pos (x : ℝ) : 0 < f x := (eval_f x).pos (by norm_num)

theorem f_neg (hx : x < 0) : f x = -x := (eval_f x).unique (.neg hx)

theorem f_step (hx : 0 ≤ x) : f x = (1/2) * f (x - f (x-1)) :=
  (eval_f x).unique (.step hx (eval_f _) (eval_f _))

private def Stable (x d : ℝ) := ∀ t : ℝ, 0 ≤ t → t < d → f (x+t) = d-t

private structure Facts (x d : ℝ) : Prop where
  bound : -1 ≤ x → d ≤ 1
  stable : Stable x d
  prev : 0 ≤ x → Stable (x-1) (f (x-1)) ∧ d < f (x-1)
  legal : x+d ∈ numbers

private theorem facts (e : Eval 1 (1/2) x y) : Facts x y := by
  induction e with
  | @neg x h =>
    refine ⟨by intro; linarith, ?_, fun hx => (h.not_ge hx).elim, by simpa using zero_mem⟩
    intro t _ ht
    rw [f_neg (by linarith)]; ring
  | @step x u v hx l m il ir =>
    have hu := l.pos (by norm_num)
    have hv := m.pos (by norm_num)
    have eu := (eval_f _).unique l
    have ev := (eval_f _).unique m
    have le := il.bound (by linarith)
    have lt : v < 2*u := by
      by_cases h : x-u < 0
      · rw [f_neg h] at ev; linarith
      obtain ⟨stay, small⟩ := ir.prev (le_of_not_gt h)
      by_cases hi : u < f (x-u-1)
      · have eq := stay u hu.le hi
        rw [show x-u-1+u = x-1 by ring, eu] at eq
        linarith
      linarith
    refine ⟨fun _ => by linarith, ?_, ?_, ?_⟩
    · intro t ht ht'
      rw [f_step (add_nonneg hx ht), show x+t-1 = x-1+t by ring,
        il.stable t ht (by linarith), show x+t-(u-t) = x-u+2*t by ring,
        ir.stable (2*t) (by linarith) (by linarith)]
      ring
    · intro _; rw [eu]; exact ⟨il.stable, by linarith⟩
    · have h := fuse_mem il.legal ir.legal (abs_lt.mpr ⟨by linarith, by linarith⟩)
      rwa [show x+1/2*v = fuse (x-1+u) (x-u+v) by unfold fuse; ring]

theorem tame_mem (x : ℝ) : x + f x ∈ numbers := (facts (eval_f x)).legal

theorem f_interval (ht : 0 ≤ y) (lt : y < f x) : f (x+y) = f x - y :=
  (facts (eval_f x)).stable y ht lt

theorem gap_le_f (x : ℝ) : gap x ≤ f x := by
  simpa using gap_le (tame_mem x) (lt_add_of_pos_right x (f_pos x))

/-- The tame set as a cut: a genuine point never skipped by the tame recursion.
Taking just the range of the successor map would lose limit points. -/
def tame : Set ℝ := {z | z ∈ numbers ∧ ∀ t < z, t + f t ≤ z}

theorem tame_successor (x : ℝ) : IsLeast {z | z ∈ tame ∧ x < z} (x + f x) := by
  refine ⟨⟨⟨tame_mem x, ?_⟩, lt_add_of_pos_right x (f_pos x)⟩, fun z hz => hz.1.2 x hz.2⟩
  intro t ht
  rcases le_total x t with le | le
  · have e := f_interval (x := x) (y := t-x) (by linarith) (by linarith)
    rw [add_sub_cancel] at e
    linarith
  by_cases small : t+f t ≤ x
  · linarith [f_pos x]
  have e := f_interval (x := t) (y := x-t) (by linarith) (by linarith)
  rw [add_sub_cancel] at e
  linarith

theorem tame_wellFounded : tame.IsWF := wellFounded.mono fun _ h => h.1

end Googology.Fusible
