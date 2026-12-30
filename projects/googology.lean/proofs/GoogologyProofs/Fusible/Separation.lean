module

public import GoogologyProofs.Fusible.Tame
public import GoogologyProofs.Fusible.Logarithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Explicit dyadic computations. Every rewrite uses a proved real equation. -/

public section
namespace Googology.Fusible

theorem f_zero : f 0 = 1/2 := by
  rw [f_step le_rfl]; norm_num [f_neg]

theorem f_half : f (1/2) = 1/4 := by
  rw [f_step (by norm_num)]; norm_num [f_neg, f_zero]

theorem f_one : f 1 = 1/8 := by
  rw [f_step (by norm_num)]; norm_num [f_zero, f_half]

private theorem row : f (15/8) = 1/512 ∧ f (31/16) = 1/2048 := by
  have a : f (1/4) = 1/4 := by rw [f_step (by norm_num)]; norm_num [f_neg]
  have b : f (3/4) = 1/8 := by rw [f_step (by norm_num)]; norm_num [f_neg, f_half]
  have c : f (5/8) = 1/8 := by rw [f_step (by norm_num)]; norm_num [f_neg, a]
  have d : f (7/8) = 1/16 := by rw [f_step (by norm_num)]; norm_num [f_neg, b]
  have e : f (13/16) = 1/16 := by rw [f_step (by norm_num)]; norm_num [f_neg, c]
  have g : f (5/4) = 1/16 := by rw [f_step (by norm_num)]; norm_num [a, f_one]
  have h : f (3/2) = 1/32 := by rw [f_step (by norm_num)]; norm_num [f_half, g]
  have i : f (13/8) = 1/64 := by rw [f_step (by norm_num)]; norm_num [c, h]
  have j : f (7/4) = 1/128 := by rw [f_step (by norm_num)]; norm_num [b, i]
  have k : f (29/16) = 1/256 := by rw [f_step (by norm_num)]; norm_num [e, j]
  have l : f (15/8) = 1/512 := by rw [f_step (by norm_num)]; norm_num [d, k]
  have m : f (15/16) = 1/32 := by rw [f_step (by norm_num)]; norm_num [f_neg, d]
  have n : f (29/32) = 1/32 := by rw [f_step (by norm_num)]; norm_num [f_neg, e]
  have o : f (61/32) = 1/1024 := by rw [f_step (by norm_num)]; norm_num [n, l]
  exact ⟨l, by rw [f_step (by norm_num)]; norm_num [m, o]⟩

theorem f_two : f 2 = 1/1024 := by
  rw [f_step (by norm_num)]; norm_num [f_one, row.1]

theorem f_counterexample : f (33/16) = 1/2048 := by
  have a : f (1/16) = 7/16 := by rw [f_step (by norm_num)]; norm_num [f_neg]
  have b : f (5/8) = 1/8 := by
    have c : f (1/4) = 1/4 := by rw [f_step (by norm_num)]; norm_num [f_neg]
    rw [f_step (by norm_num)]; norm_num [f_neg, c]
  have d : f (17/16) = 1/16 := by rw [f_step (by norm_num)]; norm_num [a, b]
  rw [f_step (by norm_num)]; norm_num [d, f_two]

/-- A concrete legal fusion beats the tame candidate. -/
theorem wild_mem : (8449/4096 : ℝ) ∈ numbers := by
  have b := tame_mem (31/16)
  rw [row.2] at b
  have half := tame_mem 0
  rw [f_zero] at half
  have v := tame_mem (1/2)
  rw [f_half] at v
  have t := fuse_mem zero_mem v (by norm_num)
  have j := fuse_mem half t (by unfold fuse; norm_num)
  convert fuse_mem j b (by unfold fuse; norm_num) using 1
  norm_num [fuse]

theorem separation : gap (33/16) ≤ 1/4096 ∧ gap (33/16) < f (33/16) := by
  have h := gap_le (x := 33/16) wild_mem (by norm_num)
  rw [f_counterexample]
  constructor <;> linarith

private theorem p_at {n : ℕ} {x : ℝ} (h : f (2*x) = 1/2^n) : p x = 1+n := by
  rw [p_eq, h, one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  simp

theorem p_zero : p 0 = 2 := by
  convert p_at (n := 1) (x := 0) (by norm_num [f_zero]) using 1
  norm_num

theorem p_half : p (1/2) = 4 := by
  convert p_at (n := 3) (x := 1/2) (by norm_num [f_one]) using 1
  norm_num

theorem p_one : p 1 = 11 := by
  convert p_at (n := 10) (x := 1) (by norm_num [f_two]) using 1
  norm_num

end Googology.Fusible
