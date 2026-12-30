module

public import GoogologyProofs.Fusible.Meek
public import GoogologyProofs.Fusible.Ladder
public import GoogologyProofs.Fusible.Successors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An entire interval of agreement, including its dyadic breakpoints.
The result for Xu's corrected recurrence does not assume totality. -/

@[expose] public noncomputable section
namespace Googology.Fusible

private theorem zero_highest : Highest 0 0 := by
  refine ⟨.leaf, ?_⟩
  intro h e
  change Rep 0 h at e
  by_contra! pos
  obtain ⟨k,m,_⟩ := e.down pos
  have t := nonneg (show 0-tick h ∈ numbers from ⟨k,m⟩)
  linarith [tick_pos h]

theorem first_interval {x : ℝ} {n : ℕ} (lo : 1-tick n ≤ x) (hi : x < 1-tick (n+1)) :
    gap x = 1-tick (n+1)-x ∧ f x = 1-tick (n+1)-x := by
  have g := zero_highest.iterate n
  simp only [zero_add, show tick 0 = 1 by norm_num [tick]] at g
  rw [g.2] at g
  have e : successor (1-tick n) = 1-tick (n+1) := by
    rw [g.1.succ_eq, tick_step]; ring
  have u := gap_interval lo (hi.trans_eq e.symm)
  have v := Weighted.rung_step (a := 1) (k := 1) (r := 1/2) one_pos one_pos
    (by norm_num) (by norm_num) n
  rw [Weighted.unit_weight] at v
  simp only [Weighted.rung, one_mul] at v
  change 1 - tick n + f (1 - tick n) = 1 - tick (n+1) at v
  have a := f_interval (x := 1-tick n) (y := x-(1-tick n)) (by linarith) (by linarith)
  rw [add_sub_cancel] at a
  rw [show gap (1-tick n) = 1-tick (n+1)-(1-tick n) by rw [gap,e]] at u
  constructor <;> linarith

namespace Meek

/-- The second argument is strictly negative even at the left endpoint. -/
theorem below_one {x : ℚ} (hx : 0 ≤ x) (lt : x < 1) :
    Eval x (1 - 2 ^ (Int.clog 2 (1-x) - 1) - x) := by
  have pos : 0 < 1-x := by linarith
  have low := Int.zpow_pred_clog_lt_self (by decide : 1 < 2) pos
  norm_num only [Nat.cast_ofNat] at low
  rw [zpow_sub₀ (by norm_num : (2:ℚ) ≠ 0),zpow_one] at low ⊢
  have eq : next x (1-x) = 2*x-2 + 2 ^ Int.clog 2 (1-x) := by
    rw [next,show x-1+(1-x) = 0 by ring, Rat.den_zero]; push_cast; ring
  have l : Eval (x-1) (1-x) := by rw [show 1-x = -(x-1) by ring]; exact .neg (by linarith)
  have m := Eval.step hx l (Eval.neg (show next x (1-x) < 0 by rw [eq]; linarith))
  rw [eq] at m
  convert m using 1; ring

theorem agreement {x : ℚ} (lt : x < 1) :
    ∃ d : ℚ, Eval x d ∧ gap x = d ∧ f x = d := by
  rcases lt_or_ge x 0 with neg | hx
  · have low : (x:ℝ) < 0 := by exact_mod_cast neg
    have s : successor x = 0 := (Fusible.successor_spec x).unique
      ⟨⟨zero_mem,low⟩, fun _ h => nonneg h.1⟩
    exact ⟨-x,.neg neg,by rw [gap,s]; push_cast; ring,by rw [f_neg low]; push_cast; rfl⟩
  have pos : 0 < 1-x := by linarith
  have high := Int.self_le_zpow_clog (by decide : 1 < 2) (1-x)
  have low := Int.zpow_pred_clog_lt_self (by decide : 1 < 2) pos
  have b := Int.clog_mono_right (b := 2) pos (by linarith : 1-x ≤ 1)
  rw [Int.clog_one_right] at b
  let n := (-Int.clog 2 (1-x)).toNat
  have eq : Int.clog 2 (1-x) = -(n:ℤ) := by unfold n; omega
  have nextEq : Int.clog 2 (1-x) - 1 = -((n+1:ℕ):ℤ) := by omega
  refine ⟨_,below_one hx lt, ?_⟩
  rw [eq] at high
  rw [nextEq] at low ⊢
  norm_num only [Nat.cast_ofNat,zpow_neg,zpow_natCast,← inv_pow,← one_div] at low high ⊢
  have up := (Rat.cast_le (K := ℝ)).mpr high
  have down := (Rat.cast_lt (K := ℝ)).mpr low
  push_cast at up down ⊢
  simp only [← one_div_pow] at up down ⊢
  apply first_interval (n := n) (x := x)
  · unfold tick; linarith
  · unfold tick; linarith

end Meek
end Googology.Fusible
