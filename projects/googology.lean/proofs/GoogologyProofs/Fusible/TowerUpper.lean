module

public import GoogologyProofs.Fusible.Budget
public import GoogologyProofs.Fusible.TowerLower
import Mathlib.Tactic.Ring

/-! The upper side at four. We keep all powers symbolic until the only
remaining comparison is between two small (about 100 bit) integers. -/

@[expose] public section
namespace Googology.Fusible.Dyadic
open Googology.Fusible.Dyadic.Tree

theorem three_budget {B i : ℕ} (hb : 10 ≤ B) (hi : i+5 ≤ B) :
    depth (shift (tree 3) i) ≤ B ^ B := by
  have e := displacement (tree 2) (tree 2) i
  change depth (shift (tree 3) i) + i = depth (tree 3) + jump (tree 2) i at e
  rw [exponent_two,jump_two] at e
  have a := two_bound hi
  have b := Nat.pow_le_pow_right (by omega : 0 < B) (by omega : i+2+1 ≤ B)
  rw [pow_succ] at b
  have d : B ≤ B ^ (i+2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < B) (by omega : 1 ≤ i+2)
  have c := Nat.mul_le_mul_left (B ^ (i+2)) (by omega : 2 ≤ B)
  omega

theorem three_child (i : ℕ) : ∃ q, left (shift (tree 3) i) = pair (chain (i+2)) q := by
  obtain ⟨v,e⟩ := shift_pair (tree 2) (tree 2) i
  change shift (tree 3) i = pair (shift (tree 2) i) v at e
  rw [e,shift_two,left,← shift_two,left_two]; exact ⟨_,rfl⟩

theorem three_charge {B n : ℕ} (hb : 10 ≤ B) (hn : n+5 ≤ B) :
    charge (tree 3) n ≤ weight (tree 3) * 2 ^ (B ^ ((B+B*B+1)*B+2)) := by
  let K := B+B*B
  let V := (B ^ (K+1)) ^ B
  have up : charge (tree 3) n ≤ weight (tree 3) * 2 ^ (n * (V+1)) := by
    apply charge_bound (tree_ne 1)
    intro i hi
    have sm := (depth_left_lt (shift_ne (tree_ne 2) i)).le.trans (three_budget hb (by omega))
    have inp := three_budget hb (by omega : i+1+5 ≤ B)
    obtain ⟨q,e⟩ := three_child i
    change charge (left (shift (tree 3) i)) (depth (shift (tree 3) (i+1))) ≤
        weight (left (shift (tree 3) i)) * 2 ^ V
    change depth (left (shift (tree 3) i)) ≤ B ^ B at sm
    rw [e] at sm ⊢
    have k : B+B*(i+2) ≤ K := Nat.add_le_add_left (Nat.mul_le_mul_left B (by omega)) _
    apply (charge_chain (by omega : 2 ≤ B) (i+2) q _ B (by omega) k sm inp).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega : i+2+1 ≤ B)))
  apply up.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have size : n ≤ B ^ 1 := by rw [pow_one]; omega
  have a := absorb_step (by omega : 2 ≤ B) size (show 1 ≤ V from Nat.pow_pos (Nat.pow_pos (by omega)))
  unfold V K at a
  rw [← pow_mul,← pow_add] at a
  unfold V K; rw [← pow_mul]; exact a

theorem weight_three : weight (tree 3) ≤ 1541023937 := by
  change weight (pair (tree 2) (tree 2)) ≤ _
  rw [weight_pair,show depth (pair (tree 2) (tree 2)) = 10 from exponent_two,
    show depth (tree 2) = 3 from depth_two_shift 0,jump_two,jump_two]
  decide +kernel

/-- Absorb the initial weight and the additive terms into the exponent. -/
theorem budget_total {n B r : ℕ} (hn : n+5 ≤ B) (hw : weight (tree 3) ≤ n)
    (h : charge (tree 3) n ≤ weight (tree 3) * 2 ^ (B ^ r)) (hr : 1 ≤ r) :
    n + 1 + jump (tree 3) n ≤ 2 ^ (B ^ (r+1)) := by
  have hb : B ≤ B ^ r := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < B) hr
  have hx : B ^ r < 2 ^ (B ^ r) := Nat.lt_two_pow_self
  have a := Nat.mul_le_mul_right (2 ^ (B ^ r)) (show weight (tree 3) ≤ 2 ^ (B ^ r) by omega)
  have b := Nat.mul_le_mul_right (2 ^ (B ^ r)) (show 1 ≤ 2 ^ (B ^ r) by omega)
  have z : B ^ r + B ^ r + 1 ≤ B ^ (r+1) := by
    rw [pow_succ]; have := Nat.mul_le_mul_left (B ^ r) (by omega : 3 ≤ B); omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) z)
  rw [pow_succ,pow_add]; unfold charge at h; rw [one_mul] at b; omega

def budgetExponent (B : ℕ) := (B+B*B+1)*B+2+1

theorem M_budget {B : ℕ} (hb : 1541023937+5 ≤ B) : M ≤ 2 ^ (B ^ budgetExponent B) := by
  unfold budgetExponent M
  exact budget_total hb weight_three (three_charge (by omega) hb) (by omega)

theorem M_cap {b x : ℕ} (hb : 1541023937+5 ≤ 2^b)
    (h : b * budgetExponent (2^b) < 2^x) : M < tower 3 x := by
  have u := M_budget hb
  rw [← pow_mul] at u
  exact u.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) h))

theorem M_upper : M < tower 3 98 := M_cap (b := 31) (by decide +kernel) (by decide +kernel)

theorem height_cap {k a b : ℕ} (h : ℕ) (hb : b < tower h a) (ha : a < tower k 1) :
    ∀ j, j = h+k → b < tower j 1 := by
  intro j hj
  rw [hj,tower_add]; exact hb.trans ((tower_mono h) ha)

theorem M_ceiling : M < tower 7 1 :=
  height_cap 3 M_upper (by decide +kernel : 98 < tower 4 1) 7 rfl

theorem denom_lt {x : ℝ} {d h a : ℕ} (hx : f x = tick d) (hd : d < tower h a) :
    1 / f x < (tower (h+1) a : ℝ) := by
  rw [hx,tick,one_div,one_div,inv_pow,inv_inv,tower,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hd

theorem M_floor : tower 3 30 < M := by
  have h : tower 1 30 < 1541023937 := by decide +kernel
  rw [show 3 = 2+1 by rfl, tower_add]
  exact ((tower_mono 2) h).trans M_lower

end Googology.Fusible.Dyadic

namespace Googology.Fusible
open Googology.Fusible.Dyadic

theorem f_four_lower : tick (tower 3 98) < f 4 := (tick_anti M_upper).trans_eq f_four.symm

/-- Four exponentials over 30 and 98 bracket the reciprocal. -/
theorem f_four_tops : (tower 4 30 : ℝ) < 1 / f 4 ∧ 1 / f 4 < (tower 4 98 : ℝ) := by
  constructor
  · rw [f_four,tick,one_div,one_div,inv_pow,inv_inv,tower,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) M_floor
  · exact denom_lt f_four M_upper

/-- The adjacent tetration levels containing the reciprocal of f(4). -/
theorem f_four_bracket : (tower 7 1 : ℝ) < 1 / f 4 ∧ 1 / f 4 < (tower 8 1 : ℝ) :=
  ⟨f_four_denominator, denom_lt f_four M_ceiling⟩

end Googology.Fusible
