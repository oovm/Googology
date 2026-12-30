module

public import GoogologyProofs.Fusible.Growth
public import GoogologyProofs.Fusible.IntegerValues
import Mathlib.Tactic.Linarith

/-! Tower bounds from successive right moves. No expansion of the huge
natural exponents is needed. -/

@[expose] public section
namespace Googology.Fusible.Dyadic
open Googology.Fusible.Dyadic.Tree

theorem jump_exp {p : Tree} (hp : p ≠ leaf) (q : Tree) {n : ℕ} (hn : 0 < n) :
    2 ^ n ≤ jump (pair p q) n := by
  have w (j : ℕ) : 2 ^ j ≤ weight (shift (pair p q) j) := by
    induction j with
    | zero => simp only [shift_zero,weight_pair,pow_zero]; omega
    | succ j ih =>
      have d : 2 ≤ depth (pair p q) := by rw [split_depth]; have := depth_pos hp; omega
      rw [pow_succ]
      exact (Nat.mul_le_mul ih (d.trans (depth_shift_ge _ _))).trans
        ((weight_growth _).2 _ _ rfl hp j)
  cases n with
  | zero => contradiction
  | succ i =>
    specialize w (i+1)
    obtain ⟨v,e⟩ := shift_pair p q i
    rw [shift_succ,e,weight_next,← e,← shift_succ] at w
    rw [jump_step (by simp)]; omega

theorem factor_exp (j : ℕ) : 2 ^ (j+1) ≤ factor (j+1) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [pow_succ, Nat.mul_comm, factor]
    have := Nat.mul_le_mul (by omega : 2 ≤ j+1+1) ih
    omega

theorem three_exp (n : ℕ) : 2 ^ n ≤ depth (shift (tree 3) n) := by
  have e := displacement (tree 2) (tree 2) n
  change depth (shift (tree 3) n) + n = depth (tree 3) + _ at e
  rw [exponent_two,jump_two] at e
  cases n with
  | zero => rw [pow_zero]; omega
  | succ i =>
    rw [jumpTwo] at e
    have ge := jump_ge (tree 2) i
    rw [jump_two] at ge
    have bound := (factor_exp (i+1)).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < i+4))
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ (i+1))).trans bound
    change 2 ^ (i+1) ≤ (i+4) * factor (i+2) at lo
    omega

theorem tree_ne (k : ℕ) : tree (k+1) ≠ leaf := by rw [tree]; simp

theorem tree_gain (k n : ℕ) :
    n+1 + 2 ^ depth (shift (tree (k+3)) (n+1)) ≤ jump (tree (k+3)) (n+1) := by
  have sub : ∃ p q, left (shift (tree (k+3)) n) = pair p q ∧ p ≠ leaf := by
    obtain ⟨v,e⟩ := shift_pair (tree (k+2)) (tree (k+2)) n
    obtain ⟨u,r⟩ := shift_pair (tree (k+1)) (tree (k+1)) n
    obtain ⟨w,s⟩ := shift_pair (tree k) (tree k) n
    change shift (tree (k+3)) n = pair (shift (tree (k+2)) n) v at e
    change shift (tree (k+2)) n = pair (shift (tree (k+1)) n) u at r
    change shift (tree (k+1)) n = pair (shift (tree k) n) w at s
    rw [e,r,s,left]
    exact ⟨_,_,rfl,by rw [left]; simp⟩
  obtain ⟨p,q,h,hp⟩ := sub
  rw [jump_step (tree_ne (k+2)),h]
  exact Nat.add_le_add (Nat.succ_le_succ (jump_ge _ _))
    (jump_exp hp _ (depth_pos (shift_ne (tree_ne (k+2)) _)))

/-- A tower of h twos above a specified top input. -/
def tower : ℕ → ℕ → ℕ
  | 0, a => a
  | h+1, a => 2 ^ tower h a

theorem tower_mono (h : ℕ) : StrictMono (tower h) := by
  induction h with
  | zero => exact fun _ _ h => h
  | succ h ih => exact fun _ _ lt => Nat.pow_lt_pow_right (by decide : 1 < 2) (ih lt)

theorem depth_tower (k n : ℕ) : tower (k+1) (n+1) ≤ depth (shift (tree (k+3)) (n+1)) := by
  induction k with
  | zero => exact three_exp _
  | succ k ih =>
    have e := displacement (tree (k+3)) (tree (k+3)) (n+1)
    change depth (shift (tree (k+1+3)) (n+1)) + (n+1) =
      depth (pair (tree (k+3)) (tree (k+3))) + jump (tree (k+3)) (n+1) at e
    have bound := tree_gain k n
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) ih
    rw [tower]; omega

theorem jump_tower (k : ℕ) {d : ℕ} (hd : 0 < d) :
    tower (k+2) d < d + 1 + jump (tree (k+3)) d := by
  cases d with
  | zero => contradiction
  | succ n =>
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (depth_tower k n)
    have := tree_gain k n
    rw [tower]; omega

theorem M_lower : tower 2 1541023937 < M := jump_tower 0 (by decide : 0 < 1541023937)

theorem N_lower : tower 3 M < N := jump_tower 1 (depth_pos (tree_ne 4) |>.trans_eq exponent_four)

theorem P_lower : tower 4 N < P := jump_tower 2 (depth_pos (tree_ne 5) |>.trans_eq exponent_five)

theorem tower_add (h k a : ℕ) : tower (h+k) a = tower h (tower k a) := by
  induction h with
  | zero => rw [zero_add]; rfl
  | succ h ih => rw [Nat.succ_add,tower,ih]; rfl

theorem height_step {k a b : ℕ} (h : ℕ) (ha : tower k 1 < a) (hb : tower h a < b) :
    ∀ j, j = h+k → tower j 1 < b := by
  intro j hj
  rw [hj,tower_add]; exact ((tower_mono h) ha).trans hb

theorem M_height : tower 6 1 < M := by
  have h : tower 4 1 < 1541023937 := by decide +kernel
  exact height_step 2 h M_lower 6 rfl

theorem N_height : tower 9 1 < N := height_step 3 M_height N_lower 9 rfl

theorem P_height : tower 13 1 < P := height_step 4 N_height P_lower 13 rfl

theorem tick_anti : StrictAnti tick := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [tick_step]; linarith [tick_pos n]

theorem denom_gt {x : ℝ} {d h : ℕ} (hx : f x = tick d) (hd : tower h 1 < d) :
    (tower (h+1) 1 : ℝ) < 1 / f x := by
  rw [hx, tick,one_div,one_div,inv_pow,inv_inv,tower,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hd

end Googology.Fusible.Dyadic

namespace Googology.Fusible
open Googology.Fusible.Dyadic

theorem f_four_upper : f 4 < tick (tower 2 1541023937) := f_four.trans_lt (tick_anti M_lower)
theorem f_five_upper : f 5 < tick (tower 3 M) := f_five.trans_lt (tick_anti N_lower)
theorem f_six_upper : f 6 < tick (tower 4 N) := f_six.trans_lt (tick_anti P_lower)

theorem f_four_denominator : (tower 7 1 : ℝ) < 1 / f 4 := denom_gt f_four M_height
theorem f_five_denominator : (tower 10 1 : ℝ) < 1 / f 5 := denom_gt f_five N_height
theorem f_six_denominator : (tower 14 1 : ℝ) < 1 / f 6 := denom_gt f_six P_height

end Googology.Fusible
