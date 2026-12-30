module

public import GoogologyProofs.Fusible.Jumps
import Mathlib.Tactic.Ring

/-! Eliminate shifts of the second profile. Ten iterations of a small
integer recurrence suffice to get the exponent at 3. -/

@[expose] public section
namespace Googology.Fusible.Dyadic
open Googology.Fusible.Dyadic.Tree

def chain : ℕ → Tree
  | 0 => leaf
  | d+1 => pair leaf (chain d)

theorem chain_shift (d j : ℕ) : shift (chain d) j = chain d := by
  have e : right (chain d) = chain d := by cases d <;> rfl
  induction j with
  | zero => rfl
  | succ j ih => rw [shift_succ,ih,e]

theorem chain_depth (d : ℕ) : depth (chain d) = d := by
  induction d with
  | zero => rw [chain,depth]
  | succ d ih => rw [chain,depth_pair,left,ih]

/-- The multiplier 1 + c_d of a chain. -/
def factor : ℕ → ℕ
  | 0 => 1
  | d+1 => 1 + (d+1) * factor d

theorem chain_jump (d n : ℕ) : jump (chain d) n = n * factor d := by
  induction d generalizing n with
  | zero => rw [chain,jump,factor,mul_one]
  | succ d ih =>
    induction n with
    | zero => rw [jump_zero,zero_mul]
    | succ n prev =>
      rw [jump_step (by simp [chain]),prev,chain_shift,chain_shift,chain_depth,
        show left (chain (d+1)) = chain d from rfl,ih,factor]; ring

theorem shift_two (j : ℕ) : shift (tree 2) j = pair (chain 1) (chain (j+1)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [shift_succ,ih]; rfl

theorem left_two (j : ℕ) : left (shift (tree 2) j) = chain (j+2) := by
  rw [shift_two]; rfl

theorem depth_two_shift (j : ℕ) : depth (shift (tree 2) j) = j+3 := by
  rw [shift_two,depth_pair,← shift_two,left_two,chain_depth]

def jumpTwo : ℕ → ℕ
  | 0 => 0
  | j+1 => jumpTwo j + 1 + (j+4) * factor (j+2)

theorem jump_two (j : ℕ) : jump (tree 2) j = jumpTwo j := by
  induction j with
  | zero => rw [jump_zero,jumpTwo]
  | succ j ih =>
    rw [jump_step (by simp [tree]),ih,left_two,depth_two_shift,chain_jump,jumpTwo]

theorem exponent_two : depth (tree 3) = 10 := by
  have h : depth (tree (1+1)) = 3 := depth_two_shift 0
  rw [exponent_step (n := 1) h,show tree 1 = chain 1 from rfl,chain_jump]
  decide +kernel

theorem exponent_three : depth (tree 4) = 1541023937 := by
  rw [exponent_step (n := 2) exponent_two,jump_two]
  decide +kernel

end Googology.Fusible.Dyadic
