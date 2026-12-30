module

public import GoogologyProofs.Fusible.LogBounds.Profile
public import Mathlib.Data.Nat.Hyperoperation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Base-three arrows and the tree operations used by the finite and transfinite lower bounds. -/

@[expose] public noncomputable section
namespace Googology.Fusible.LogBounds
open Googology.Fusible.Dyadic Googology.Fusible.Dyadic.Tree
set_option maxHeartbeats 1200000

def ar : ℕ → ℕ → ℕ
  | 0, n => 3*n
  | k+1,n => (ar k)^[n] 1

theorem ar_pos (k n : ℕ) (h : 1 ≤ n) : 1 ≤ ar k n := by
  induction k generalizing n with
  | zero => rw [ar]; omega
  | succ k ih =>
    rw [ar]; clear h
    induction n with
    | zero => exact le_rfl
    | succ n prev => rw [Function.iterate_succ_apply']; exact ih _ prev

theorem ar_succ (k n : ℕ) : ar (k+1) (n+1) = ar k (ar (k+1) n) := by
  simp only [ar,Function.iterate_succ_apply']

theorem ar_one (k : ℕ) : ar k 1 = 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ar,Function.iterate_one,ih]

theorem ar_big (k n : ℕ) (pos : 1 ≤ n) : n+2 ≤ ar k n := by
  induction k generalizing n with
  | zero => rw [ar]; omega
  | succ k ih =>
    induction n with
    | zero => omega
    | succ j prev =>
      cases j with
      | zero => rw [ar_one]
      | succ j =>
        specialize prev (by omega)
        rw [ar_succ]; have := ih _ (ar_pos (k+1) (j+1) (by omega)); omega

theorem ar_inc (k : ℕ) : StrictMono (ar k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases k with
  | zero => rw [ar,ar]; omega
  | succ k =>
    rw [ar_succ]
    have p : 1 ≤ ar (k+1) n := by
      cases n with
      | zero => rw [ar]; exact le_rfl
      | succ n => exact ar_pos _ _ (by omega)
    have := ar_big k _ p; omega

theorem ar_levels {k d n : ℕ} (h : k ≤ d) (pos : 1 ≤ n) : ar k n ≤ ar d n := by
  induction h with
  | refl => exact le_rfl
  | @step m h ih =>
    apply ih.trans
    cases n with
    | zero => omega
    | succ j =>
      rw [ar_succ]
      apply (ar_inc _).monotone
      cases j with
      | zero => exact le_rfl
      | succ j => have := ar_big (m+1) (j+1) (by omega); omega

/-- Arrow count zero is multiplication. The index shift agrees with Mathlib. -/
theorem ar_eq (k n : ℕ) : ar k n = hyperoperation (k+2) 3 n := by
  induction k generalizing n with
  | zero => rw [hyperoperation_two, ar]
  | succ k ih =>
    induction n with
    | zero => rw [hyperoperation_ge_three_eq_one k 3, ar]; rfl
    | succ n prev => rw [ar_succ, hyperoperation_recursion (k+2), prev, ih]

def len : Tree → ℕ
  | leaf => 0
  | pair _ v => len v + 1

def rich : Tree → Prop
  | leaf => False
  | pair x _ => x ≠ leaf

theorem len_ne {x : Tree} (h : x ≠ leaf) : 1 ≤ len x := by
  cases x <;> simp_all [len]

theorem len_depth (x : Tree) : len x ≤ depth x := by
  induction x with
  | leaf => simp [len]
  | pair p q _ ih =>
    rw [len,split_depth]; have := depth_shift_ge q (depth p); omega

theorem lr (x : Tree) : len x ≤ len (right x) ∧ len x ≤ len (left x) + 1 ∧
    (rich x → len x + 1 ≤ len (right x) ∧ len x ≤ len (left x) ∧ rich (right x)) := by
  induction x with
  | leaf => simp [len,rich]
  | pair p v _ ih =>
    cases p with
    | leaf => simp [left,right,len,rich]
    | pair a b =>
      have ne : right (pair a b) ≠ leaf := by rw [right_pair]; simp
      rw [right_pair,left]
      refine ⟨?_,?_,fun _ => ⟨?_,?_,ne⟩⟩ <;> simp only [len] <;> omega

theorem shifts (x : Tree) (j : ℕ) : len x ≤ len (shift x j) ∧
    (rich x → len x + j ≤ len (shift x j) ∧ rich (shift x j)) := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [shift_succ]
    have h := lr (shift x i)
    refine ⟨ih.1.trans h.1,fun r => ?_⟩
    have s := ih.2 r
    have a := h.2.2 s.2
    exact ⟨by omega,a.2.2⟩

theorem Lpair {x : Tree} (hx : x ≠ leaf) (v : Tree) :
    left (pair x v) = pair (left x) (right v) := by cases x <;> first | contradiction | rfl

theorem stage {x : Tree} (hx : x ≠ leaf) (v : Tree) (i : ℕ) :
    left (shift (pair x v) (i+1)) = pair (left (shift x (i+1))) (right (left (shift (pair x v) i))) := by
  obtain ⟨q,e⟩ := shift_pair x v i
  rw [shift_succ,e,right_pair,shift_succ,Lpair (show right (shift x i) ≠ leaf by rw [← shift_succ]; exact shift_ne hx _)]

theorem step_size {u : Tree} (hu : 3 ≤ len u) (q : Tree) (n : ℕ) :
    3*n ≤ depth (shift (pair u q) n) := by
  induction n with
  | zero => omega
  | succ j ih =>
    obtain ⟨t,e⟩ := shift_pair u q j
    rw [shift_succ,e]
    rw [e] at ih
    have inc := depth_gap (shift u j) t
    have lo := ((hu.trans (shifts u j).1).trans (lr _).1).trans (len_depth _)
    omega

theorem last (w q : Tree) (n : ℕ) (h : w ≠ leaf) :
    ∃ u, jump (pair (left (shift w n)) u) (depth (shift (pair w q) (n+1))) ≤ jump (pair w q) (n+1) := by
  obtain ⟨t,eq⟩ := shift_pair w q n
  rw [jump_step (by simp)]
  have l : left (shift (pair w q) n) = pair (left (shift w n)) (right t) := by
    rw [eq,Lpair (shift_ne h n)]
  rw [l]; exact ⟨_,Nat.le_add_left _ _⟩

end Googology.Fusible.LogBounds
