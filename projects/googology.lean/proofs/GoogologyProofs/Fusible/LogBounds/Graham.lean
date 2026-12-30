module

public import GoogologyProofs.Fusible.LogBounds.Arrows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A direct finite simulation of Graham iteration inside the last jump. -/

@[expose] public noncomputable section
namespace Googology.Fusible.LogBounds
open Googology.Fusible.Dyadic Googology.Fusible.Dyadic.Tree
set_option maxHeartbeats 1200000

def diagonal (k : ℕ) := ar k 3

/-- The initial count is four. The term at index 64 is Graham's number. -/
def graham (n : ℕ) := (fun k => hyperoperation (k+2) 3 3)^[n] 4

theorem graham_eq (n : ℕ) : graham n = diagonal^[n] 4 := by
  have h : (fun k => hyperoperation (k+2) 3 3) = diagonal := funext fun k => (ar_eq k 3).symm
  rw [graham,h]

/-- A certificate reads heads of a tree. It can skip a head, apply a fixed
arrow level, or diagonalize when the head grows under right moves. -/
inductive Run : Tree → ℕ → ℕ → Prop
  | stop {w i} (size : 2 ≤ len w) : Run w i i
  | skip {x v i y} (tail : Run v i y) : Run (pair x v) i y
  | lev {x v i y k} (size : k ≤ len x) (tail : Run v (ar k i) y) : Run (pair x v) i y
  | diag {x v i y} (h : rich x) (tail : Run v (diagonal i) y) : Run (pair x v) i y

variable {w x v : Tree} {i y : ℕ}

theorem Run.size (h : Run w i y) : 2 ≤ len w := by
  induction h with
  | stop s => exact s
  | _ => rw [len]; omega

theorem Run.grow (h : Run w i y) : Run (right w) i y := by
  induction h with
  | stop s => exact .stop (s.trans (lr _).1)
  | @skip x v i y tail ih =>
    cases x with
    | leaf => exact .skip tail
    | pair a b => rw [right_pair,left]; exact .skip (.skip ih)
  | @lev x v i y k s tail ih =>
    cases x with
    | leaf => exact .lev s tail
    | pair a b => rw [right_pair,left]; exact .lev (s.trans (lr _).1) (.skip ih)
  | @diag x v i y hx tail ih =>
    have ne : x ≠ leaf := by intro e; subst x; exact hx
    rw [right_pair,Lpair ne]; exact .diag ((lr _).2.2 hx).2.2 (.skip ih)

theorem Run.more (r : Run v i y) (hx : x ≠ leaf) (n : ℕ) :
    Run (left (shift (pair x v) n)) i y := by
  induction n with
  | zero => rw [shift_zero,Lpair hx]; exact .skip r.grow
  | succ n ih => rw [stage hx]; exact .skip ih.grow

theorem Run.pass (r : Run v i y) (x : Tree) (n : ℕ) :
    Run (left (shift (pair x v) n)) i y := by
  by_cases h : x = leaf
  · subst x
    have fixed : shift (pair leaf v) n = pair leaf v := by
      induction n with
      | zero => rfl
      | succ j ih => rw [shift_succ,ih]; rfl
    rw [fixed,left]; exact r
  exact r.more h n

theorem Run.copies {k a : ℕ} (ok : ∀ j, k ≤ len (left (shift x j))) (hx : x ≠ leaf) (n : ℕ)
    (r : Run v ((ar k)^[n+1] a) y) : Run (left (shift (pair x v) n)) a y := by
  induction n generalizing a with
  | zero =>
    rw [shift_zero,Lpair hx]; exact .lev (ok 0) r.grow
  | succ j ih =>
    rw [stage hx]; exact .lev (ok (j+1)) (ih (a := ar k a) r).grow

theorem Run.diagonal (hx : rich x) (r : Run v (diagonal (i+1)) y) :
    Run (left (shift (pair x v) i)) 3 y := by
  have ok : i+1 ≤ len (left (shift x i)) := by
    have h := (shifts x i).2 hx
    have s := ((lr _).2.2 h.2).2.1
    have b : 1 ≤ len x := len_ne (by intro e; subst x; exact hx)
    omega
  have ne : x ≠ leaf := by intro e; subst x; exact hx
  cases i with
  | zero => rw [shift_zero,Lpair ne]; exact .lev ok r.grow
  | succ j => rw [stage ne]; exact .lev ok (r.more ne j).grow

theorem Run.sound (r : Run w i y) (hi : 1 ≤ i) (q : Tree) : y ≤ jump (pair w q) i := by
  induction w using (InvImage.wf rank (wellFounded_lt (α := Ordinal.{0}))).induction generalizing i y q with
  | h w ih =>
    cases i with
    | zero => omega
    | succ n =>
      have ne : w ≠ leaf := by have h := r.size; intro e; subst w; simp [len] at h
      obtain ⟨u,b⟩ := last w q n ne
      have sm := ((moves _).2 (shift_ne ne n)).trans_eq (shift_rank _ _)
      have aux {a : ℕ} (ha : 1 ≤ a) (le : a ≤ depth (shift (pair w q) (n+1)))
          (p : Run (left (shift w n)) a y) : y ≤ jump (pair w q) (n+1) :=
        ((ih _ sm p ha u).trans (jump_mono _ le)).trans b
      cases r with
      | stop => exact jump_ge _ _
      | @skip x v _ _ tail =>
        have big : 3 ≤ len (pair x v) := by rw [len]; have := tail.size; omega
        exact aux hi (by have := step_size big q (n+1); omega) (tail.pass x n)
      | @lev x v _ _ k s tail =>
        have big : 3 ≤ len (pair x v) := by rw [len]; have := tail.size; omega
        have le := step_size big q (n+1)
        cases k with
        | zero => rw [ar] at tail; exact aux (by omega) le (tail.pass x n)
        | succ k =>
          have ok (j : ℕ) : k ≤ len (left (shift x j)) := by
            have := (lr (shift x j)).2.1
            have := (shifts x j).1; omega
          have hx : x ≠ leaf := by intro e; subst x; simp [len] at s
          rw [ar] at tail
          exact aux (a := 1) le_rfl (by omega) (Run.copies ok hx n tail)
      | @diag x v _ _ hx tail =>
        have big : 3 ≤ len (pair x v) := by rw [len]; have := tail.size; omega
        have le := step_size big q (n+1)
        exact aux (a:=3) (by decide) (by omega) (Run.diagonal hx tail)

theorem many (n i : ℕ) : Run (left (shift (tree 4) n)) i (diagonal^[n+1] i) := by
  have good (j : ℕ) : rich (left (shift (tree 3) j)) := by
    obtain ⟨v,e⟩ := three_child j
    rw [e,rich,chain]; simp
  have ne : tree 3 ≠ leaf := tree_ne 2
  change Run (left (shift (pair (tree 3) (tree 3)) n)) i _
  induction n generalizing i with
  | zero =>
    rw [shift_zero,Lpair ne,Function.iterate_one]
    exact .diag (good 0) (.stop ((show 2 ≤ len (tree 3) by decide).trans (lr _).1))
  | succ j ih =>
    rw [stage ne,Function.iterate_succ_apply]; exact .diag (good _) (ih _).grow

theorem major (n : ℕ) : diagonal^[n+2] 4 ≤ jump (tree 5) (n+2) := by
  have ne : tree 4 ≠ leaf := tree_ne 3
  obtain ⟨u,b⟩ := last (tree 4) (tree 4) (n+1) ne
  have le := step_size (show 3 ≤ len (tree 4) by decide) (tree 4) (n+1+1)
  exact (((many (n+1) 4).sound (by decide) u).trans (jump_mono _ (by omega))).trans b

/-- The final summand alone suffices. This comparison needs no hierarchy. -/
theorem graham_lt {n : ℕ} (hn : 2 ≤ n) (le : n ≤ depth (tree 5)+1) :
    (graham n : ℝ) < f 3 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [atThree f f_rule,graham_eq,Nat.cast_lt,exponent_step (n:=5) rfl,exponent_step (n:=4) (d:=depth (tree 5)) rfl]
  have h := (major j).trans (jump_mono (tree 5) (le.trans (Nat.le_add_right _ (jump (tree 4) (depth (tree 5))))))
  omega

theorem graham64 : (graham 64 : ℝ) < f 3 := by
  apply graham_lt (by decide)
  rw [exponent_step (n:=3) exponent_three]
  omega

end Googology.Fusible.LogBounds
