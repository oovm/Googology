module

public import GoogologyProofs.Fusible.Dyadic

/-! Compress the depth of a pair by charging the right moves to the left
profile only. No evaluation of f, logarithms or real numbers in these rules. -/

@[expose] public section
namespace Googology.Fusible.Dyadic
open Googology.Fusible.Dyadic.Tree

/-- Repeated right halves. -/
def shift (t : Tree) (n : ℕ) := right^[n] t

@[simp] theorem shift_zero (t : Tree) : shift t 0 = t := rfl

theorem shift_succ (t : Tree) (n : ℕ) : shift t (n+1) = right (shift t n) :=
  Function.iterate_succ_apply' _ _ _

theorem shift_add (t : Tree) (m n : ℕ) : shift t (m+n) = shift (shift t m) n := by
  unfold shift; rw [Nat.add_comm,Function.iterate_add_apply]

theorem shift_rank (t : Tree) (n : ℕ) : rank (shift t n) = rank t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shift_succ,(moves _).1,ih]

theorem right_pair (p q : Tree) :
    right (pair p q) = pair (right p) (left (pair p q)) := by cases p <;> rfl

theorem shift_pair (p q : Tree) (n : ℕ) : ∃ u, shift (pair p q) n = pair (shift p n) u := by
  induction n with
  | zero => exact ⟨q,rfl⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    rw [shift_succ,h,right_pair,shift_succ]; exact ⟨_,rfl⟩

theorem split_depth (p q : Tree) : depth (pair p q) = depth p + 1 + depth (shift q (depth p)) := by
  induction p using (measure depth).wf.induction generalizing q with
  | h p ih =>
    cases p with
    | leaf => simp [depth_pair,left,depth,shift_zero,Nat.add_comm]
    | pair a b =>
      have smaller : depth (left (pair a b)) < depth (pair a b) := by rw [depth_pair a b]; omega
      rw [depth_pair _ q,left,ih _ smaller,depth_pair a b]
      have e : shift q (depth (left (pair a b))+1) = shift (right q) (depth (left (pair a b))) := rfl
      rw [e]
      omega

/-- Natural-valued displacement, with the baseline n included. -/
def jump (p : Tree) (n : ℕ) : ℕ := match p with
  | leaf => n
  | pair a b => match n with
    | 0 => 0
    | j+1 => jump (pair a b) j + 1 + jump (left (shift (pair a b) j)) (depth (shift (pair a b) (j+1)))
termination_by (rank p, n)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have neq : shift (pair a b) j ≠ leaf := by obtain ⟨_,e⟩ := shift_pair a b j; rw [e]; simp
    exact ((moves _).2 neq).trans_eq (shift_rank _ _)

theorem jump_zero (p : Tree) : jump p 0 = 0 := by cases p <;> rw [jump]

theorem jump_ge (p : Tree) (n : ℕ) : n ≤ jump p n := by
  cases p with
  | leaf => rw [jump]
  | pair a b =>
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [jump]; omega

theorem jump_step {p : Tree} (h : p ≠ leaf) (n : ℕ) :
    jump p (n+1) = jump p n + 1 + jump (left (shift p n)) (depth (shift p (n+1))) := by
  cases p with
  | leaf => contradiction
  | pair => rw [jump]

private theorem step_gain {p : Tree} (h : p ≠ leaf) (q : Tree)
    (ih : ∀ v j, depth (shift (pair (left p) v) j) + j =
      depth (pair (left p) v) + jump (left p) j) :
    depth (right (pair p q)) = depth (pair p q) + jump (left p) (depth (right p)) := by
  have e : left (pair p q) = pair (left p) (right q) := by cases p <;> first | contradiction | rfl
  rw [right_pair, split_depth (right p), depth_pair p q, e]
  specialize ih (right q) (depth (right p))
  omega

/-- After n right shifts the change of depth does not depend on q. -/
theorem displacement (p q : Tree) (n : ℕ) :
    depth (shift (pair p q) n) + n = depth (pair p q) + jump p n := by
  induction p using (InvImage.wf rank (wellFounded_lt (α := Ordinal.{0}))).induction generalizing q n with
  | h p ih =>
    induction n with
    | zero => simp [jump_zero]
    | succ n prev =>
      cases p with
      | leaf =>
        have e : shift (pair leaf q) (n+1) = shift (pair leaf q) n := rfl
        rw [e,jump]; rw [jump] at prev; omega
      | pair a b =>
        obtain ⟨u,e⟩ := shift_pair (pair a b) q n
        have ne : shift (pair a b) n ≠ leaf := by obtain ⟨_,eq⟩ := shift_pair a b n; simp [eq]
        have smaller := ((moves _).2 ne).trans_eq (shift_rank _ _)
        rw [e] at prev
        rw [shift_succ,e,step_gain ne u (ih _ smaller),jump_step (by simp),shift_succ]
        omega

/-- Successive integer exponents use only the previous exponent and profile. -/
theorem exponent_step {n d : ℕ} (h : depth (tree (n+1)) = d) :
    depth (tree (n+1+1)) = d + 1 + jump (tree n) d := by
  have e := displacement (tree n) (tree n) d
  change depth (shift (tree (n+1)) d) + d = depth (tree (n+1)) + _ at e
  rw [h] at e
  rw [tree,split_depth,h]; omega

end Googology.Fusible.Dyadic
