module

public import GoogologyProofs.Fusible.InitialValues

/-! Lower bounds on jump increments via a weight carried by the right tail. -/

@[expose] public section
namespace Googology.Fusible.Dyadic
open Googology.Fusible.Dyadic.Tree

theorem shift_ne {t : Tree} (h : t ≠ leaf) (j : ℕ) : shift t j ≠ leaf := by
  cases t with
  | leaf => contradiction
  | pair p q => obtain ⟨_,e⟩ := shift_pair p q j; simp [e]

theorem jump_shift (t : Tree) (i n : ℕ) :
    jump t (i+n) = jump t i + jump (shift t i) n := by
  by_cases h : t = leaf
  · subst t
    have e : shift leaf i = leaf := chain_shift 0 i
    rw [e,jump,jump,jump]
  induction n with
  | zero => simp [jump_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, jump_step h, ih, jump_step (shift_ne h i),
      shift_add t i n, Nat.add_assoc i n 1, shift_add t i (n+1)]
    omega

theorem jump_mono (t : Tree) : Monotone (jump t) := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [jump_shift]; omega

def weight : Tree → ℕ
  | leaf => 1
  | pair p q => 1 + (jump q (depth (pair p q)) - jump q (depth p))

theorem weight_pair (p q : Tree) :
    weight (pair p q) = 1 + (jump q (depth (pair p q)) - jump q (depth p)) := rfl

theorem weight_next (p q : Tree) : weight (right (pair p q)) =
    1 + (jump (left (pair p q)) (depth (right (pair p q))) - jump (left (pair p q)) (depth (right p))) := by
  rw [right_pair,weight_pair]

theorem weight_left {p : Tree} (h : p ≠ leaf) (q : Tree) :
    weight (left (pair p q)) = weight (pair p q) := by
  have e : left (pair p q) = pair (left p) (right q) := by cases p <;> first | contradiction | rfl
  have aux (j : ℕ) : jump q (j+1) = jump q 1 + jump (right q) j := by
    rw [Nat.add_comm, jump_shift]; rfl
  rw [weight_pair p q,depth_pair p q,aux,
    show depth p = depth (left p)+1 by cases p <;> first | contradiction | exact depth_pair _ _,
    aux (depth (left p)),e,weight,Nat.add_sub_add_left]

theorem depth_pos {t : Tree} (h : t ≠ leaf) : 1 ≤ depth t := by
  cases t with
  | leaf => contradiction
  | pair p q => rw [depth_pair]; omega

theorem depth_shift_ge (t : Tree) (n : ℕ) : depth t ≤ depth (shift t n) := by
  cases t with
  | leaf => rw [depth]; omega
  | pair p q => have := displacement p q n; have := jump_ge p n; omega

theorem depth_gap (p q : Tree) : depth (right p) + depth (pair p q) ≤ depth (right (pair p q)) := by
  rw [right_pair,split_depth (right p),depth_pair p q]
  have := depth_shift_ge (left (pair p q)) (depth (right p))
  omega

/-- The multiplier of the tail survives each move to the left, down to
an interval with a leaf as first component. -/
theorem weight_growth (t : Tree) :
    (∀ i n, jump t i + n * weight t ≤ jump t (i+n)) ∧
    (∀ p q, t = pair p q → p ≠ leaf → ∀ n,
      weight (shift t n) * depth (shift t n) ≤ weight (shift t (n+1))) := by
  induction t using (InvImage.wf rank (wellFounded_lt (α := Ordinal.{0}))).induction with
  | h t ih =>
    cases t with
    | leaf => exact ⟨fun i n => by rw [jump,jump,weight,mul_one], by simp⟩
    | pair p q =>
      by_cases hp : p = leaf
      · subst p
        have fixed (i : ℕ) : shift (pair leaf q) i = pair leaf q := by
          induction i with
          | zero => rfl
          | succ i hi => rw [shift_succ,hi]; rfl
        refine ⟨?_, by simp⟩
        intro i n
        induction n with
        | zero => simp
        | succ n prev =>
          rw [← Nat.add_assoc,jump_step (by simp),fixed,fixed,left,Nat.succ_mul]
          have w : weight (pair leaf q) = 1 + jump q (depth (pair leaf q)) := by
            rw [weight,show depth leaf = 0 by rw [depth],jump_zero,Nat.sub_zero]
          omega
      have grow (j : ℕ) : weight (shift (pair p q) j) * depth (shift (pair p q) j) ≤
          weight (shift (pair p q) (j+1)) := by
        obtain ⟨v,e⟩ := shift_pair p q j
        have r := ((moves _).2 (shift_ne (by simp : pair p q ≠ leaf) j)).trans_eq (shift_rank _ _)
        rw [e] at r
        let a := shift p j
        have prev := (ih _ r).1 (depth (right a)) (depth (pair a v))
        rw [weight_left (shift_ne hp j)] at prev
        have le := jump_mono (left (pair a v)) (depth_gap a v)
        rw [shift_succ,e,weight_next,Nat.mul_comm]
        change depth (pair a v) * weight (pair a v) ≤ 1 +
          (jump (left (pair a v)) (depth (right (pair a v))) - jump (left (pair a v)) (depth (right a)))
        dsimp only [a] at prev le ⊢
        omega
      refine ⟨?_,fun _ _ _ _ => grow⟩
      have ge (j : ℕ) : weight (pair p q) ≤ weight (shift (pair p q) j) := by
        induction j with
        | zero => exact le_rfl
        | succ j hj =>
          exact (hj.trans (Nat.le_mul_of_pos_right _ (depth_pos (shift_ne (by simp) _)))).trans (grow j)
      intro i n
      induction n with
      | zero => simp
      | succ n prev =>
        rw [← Nat.add_assoc,jump_step (by simp),Nat.succ_mul]
        have bound := grow (i+n)
        have pos := depth_pos (shift_ne (by simp : pair p q ≠ leaf) (i+n))
        have le := (ge (i+n)).trans ((Nat.le_mul_of_pos_right _ pos).trans bound)
        obtain ⟨v,e⟩ := shift_pair p q (i+n)
        rw [shift_succ,e,weight_next,← e,← shift_succ] at le
        omega

end Googology.Fusible.Dyadic
