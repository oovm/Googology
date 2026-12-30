module

public import Mathlib.SetTheory.Ordinal.Principal

/-! Dyadic profiles. A branch remembers the shifted interval and the interval
immediately to its left. Ordinals prove termination, not the output value. -/

@[expose] public section
namespace Googology.Fusible.Dyadic

inductive Tree where
  | leaf
  | pair (p q : Tree)
  deriving DecidableEq

open Tree

mutual
  def left : Tree → Tree
    | leaf => leaf
    | pair leaf q => q
    | pair (pair p q) t => pair (left (pair p q)) (right t)
  def right : Tree → Tree
    | leaf => leaf
    | pair leaf q => pair leaf q
    | pair (pair p q) t => pair (right (pair p q)) (pair (left (pair p q)) (right t))
end

def tree : ℕ → Tree
  | 0 => leaf
  | n+1 => pair (tree n) (tree n)

open Ordinal
open scoped Ordinal

noncomputable def rank : Tree → Ordinal.{0}
  | leaf => 0
  | pair p q => rank q + ω ^ rank p

theorem moves (t : Tree) : rank (right t) = rank t ∧ (t ≠ leaf → rank (left t) < rank t) := by
  induction t with
  | leaf => exact ⟨rfl,fun h => (h rfl).elim⟩
  | pair p q ip iq =>
    cases p with
    | leaf =>
      refine ⟨rfl, fun _ => ?_⟩
      change rank q < rank q + ω ^ rank leaf
      exact lt_add_of_pos_right _ (opow_pos _ (by simp))
    | pair a b =>
      have lt := (opow_lt_opow_iff_right one_lt_omega0).mpr (ip.2 (by simp))
      have eq : rank (left (pair (pair a b) q)) = rank q + ω ^ rank (left (pair a b)) := by
        rw [left,rank,iq.1]
      refine ⟨?_, fun _ => ?_⟩
      · change rank (left (pair (pair a b) q)) + ω ^ rank (right (pair a b)) = _
        rw [eq,ip.1,add_assoc,add_omega0_opow lt]; rfl
      rw [eq,rank]; exact add_lt_add_right lt _

def depth : Tree → ℕ
  | leaf => 0
  | pair p q => depth (left (pair p q)) + 1
termination_by t => rank t
decreasing_by exact (moves _).2 (by simp)

theorem depth_pair (p q : Tree) : depth (pair p q) = depth (left (pair p q)) + 1 := by
  rw [depth]

end Googology.Fusible.Dyadic
