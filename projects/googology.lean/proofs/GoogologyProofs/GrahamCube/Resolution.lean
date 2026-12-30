module

public import Std

/-! The interface between the finite proof and the geometry. Every seed is
checked as a box in Q₇. A clause is a pair of natural numbers (literal masks).
The proof producer supplies only indices, never a new inference principle. -/

@[expose] public section

namespace GoogologyProofs.GrahamCube

def Six {α : Type} (c : α → α → Bool) (x y z w : α) (b : Bool) : Prop :=
  c x y = b ∧ c x z = b ∧ c x w = b ∧ c y z = b ∧ c y w = b ∧ c z w = b

namespace Slice

def orbit (x y : Nat) : Nat :=
  (min (x / 8) (y / 8) * 16 + max (x / 8) (y / 8)) * 8 + (x ^^^ y) % 8

def Valid (x y z w : Nat) : Prop :=
  x < 128 ∧ y < 128 ∧ z < 128 ∧ w < 128 ∧ x ≠ y ∧ x ≠ z ∧
  (x ^^^ y) &&& (x ^^^ z) = 0 ∧ x ^^^ y ^^^ z = w

instance (x y z w : Nat) : Decidable (Valid x y z w) := by unfold Valid; infer_instance

structure Avoids (v : Nat → Bool) : Prop where
  unit : v 1 = true
  avoid : ∀ x y z w, Valid x y z w → ∀ b, ¬ Six (fun a d => v (orbit a d)) x y z w b

def Holds (v : Nat → Bool) (p n : Nat) : Prop :=
  ∃ i, (p.testBit i = true ∧ v i = true) ∨ (n.testBit i = true ∧ v i = false)

theorem empty (v : Nat → Bool) : Holds v 0 0 → False := by simp [Holds]

def eraseBit (m i : Nat) := m ^^^ (m &&& (1 <<< i))

private theorem keep (m i j : Nat) (h : i ≠ j) : (eraseBit m i).testBit j = m.testBit j := by
  simp [eraseBit, Nat.testBit_xor, Nat.testBit_and, Nat.shiftLeft_eq, h]

/-- The positive pivot is removed from the first clause, the negative from the second.
This is sound even if an earlier derivation produced a stronger clause. -/
theorem resolve (v : Nat → Bool) (i p n q r : Nat) (a : Holds v p n) (b : Holds v q r) :
    Holds v (eraseBit p i ||| q) (n ||| eraseBit r i) := by
  cases hi : v i with
  | false =>
    obtain ⟨j, ⟨hj, hv⟩ | ⟨hj, hv⟩⟩ := a
    · have h : i ≠ j := fun e => by subst j; simp [hi] at hv
      exact ⟨j, .inl ⟨by simp [Nat.testBit_or, keep _ _ _ h, hj], hv⟩⟩
    · exact ⟨j, .inr ⟨by simp [Nat.testBit_or, hj], hv⟩⟩
  | true =>
    obtain ⟨j, ⟨hj, hv⟩ | ⟨hj, hv⟩⟩ := b
    · exact ⟨j, .inl ⟨by simp [Nat.testBit_or, hj], hv⟩⟩
    · have h : i ≠ j := fun e => by subst j; simp [hi] at hv
      exact ⟨j, .inr ⟨by simp [Nat.testBit_or, keep _ _ _ h, hj], hv⟩⟩

def edges (x y z w : Nat) : Nat :=
  (1 <<< orbit x y) ||| (1 <<< orbit x z) ||| (1 <<< orbit x w) |||
  (1 <<< orbit y z) ||| (1 <<< orbit y w) ||| (1 <<< orbit z w)

theorem initial (v : Nat → Bool) (h : Avoids v) : Holds v 2 0 :=
  ⟨1, .inl ⟨rfl, h.unit⟩⟩

theorem seed (v : Nat → Bool) (h : Avoids v) (x y z w : Nat)
    (ok : decide (Valid x y z w) = true) (s : Bool) :
    Holds v (if s then edges x y z w else 0) (if s then 0 else edges x y z w) := by
  apply Classical.byContradiction
  intro fail
  have force (i : Nat) (hi : (edges x y z w).testBit i = true) : v i = !s := by
    cases s <;> cases hv : v i
    · exact False.elim (fail ⟨i, .inr ⟨hi, hv⟩⟩)
    · rfl
    · rfl
    · exact False.elim (fail ⟨i, .inl ⟨hi, hv⟩⟩)
  apply h.avoid x y z w (of_decide_eq_true ok) (!s)
  unfold Six
  refine ⟨force _ ?_, force _ ?_, force _ ?_, force _ ?_, force _ ?_, force _ ?_⟩ <;>
    simp [edges, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]

end Slice
end GoogologyProofs.GrahamCube
