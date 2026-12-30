module

public import GoogologyProofs.Fusible.Growth
import Mathlib.Tactic.Linarith

/-! Charge each child relative to its initial weight. The accumulated charge
of the parent already covers the next initial weight. -/

@[expose] public section
namespace Googology.Fusible.Dyadic
open Googology.Fusible.Dyadic.Tree

def charge (t : Tree) (i : ℕ) := weight t + jump t i

theorem weight_pos (t : Tree) : 1 ≤ weight t := by cases t <;> rw [weight]; omega

theorem weight_le_charge (p q : Tree) (i : ℕ) :
    weight (shift (pair p q) i) ≤ charge (pair p q) i := by
  cases i with
  | zero => simp [charge,jump_zero]
  | succ i =>
    obtain ⟨v,e⟩ := shift_pair p q i
    rw [shift_succ,e,weight_next,← e,← shift_succ,charge,jump_step (by simp)]
    omega

theorem charge_bound {p q : Tree} (hp : p ≠ leaf) (n V : ℕ)
    (children : ∀ i, i < n →
      charge (left (shift (pair p q) i)) (depth (shift (pair p q) (i+1))) ≤
        weight (left (shift (pair p q) i)) * 2 ^ V) :
    charge (pair p q) n ≤ weight (pair p q) * 2 ^ (n * (V+1)) := by
  induction n with
  | zero => simp [charge,jump_zero]
  | succ i ih =>
    specialize ih (fun j hj => children j (by omega))
    specialize children i (by omega)
    let t := pair p q
    have w : weight (left (shift t i)) ≤ charge t i := by
      obtain ⟨v,e⟩ := shift_pair p q i
      apply le_trans _ (weight_le_charge _ _ _)
      rw [show shift t i = _ from e,weight_left (shift_ne hp i)]
    have u := children.trans (Nat.mul_le_mul_right _ w)
    have one := weight_pos (left (shift t i))
    have add : charge t (i+1) ≤ charge t i + charge t i * 2 ^ V := by
      rw [charge,jump_step (by simp [t])]
      unfold charge at u ⊢
      dsimp only [t] at u one ⊢; omega
    have pos : 1 ≤ 2 ^ V := Nat.two_pow_pos _
    rw [Nat.succ_mul,pow_add,← mul_assoc]
    refine add.trans (le_trans ?_ (Nat.mul_le_mul_right _ ih))
    rw [pow_succ,← mul_assoc]
    have := Nat.le_mul_of_pos_right (charge t i) pos
    change charge t i + _ ≤ charge t i * 2 ^ V * 2
    omega

theorem charge_leaf (q : Tree) (n : ℕ) :
    charge (pair leaf q) n ≤ weight (pair leaf q) * 2 ^ n := by
  have e (i : ℕ) : shift (pair leaf q) i = pair leaf q := by
    induction i with
    | zero => rfl
    | succ i ih => rw [shift_succ,ih]; rfl
  induction n with
  | zero => simp [charge,jump_zero]
  | succ n ih =>
    have h : charge (pair leaf q) (n+1) = charge (pair leaf q) n + weight (pair leaf q) := by
      unfold charge
      rw [jump_step (by simp),e,e,left,weight_pair,show depth leaf = 0 by rw [depth],jump_zero]
      omega
    rw [h,pow_succ,← mul_assoc]
    unfold charge at ih ⊢; omega

theorem chain_child (d : ℕ) (q : Tree) (i : ℕ) :
    ∃ v, left (shift (pair (chain (d+1)) q) i) = pair (chain d) v := by
  obtain ⟨v,e⟩ := shift_pair (chain (d+1)) q i
  rw [e,chain_shift]; exact ⟨right v,rfl⟩

theorem chain_shift_bound (d : ℕ) (q : Tree) (i : ℕ) :
    depth (shift (pair (chain d) q) i) ≤ depth (pair (chain d) q) + i * factor d := by
  have e := displacement (chain d) q i
  rw [chain_jump] at e; omega

end Googology.Fusible.Dyadic
