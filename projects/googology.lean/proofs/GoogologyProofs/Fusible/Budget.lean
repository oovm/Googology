module

public import GoogologyProofs.Fusible.Charge
import Mathlib.Tactic.Ring

/-! A uniform size budget for the integer-headed profiles occurring below T₃.
Each descent consumes one unit of chain length and allows the input bound
to grow by one factor B^B. -/

@[expose] public section
namespace Googology.Fusible.Dyadic
open Googology.Fusible.Dyadic.Tree

theorem factor_bound {B d : ℕ} (h : d+2 ≤ B) : factor d ≤ B ^ d := by
  induction d with
  | zero => simp [factor]
  | succ d ih =>
    specialize ih (by omega)
    have u := Nat.mul_le_mul_right (B ^ d) (by omega : d+1+1 ≤ B)
    have v : 1 ≤ B ^ d := Nat.pow_pos (by omega)
    rw [factor,pow_succ,Nat.mul_comm (B ^ d)]
    have := Nat.mul_le_mul_left (d+1) ih
    rw [Nat.succ_mul] at u; omega

theorem factor_pad {B d : ℕ} (h : d+2 ≤ B) : 1 + factor d ≤ B ^ B := by
  have a := factor_bound h
  have b := Nat.pow_lt_pow_right (by omega : 1 < B) (by omega : d < B)
  omega

theorem depth_left_lt {t : Tree} (h : t ≠ leaf) : depth (left t) < depth t := by
  cases t with
  | leaf => contradiction
  | pair p q => rw [depth_pair p q]; omega

theorem absorb_step {B K n V : ℕ} (hb : 2 ≤ B) (u : n ≤ B ^ K) (hv : 1 ≤ V) :
    n * (V+1) ≤ V * B ^ (K+1) := by
  calc
    _ ≤ B ^ K * (V * B) := Nat.mul_le_mul u (by have := Nat.mul_le_mul_left V hb; omega)
    _ = _ := by rw [pow_succ]; ring

theorem charge_chain {B K : ℕ} (hb : 2 ≤ B) (d : ℕ) (q : Tree) (n e : ℕ)
    (hd : d+2 ≤ B) (hk : e + B * d ≤ K)
    (ht : depth (pair (chain d) q) ≤ B ^ e) (hn : n ≤ B ^ e) :
    charge (pair (chain d) q) n ≤ weight (pair (chain d) q) * 2 ^ ((B ^ (K+1)) ^ (d+1)) := by
  have size : n ≤ B ^ K := hn.trans (Nat.pow_le_pow_right (by omega) (by omega))
  induction d generalizing q n e with
  | zero =>
    apply (charge_leaf q n).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_one]; exact size.trans (Nat.pow_le_pow_right (by omega) (by omega))
  | succ d ih =>
    have kids (i : ℕ) (hi : i ≤ n) :
        depth (shift (pair (chain (d+1)) q) i) ≤ B ^ (e+B) := by
      refine (chain_shift_bound _ _ _).trans ?_
      calc
        _ ≤ B^e + B^e * factor (d+1) := Nat.add_le_add ht (Nat.mul_le_mul_right _ (hi.trans hn))
        _ = B^e * (1 + factor (d+1)) := by ring
        _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ (factor_pad hd)
    let V := (B ^ (K+1)) ^ (d+1)
    have b : charge (pair (chain (d+1)) q) n ≤ weight (pair (chain (d+1)) q) * 2 ^ (n * (V+1)) := by
      apply charge_bound (by simp [chain])
      intro i hi
      have inp := kids (i+1) hi
      have sm := (depth_left_lt (shift_ne (by simp : pair (chain (d+1)) q ≠ leaf) i)).le.trans
        (kids i hi.le)
      obtain ⟨v,eq⟩ := chain_child d q i
      rw [eq] at sm ⊢
      rw [Nat.mul_succ] at hk
      exact ih v _ (e+B) (by omega) (by omega) sm inp
        (inp.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    apply b.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_succ _ (d+1)]
    exact absorb_step hb size (Nat.pow_pos (Nat.pow_pos (by omega)))

theorem two_bound {B i : ℕ} (h : i+5 ≤ B) : jumpTwo i ≤ B ^ (i+2) := by
  induction i with
  | zero => rw [jumpTwo]; omega
  | succ i ih =>
    specialize ih (by omega)
    have a := Nat.mul_le_mul_left (i+4) (factor_bound (by omega : i+2+2 ≤ B))
    rw [jumpTwo,show i+1+2 = i+2+1 by omega,pow_succ,Nat.mul_comm (B ^ (i+2))]
    have pos : 1 ≤ B ^ (i+2) := Nat.pow_pos (by omega)
    have b := Nat.mul_le_mul_right (B ^ (i+2)) (by omega : i+4+1+1 ≤ B)
    rw [Nat.succ_mul,Nat.succ_mul] at b; omega

end Googology.Fusible.Dyadic
