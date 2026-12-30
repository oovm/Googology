module

public import GoogologyProofs.Fusible.LogBounds.Hierarchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Certificates embedded in a tree give lower bounds on its last jump.
The finite version gains a level because the base step already doubles. -/

@[expose] public noncomputable section
namespace Googology.Fusible.LogBounds
open Googology.Fusible.Dyadic Googology.Fusible.Dyadic.Tree
set_option maxHeartbeats 1200000

open Ordinal
open scoped Ordinal
local notation "Tr" => Googology.Fusible.Dyadic.Tree
open Order
local notation "ρ" => Googology.Fusible.Dyadic.rank
variable {x y z w v : Tr} {s t i : ℕ}

inductive Sub : Tr → Tr → Prop
  | nil (v : Tr) : Sub leaf v
  | keep {a b x v} (h : Sub a x) (k : Sub b v) : Sub (pair a b) (pair x v)
  | skip {a x v} (k : Sub a v) : Sub a (pair x v)

theorem Sub.ne {a b : Tr} (h : Sub (pair a b) x) : x ≠ leaf := by cases h <;> simp

theorem Sub.grow (h : Sub x v) : Sub x (right v) := by
  induction h with
  | nil => exact .nil _
  | @keep a b u w h k ih ik =>
    cases u with
    | leaf => exact .keep h k
    | pair => rw [right_pair,left]; exact .keep ih (.skip ik)
  | @skip a u w k ih =>
    cases u with
    | leaf => exact .skip k
    | pair => rw [right_pair,left]; exact .skip (.skip ih)

theorem Sub.prefix {u : Tr} (h : Sub x v) (n : ℕ) : Sub x (left (shift (pair u v) n)) := by
  by_cases hu : u = leaf
  · subst u
    have f : shift (pair leaf v) n = pair leaf v := by
      induction n with
      | zero => rfl
      | succ i ih => rw [shift_succ,ih]; rfl
    rw [f,left]; exact h
  induction n with
  | zero => rw [shift_zero,Lpair hu]; exact .skip h.grow
  | succ i ih => rw [stage hu]; exact .skip ih.grow

theorem Sub.weaken {a b : Tr} (h : Sub (pair a b) v) : Sub b v := by
  generalize e : pair a b = w at h
  induction h with
  | nil => contradiction
  | keep _ k _ _ => cases e; exact .skip k
  | skip _ ih => exact .skip (ih e)

theorem Sub.drop {a b : Tr} (h : Sub (pair a b) v) (j : ℕ) : Sub b (left (shift v j)) := by
  cases h with
  | keep _ k => exact k.prefix _
  | skip k => exact k.weaken.prefix _

theorem Sub.copies {a b u : Tr} (h : Sub (pair leaf a) u) (k : Sub b v) (n : ℕ) :
    Sub (rep a b (n+1)) (left (shift (pair u v) n)) := by
  induction n with
  | zero => rw [shift_zero,Lpair h.ne]; exact .keep (h.drop 0) k.grow
  | succ i ih => rw [stage h.ne]; exact .keep (h.drop _) ih.grow

theorem put {a b u : Tr} (ne : u ≠ leaf) (n : ℕ) (k : Sub b v) (h : Sub a (left (shift u n))) :
    Sub (pair a b) (left (shift (pair u v) n)) := by
  cases n with
  | zero => rw [shift_zero,Lpair ne]; exact .keep h k.grow
  | succ i => rw [stage ne]; exact .keep h (k.prefix i).grow

theorem Sub.desc (a b c x : Tr) (h : Sub (pair (pair a b) c) x) (n : ℕ) :
    Sub (pair (pair a b) c) (left (shift x n)) ∨
    Sub (fs (pair (pair a b) c) (n+1)) (left (shift x n)) := by
  induction a generalizing b c x with
  | leaf =>
    cases h with
    | skip p => exact .inl (p.prefix _)
    | keep p k => exact .inr (p.copies k n)
  | pair d e ih _ =>
    cases h with
    | skip p => exact .inl (p.prefix _)
    | keep p k =>
      rcases ih e b _ p with t|t
      · exact .inl (put p.ne n k t)
      · exact .inr (put p.ne n k t)

inductive Job : Tr → ℕ → ℕ → Prop
  | stop {w : Tr} {i : ℕ} (size : 2 ≤ len w) : Job w i i
  | skip {x v : Tr} {i y : ℕ} (tail : Job v i y) : Job (pair x v) i y
  | doH {a x v : Tr} {i y : ℕ} (emb : Sub a x) (tail : Job v (H a i) y) : Job (pair x v) i y

variable {j k : ℕ}

theorem Job.size (h : Job w i j) : 2 ≤ len w := by
  induction h with
  | stop s => exact s
  | _ => rw [len]; omega

theorem Job.grow (h : Job w i j) : Job (right w) i j := by
  induction h with
  | stop s => exact .stop (s.trans (lr _).1)
  | @skip x v i j tail ih =>
    cases x with
    | leaf => exact .skip tail
    | pair => rw [right_pair,left]; exact .skip (.skip ih)
  | @doH a x v i j h r ih =>
    cases x with
    | leaf => exact .doH h r
    | pair => rw [right_pair,left]; exact .doH h.grow (.skip ih)

theorem Job.pass (r : Job v i j) (x : Tr) (n : ℕ) : Job (left (shift (pair x v) n)) i j := by
  by_cases h : x = leaf
  · subst x
    have fixed : shift (pair leaf v) n = pair leaf v := by
      induction n with
      | zero => rfl
      | succ j ih => rw [shift_succ,ih]; rfl
    rw [fixed,left]; exact r
  induction n with
  | zero => rw [shift_zero,Lpair h]; exact .skip r.grow
  | succ i ih => rw [stage h]; exact .skip ih.grow

theorem Job.copies {a : Tr} (h : Sub (pair leaf a) x) (n : ℕ)
    (r : Job v ((H a)^[n+1] i) j) : Job (left (shift (pair x v) n)) i j := by
  induction n generalizing i with
  | zero => rw [shift_zero,Lpair h.ne]; exact .doH (h.drop 0) r.grow
  | succ m ih => rw [stage h.ne]; exact .doH (h.drop _) (ih (i:=H a i) r).grow

theorem Job.first {a : Tr} (ne : x ≠ leaf) (n : ℕ) (h : Sub a (left (shift x n)))
    (r : Job v (H a i) j) : Job (left (shift (pair x v) n)) i j := by
  cases n with
  | zero => rw [shift_zero,Lpair ne]; exact .doH h r.grow
  | succ m => rw [stage ne]; exact .doH h (r.pass x m).grow

theorem Job.sound (r : Job w i j) (hi : 1 ≤ i) (q : Tree) : j ≤ jump (pair w q) i := by
  induction w using (InvImage.wf rank (wellFounded_lt (α := Ordinal.{0}))).induction generalizing i j q with
  | h w ih =>
    cases i with
    | zero => omega
    | succ n =>
      have ne : w ≠ leaf := by have h := r.size; intro e; subst w; simp [len] at h
      obtain ⟨u,b⟩ := last w q n ne
      have sm := ((moves _).2 (shift_ne ne n)).trans_eq (shift_rank _ _)
      have aux {a : ℕ} (ha : 1 ≤ a) (le : a ≤ depth (shift (pair w q) (n+1)))
          (p : Job (left (shift w n)) a j) : j ≤ jump (pair w q) (n+1) :=
        ((ih _ sm p ha u).trans (jump_mono _ le)).trans b
      cases r with
      | stop => exact jump_ge _ _
      | @skip x v _ _ tail =>
        have big : 3 ≤ len (pair x v) := by rw [len]; have := tail.size; omega
        exact aux hi (by have := step_size big q (n+1); omega) (tail.pass x n)
      | @doH a x v _ _ h tail =>
        have big : 3 ≤ len (pair x v) := by rw [len]; have := tail.size; omega
        have le := step_size big q (n+1)
        cases a with
        | leaf => rw [H] at tail; exact aux (by omega) (by omega) (tail.pass x n)
        | pair b c =>
          cases b with
          | leaf =>
            rw [H] at tail
            exact aux hi (by omega) (Job.copies h n tail)
          | pair d e =>
            rcases Sub.desc d e c x h n with kept|shrunk
            · exact aux hi (by omega) (Job.first h.ne n kept tail)
            rw [H] at tail
            exact aux hi (by omega) (Job.first h.ne n shrunk tail)

theorem chainSub (j : ℕ) : Sub (chain j) (chain j) := by
  induction j with
  | zero => exact .nil _
  | succ j ih => exact .keep (.nil _) ih

theorem sub3 (j : ℕ) : Sub (W (j+2)) (left (shift (tree 3) j)) := by
  obtain ⟨v,e⟩ := three_child j
  rw [e]; exact .keep (chainSub _) (.nil _)



inductive FiniteJob : Tr → ℕ → ℕ → Prop
  | stop {w : Tr} {i : ℕ} (size : 2 ≤ len w) : FiniteJob w i i
  | skip {x v : Tr} {i y : ℕ} (tail : FiniteJob v i y) : FiniteJob (pair x v) i y
  | doH {a : ℕ} {x v : Tr} {i y : ℕ} (emb : Sub (chain a) x) (tail : FiniteJob v (H (chain (a+1)) i) y) : FiniteJob (pair x v) i y

variable {j k : ℕ}

theorem FiniteJob.size (h : FiniteJob w i j) : 2 ≤ len w := by
  induction h with
  | stop s => exact s
  | _ => rw [len]; omega

theorem FiniteJob.grow (h : FiniteJob w i j) : FiniteJob (right w) i j := by
  induction h with
  | stop s => exact .stop (s.trans (lr _).1)
  | @skip x v i j tail ih =>
    cases x with
    | leaf => exact .skip tail
    | pair => rw [right_pair,left]; exact .skip (.skip ih)
  | @doH a x v i j h r ih =>
    cases x with
    | leaf => exact .doH h r
    | pair => rw [right_pair,left]; exact .doH h.grow (.skip ih)

theorem FiniteJob.pass (r : FiniteJob v i j) (x : Tr) (n : ℕ) : FiniteJob (left (shift (pair x v) n)) i j := by
  by_cases h : x = leaf
  · subst x
    have fixed : shift (pair leaf v) n = pair leaf v := by
      induction n with
      | zero => rfl
      | succ j ih => rw [shift_succ,ih]; rfl
    rw [fixed,left]; exact r
  induction n with
  | zero => rw [shift_zero,Lpair h]; exact .skip r.grow
  | succ i ih => rw [stage h]; exact .skip ih.grow

theorem FiniteJob.copies {a : ℕ} (h : Sub (pair leaf (chain a)) x) (n : ℕ)
    (r : FiniteJob v ((H (chain (a+1)))^[n+1] i) j) : FiniteJob (left (shift (pair x v) n)) i j := by
  induction n generalizing i with
  | zero => rw [shift_zero,Lpair h.ne]; exact .doH (h.drop 0) r.grow
  | succ m ih => rw [stage h.ne]; exact .doH (h.drop _) (ih (i:=H (chain (a+1)) i) r).grow

theorem FiniteJob.sound (r : FiniteJob w i j) (hi : 1 ≤ i) (q : Tree) : j ≤ jump (pair w q) i := by
  induction w using (InvImage.wf rank (wellFounded_lt (α := Ordinal.{0}))).induction generalizing i j q with
  | h w ih =>
    cases i with
    | zero => omega
    | succ n =>
      have ne : w ≠ leaf := by have h := r.size; intro e; subst w; simp [len] at h
      obtain ⟨u,b⟩ := last w q n ne
      have sm := ((moves _).2 (shift_ne ne n)).trans_eq (shift_rank _ _)
      have aux {a : ℕ} (ha : 1 ≤ a) (le : a ≤ depth (shift (pair w q) (n+1)))
          (p : FiniteJob (left (shift w n)) a j) : j ≤ jump (pair w q) (n+1) :=
        ((ih _ sm p ha u).trans (jump_mono _ le)).trans b
      cases r with
      | stop => exact jump_ge _ _
      | @skip x v _ _ tail =>
        have big : 3 ≤ len (pair x v) := by rw [len]; have := tail.size; omega
        exact aux hi (by have := step_size big q (n+1); omega) (tail.pass x n)
      | @doH a x v _ _ h tail =>
        have big : 3 ≤ len (pair x v) := by rw [len]; have := tail.size; omega
        have le := step_size big q (n+1)
        cases a with
        | zero =>
          have c : H (chain (0+1)) (n+1) ≤ 3*(n+1) := by
            rw [chain,H,chain]
            have e (i : ℕ) : (H leaf)^[i] (n+1) = n+1+i := by
              induction i with
              | zero => rfl
              | succ k ih => rw [Function.iterate_succ_apply',H,ih,Nat.add_assoc]
            rw [e]; omega
          exact aux (Nat.le_trans (by omega : 1 ≤ n+1+1) (hbig _ _ hi)) (c.trans le) (tail.pass x n)
        | succ k =>
          rw [chain,H] at tail
          exact aux hi (by omega) (FiniteJob.copies (a:=k) h n tail)

theorem low4 (i s : ℕ) (hs : 1 ≤ s) (he : s ≤ 2^(2^(i+1))) : H (chain (i+3)) s ≤ jump (tree 4) (i+1) := by
  obtain ⟨u,b⟩ := last (tree 3) (tree 3) i (tree_ne 2)
  have big : s ≤ depth (shift (tree 4) (i+1)) := he.trans (depth_tower 1 i)
  have task : FiniteJob (left (shift (tree 3) i)) s (H (chain (i+3)) s) := by
    change FiniteJob (left (shift (pair (tree 2) (tree 2)) i)) _ _
    obtain ⟨t,e⟩ := shift_pair (tree 2) (tree 2) i
    rw [e,Lpair (shift_ne (tree_ne 1) i),left_two]
    have u := (shifts (tree 3) i).1
    change len (tree 3) ≤ len (shift (pair (tree 2) (tree 2)) i) at u
    rw [e,len] at u
    have g := (lr t).1
    have ht : 3 ≤ len (tree 3) := by decide
    exact .doH (a:=i+2) (chainSub _) (.stop (by omega))
  exact ((task.sound hs u).trans (jump_mono _ big)).trans b

theorem low5 (i : ℕ) (v : Tr) : H (W (i+2)) (i+2) ≤ jump (pair (tree 4) v) (i+1) := by
  obtain ⟨u,b⟩ := last (tree 4) v i (tree_ne 3)
  have big := step_size (u:=tree 4) (by decide) v (i+1)
  have task : Job (left (shift (tree 4) i)) (i+2) (H (W (i+2)) (i+2)) := by
    change Job (left (shift (pair (tree 3) (tree 3)) i)) _ _
    obtain ⟨t,e⟩ := shift_pair (tree 3) (tree 3) i
    rw [e,Lpair (shift_ne (tree_ne 2) i)]
    have u := (shifts (tree 4) i).1
    change len (tree 4) ≤ len (shift (pair (tree 3) (tree 3)) i) at u
    rw [e,len] at u
    have g := (lr t).1
    have ht : 4 ≤ len (tree 4) := by decide
    exact .doH (sub3 i) (.stop (by omega))
  exact ((task.sound (by omega) u).trans (jump_mono _ (by omega))).trans b

theorem lowV {n : ℕ} (h : 1 ≤ n) : V (n+1) ≤ jump (tree 5) n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Veq]; exact low5 i (tree 4)

theorem loInt {x s : ℕ} (hx : 2 ≤ x) (h : x ≤ depth (tree 5)+1) (hs : 1 ≤ s) (ht : s ≤ 2^(2^(x-1))) {z : ℕ} (hz : 2 ≤ z) (ze : z ≤ H (chain (x+1)) s + x + 1) :
    V z < depth (tree 7) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hx
  rw [show i+2-1=i+1 by omega] at ht
  have u := (low4 i s hs ht).trans (jump_mono _ (show i+1 ≤ depth (tree 5) by omega))
  have v : H (chain (i+3)) s + (i+2) ≤ depth (tree 5)+1+jump (tree 4) (depth (tree 5)) := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
  have w := (lowV (show 1 ≤ j by omega)).trans (jump_mono _ ((Nat.le_of_succ_le_succ ze).trans v))
  rw [exponent_step (n:=5) rfl,exponent_step (n:=4) rfl]
  exact w.trans_lt (Nat.lt_add_of_pos_left (Nat.succ_pos _))

end Googology.Fusible.LogBounds
