module

public import GoogologyProofs.Fusible.Logarithm
public import GoogologyProofs.Fusible.TowerUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dyadic profiles for any solution of the half-delay logarithmic equation.
The endpoint argument only evaluates the recurrence on the indicated intervals. -/

@[expose] public noncomputable section
namespace Googology.Fusible.LogBounds
open Googology.Fusible.Dyadic Googology.Fusible.Dyadic.Tree
set_option maxHeartbeats 1200000

/-- The half-delay logarithmic function. The enclosing namespace's f is
instead the unit-delay distance, so use the qualified name outside LogBounds. -/
def f : ℝ → ℝ := logValue (a := 1/2) (b := 2) (by norm_num) (by norm_num) 1

theorem f_rule : LogRule (1/2) 2 1 f := logRule _ _ _

theorem f_eq_logarithmic : f = Googology.Fusible.p := rfl

variable (g : ℝ → ℝ) (r : LogRule (1/2) 2 1 g)

def δ (x : ℝ) := (2:ℝ)^(-g x)

include r in
theorem neg {x : ℝ} (h : x < 0) : δ g x = -x := by
  rw [δ,r.1 x h,neg_neg,Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

include r in
theorem step {x : ℝ} (h : 0 ≤ x) : δ g x = 1/2*δ g (x-δ g (x-1/2)) := by
  unfold δ
  rw [r.2 x h,neg_add,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_neg_one,one_div]

inductive Profile (g : ℝ → ℝ) : Tree → ℝ → ℝ → Prop
  | line {x h} (eq : ∀ t : ℝ, 0 ≤ t → t < h → δ g (x+t) = h-t) : Profile g leaf x h
  | build {p q x h} (hx : 0 ≤ x) (a : Profile g p (x-1/2) h) (b : Profile g q (x-h) h) :
      Profile g (pair p q) x h
  | copy {p x h y} (a : Profile g p x h)
      (eq : ∀ t : ℝ, 0 ≤ t → t < h/2 → δ g (y+t) = (1/2)*δ g (x+2*t)) : Profile g p y (h/2)

variable {g} {x h : ℝ} {t : Tree}

theorem Profile.line_eq (m : Profile g leaf x h) (u : ℝ) (hu : 0 ≤ u) (lt : u < h) :
    δ g (x+u) = h-u := by
  generalize he : leaf = p at m
  induction m generalizing u with
  | line eq => exact eq _ hu lt
  | build => contradiction
  | copy a eq ih => rw [eq _ hu lt,ih _ (by linarith) (by linarith) he]; ring

include r in
theorem Profile.halves (m : Profile g t x h) (pos : 0 < h) :
    Profile g (right t) (x+h/2) (h/2) ∧ (t ≠ leaf → Profile g (left t) x (h/2)) := by
  induction m with
  | @line x h eq =>
    refine ⟨.line ?_,fun ne => (ne rfl).elim⟩
    intro u hu lt
    rw [add_assoc, eq _ (by linarith) (by linarith)]; ring
  | @copy p x h y a eq ih =>
    specialize ih (by linarith)
    constructor
    · apply Profile.copy ih.1
      intro u hu lt
      rw [add_assoc,eq _ (by linarith) (by linarith),
        show x+2*(h/2/2+u) = x+h/2+2*u by ring]
    intro ne
    exact .copy (ih.2 ne) (fun u hu lt => eq u hu (by linarith))
  | @build p q x h hx a b ia ib =>
    specialize ia pos
    specialize ib pos
    have rightPart : ∀ {v}, Profile g v x (h/2) → Profile g (pair (right p) v) (x+h/2) (h/2) := by
      intro v l
      apply Profile.build (by linarith)
      · rw [show x+h/2-1/2 = x-1/2+h/2 by ring]; exact ia.1
      rw [add_sub_cancel_right]; exact l
    cases p with
    | leaf =>
      have l : Profile g q x (h/2) := by
        apply Profile.copy b
        intro u hu lt
        rw [step g r (by linarith : 0 ≤ x+u),show x+u-1/2 = x-1/2+u by ring,
          a.line_eq u hu (by linarith),show x+u-(h-u) = x-h+2*u by ring]
      exact ⟨rightPart l,fun _ => l⟩
    | pair v w =>
      have l : Profile g (pair (left (pair v w)) (right q)) x (h/2) := by
        apply Profile.build hx (ia.2 (by simp))
        rw [show x-h/2 = x-h+h/2 by ring]; exact ib.1
      exact ⟨rightPart l,fun _ => l⟩

include r in
theorem Profile.endpoint (m : Profile g t x h) (pos : 0 < h) : δ g x = h * tick (depth t) := by
  induction t using (measure depth).wf.induction generalizing x h with
  | h t ih =>
    cases t with
    | leaf => simpa [depth,tick] using m.line_eq 0 le_rfl pos
    | pair p q =>
      have e := ih (left (pair p q)) (by change depth _ < depth _; rw [depth_pair p q]; omega)
        ((m.halves r pos).2 (by simp)) (by linarith : 0 < h/2)
      rw [e,depth_pair p q,tick_step]; ring

variable (g)

include r in
theorem native_tree (n : ℕ) : Profile g (tree n) ((n:ℝ)/2-1/2) (1/2) := by
  induction n with
  | zero =>
    apply Profile.line
    intro u _ lt
    rw [neg g r (by push_cast; linarith : (↑(0:ℕ):ℝ)/2-1/2+u < 0)]; push_cast; ring
  | succ n ih =>
    rw [tree,Nat.cast_succ,show ((n:ℝ)+1)/2-1/2 = n/2 by ring]
    exact .build (by positivity) ih ih

include r in
theorem native (n : ℕ) : g (n/2 : ℝ) = 1 + (depth (tree (n+1)) : ℝ) := by
  have h := (native_tree g r (n+1)).endpoint r (by norm_num)
  rw [Nat.cast_succ,show ((n:ℝ)+1)/2-1/2 = n/2 by ring,δ,tick] at h
  have e := congrArg (Real.logb 2) h
  rw [Real.logb_rpow (by norm_num) (by norm_num),← pow_succ',Real.logb_pow,one_div,Real.logb_inv,Real.logb_self_eq_one (by norm_num),Nat.cast_succ] at e
  linarith

include r in
theorem atTwo : g 2 = ((depth (tree 5)+1 : ℕ):ℝ) := by
  have e := native g r 4
  rw [show (↑(4:ℕ):ℝ)/2 = 2 by norm_num,add_comm 1,←Nat.cast_succ] at e
  exact e

include r in
theorem atThree : g 3 = ((depth (tree 7)+1 : ℕ):ℝ) := by
  have e := native g r 6
  rw [show (↑(6:ℕ):ℝ)/2 = 3 by norm_num,add_comm 1,←Nat.cast_succ] at e
  exact e

/-- The natural value at every nonnegative integer. -/
theorem integer (n : ℕ) : f n = ((depth (tree (2*n+1))+1 : ℕ):ℝ) := by
  have e := native f f_rule (2*n)
  rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*n/2 = n by ring,add_comm 1,←Nat.cast_succ] at e
  exact e

theorem f_zero : f 0 = 2 := by
  have h := integer 0
  rw [Nat.cast_zero] at h
  change f 0 = ((depth (tree 1)+1 : ℕ):ℝ) at h
  rw [h,tree,depth_pair,tree,left,depth]; norm_num

theorem f_one : f 1 = 11 := by
  have h := integer 1
  rw [Nat.cast_one] at h
  change f 1 = ((depth (tree 3)+1 : ℕ):ℝ) at h
  rw [h,exponent_two]; norm_num

end Googology.Fusible.LogBounds
