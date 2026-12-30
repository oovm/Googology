module

public import GoogologyProofs.Fusible.Dyadic
public import GoogologyProofs.Fusible.Height
public import GoogologyProofs.Fusible.Tame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The interval calculus interpreted in the original real function f.
Copy transports every point in a half-open interval, not just its endpoints. -/

@[expose] public section
namespace Googology.Fusible.Dyadic
open Googology.Fusible.Dyadic.Tree

inductive Models : Tree → ℝ → ℝ → Prop
  | line {x h} (eq : ∀ t : ℝ, 0 ≤ t → t < h → f (x+t) = h-t) : Models leaf x h
  | build {p q x h} (hx : 0 ≤ x) (a : Models p (x-1) h) (b : Models q (x-h) h) :
      Models (pair p q) x h
  | copy {p x h y} (a : Models p x h)
      (eq : ∀ t : ℝ, 0 ≤ t → t < h/2 → f (y+t) = (1/2)*f (x+2*t)) : Models p y (h/2)

variable {x h : ℝ} {t : Tree}

theorem Models.line_eq (m : Models leaf x h) (u : ℝ) (hu : 0 ≤ u) (lt : u < h) :
    f (x+u) = h-u := by
  generalize he : leaf = p at m
  induction m generalizing u with
  | line eq => exact eq _ hu lt
  | build => contradiction
  | copy a eq ih => rw [eq _ hu lt,ih _ (by linarith) (by linarith) he]; ring

theorem Models.halves (m : Models t x h) (pos : 0 < h) :
    Models (right t) (x+h/2) (h/2) ∧ (t ≠ leaf → Models (left t) x (h/2)) := by
  induction m with
  | @line x h eq =>
    refine ⟨.line ?_,fun ne => (ne rfl).elim⟩
    intro u hu lt
    rw [add_assoc, eq _ (by linarith) (by linarith)]; ring
  | @copy p x h y a eq ih =>
    specialize ih (by linarith)
    constructor
    · apply Models.copy ih.1
      intro u hu lt
      rw [add_assoc,eq _ (by linarith) (by linarith),
        show x+2*(h/2/2+u) = x+h/2+2*u by ring]
    intro ne
    exact .copy (ih.2 ne) (fun u hu lt => eq u hu (by linarith))
  | @build p q x h hx a b ia ib =>
    specialize ia pos
    specialize ib pos
    have rightPart : ∀ {v}, Models v x (h/2) → Models (pair (right p) v) (x+h/2) (h/2) := by
      intro v l
      apply Models.build (by linarith)
      · rw [show x+h/2-1 = x-1+h/2 by ring]; exact ia.1
      rw [add_sub_cancel_right]; exact l
    cases p with
    | leaf =>
      have l : Models q x (h/2) := by
        apply Models.copy b
        intro u hu lt
        rw [f_step (by linarith : 0 ≤ x+u),show x+u-1 = x-1+u by ring,
          a.line_eq u hu (by linarith),show x+u-(h-u) = x-h+2*u by ring]
      exact ⟨rightPart l,fun _ => l⟩
    | pair v w =>
      have l : Models (pair (left (pair v w)) (right q)) x (h/2) := by
        apply Models.build hx (ia.2 (by simp))
        rw [show x-h/2 = x-h+h/2 by ring]; exact ib.1
      exact ⟨rightPart l,fun _ => l⟩

theorem Models.endpoint (m : Models t x h) (pos : 0 < h) : f x = h * tick (depth t) := by
  induction t using (measure depth).wf.induction generalizing x h with
  | h t ih =>
    cases t with
    | leaf => simpa [depth,tick] using m.line_eq 0 le_rfl pos
    | pair p q =>
      have e := ih (left (pair p q)) (by change depth _ < depth _; rw [depth_pair p q]; omega)
        ((m.halves pos).2 (by simp)) (by linarith : 0 < h/2)
      rw [e,depth_pair p q,tick_step]; ring

theorem models_tree (n : ℕ) : Models (tree n) ((n:ℝ)-1) 1 := by
  induction n with
  | zero =>
    apply Models.line
    intro u _ lt
    rw [f_neg (by push_cast; linarith)]; push_cast; ring
  | succ n ih =>
    rw [tree,Nat.cast_succ,add_sub_cancel_right]
    exact .build (by positivity) ih ih

theorem f_integer (n : ℕ) : f n = tick (depth (tree (n+1))) := by
  simpa using (models_tree (n+1)).endpoint one_pos

end Googology.Fusible.Dyadic
