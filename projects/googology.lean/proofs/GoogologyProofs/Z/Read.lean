import GoogologyProofs.Z.Eliminate

noncomputable section
namespace Googology.Z.First.Omega
open Ordinal Expr Z2
open scoped Ordinal

abbrev Env := Nat → Nat

def fork (a b : Expr) : Nat → Expr
  | 0 => a
  | _+1 => b

def arrow (a b : Expr) := disj (fork a.dual b)

theorem fork_dual (a b : Expr) :
    (fun i => (fork a b i).dual) = fork a.dual b.dual := by
  funext i; cases i <;> rfl

@[simp] theorem dual_arrow (a b : Expr) : (arrow a b).dual = conj (fork a b.dual) := by
  simp [arrow,dual,fork_dual]

/-- Closed numerical atoms are evaluated; predicate arguments stay visible. -/
def read (v : Env) : Formula → Expr
  | .bot => .const false
  | .eq x y => .const (decide (x.eval v = y.eval v))
  | .lt x y => .const (decide (x.eval v < y.eval v))
  | .mem x i => .lit i (x.eval v) true
  | .imp p q => arrow (read v p) (read v q)
  | .all p => .conj fun i => read (push i v) p
  | .sets _ => .const false

def depth : Formula → Nat
  | .imp p q => max (depth p) (depth q) + 1
  | .all p => depth p + 1
  | _ => 0

theorem read_small (p : Formula) (v) : Small (depth p) (read v p) := by
  induction p generalizing v with
  | imp p q l r =>
    apply Small.disj
    intro i
    cases i with
    | zero => exact (l v).flip.raise (le_max_left _ _)
    | succ => exact (r v).raise (le_max_right _ _)
  | all p ih => exact .conj fun i => ih _
  | mem => exact .lit
  | _ => exact .const

theorem read_sub (p : Formula) (v : Env) (σ) :
    read v (p.sub σ) = read (fun i => (σ i).eval v) p := by
  induction p generalizing v σ with
  | all p ih => simp only [Formula.sub,read,ih,Term.eval_up]
  | _ => simp_all [Formula.sub,read,Term.eval_sub]

theorem read_inst (p : Formula) (v : Env) (t : Term) :
    read v (p.inst t) = read (push (t.eval v) v) p := by
  rw [Formula.inst,read_sub]
  congr 1
  funext i; cases i <;> rfl

theorem read_shift (p : Formula) (v : Env) (i) :
    read (push i v) p.shift = read v p := by
  rw [Formula.shift,read_sub];rfl

theorem read_succ (p : Formula) (v : Env) (i) :
    read (push i v) (p.sub (push (.succ (.var 0)) (fun j => .var (j+1)))) =
      read (push (i+1) v) p := by
  rw [read_sub]; congr 1
  funext j; cases j <;> rfl

end Googology.Z.First.Omega
