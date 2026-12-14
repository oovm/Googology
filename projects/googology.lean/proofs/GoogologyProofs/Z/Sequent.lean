import GoogologyProofs.Z.Read

noncomputable section
namespace Googology.Z.First.Omega
open Ordinal Expr Z2
open scoped Ordinal

namespace Der
variable {Γ : Set Expr} {n k : Nat} {α : Height} {a b : Expr} {f : Nat → Expr}

theorem choose (i : Nat) (m : disj f ∈ Γ) (d : Der n α (insert (f i) Γ)) :
    Der n (α+1) Γ := .any (i := i) m (lt_add_one _) d

theorem every (m : conj f ∈ Γ) (d : ∀ i, Der n α (insert (f i) Γ)) :
    Der n (α+1) Γ :=
  .all (b := fun _ => α) m (fun _ => lt_add_one _) d

theorem introImp (m : arrow a b ∈ Γ)
    (d : Der n α (insert a.dual (insert b Γ))) : Der n (α+1+1) Γ := by
  apply choose 1 m
  exact choose (f := fork a.dual b) 0 (Set.mem_insert_of_mem _ m) d

theorem useImp (m : (arrow a b).dual ∈ Γ)
    (l : Der n α (insert a Γ)) (r : Der n α (insert b.dual Γ)) : Der n (α+1) Γ := by
  rw [dual_arrow] at m
  apply every m
  intro i
  cases i
  · exact l
  · exact r

theorem useAt (i : Nat) (m : (conj f).dual ∈ Γ) (d : Der n α (insert (f i).dual Γ)) :
    Der n (α+1) Γ :=
  choose (f := fun j => (f j).dual) i m d

def allowance : Nat → Height
  | 0 => 0
  | k+1 => allowance k + 1 + 1

theorem allowance_lt (k : Nat) : allowance k < ω := by
  induction k with
  | zero => exact omega0_pos
  | succ k ih =>
    exact isPrincipal_add_omega0 (isPrincipal_add_omega0 ih one_lt_omega0) one_lt_omega0

theorem identity (h : Small k a) (x : a ∈ Γ) (y : a.dual ∈ Γ) :
    Der n (allowance k) Γ := by
  induction h generalizing Γ with
  | @const _ b => cases b; exact .truth y; exact .truth x
  | lit => exact .clash x y
  | @conj k f _ ih =>
    apply every x
    intro i
    apply useAt (f := f) i (Set.mem_insert_of_mem _ y)
    exact ih i (by simp) (by simp)
  | @disj k f _ ih =>
    apply every (f := fun j => (f j).dual) y
    intro i
    apply choose (f := f) i (Set.mem_insert_of_mem _ x)
    exact ih i (by simp) (by simp)

theorem ident (h : Small k a) (x : a ∈ Γ) (y : a.dual ∈ Γ) :
    Der n ω Γ := (identity h x y).raise (allowance_lt _).le

end Der
end Googology.Z.First.Omega
