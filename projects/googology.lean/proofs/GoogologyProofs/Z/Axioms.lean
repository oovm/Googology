import GoogologyProofs.Z.Sequent

noncomputable section
namespace Googology.Z.First.Omega
open Ordinal Expr Z2
open scoped Ordinal

namespace Der
variable {Γ : Set Expr} {n i j k : Nat} {a b c : Expr}

theorem konst (h : Small i a) (b : Expr) :
    Der n (ω+1+1+1+1) {arrow a (arrow b a)} := by
  apply introImp (Set.mem_singleton _)
  apply introImp (a := b) (b := a) (by simp)
  exact ident h (by simp) (by simp)

theorem subst (x : Small i a) (y : Small j b) (z : Small k c) :
    Der n (ω+1+1+1+1+1+1+1+1+1)
      {arrow (arrow a (arrow b c)) (arrow (arrow a b) (arrow a c))} := by
  apply introImp (Set.mem_singleton _)
  apply introImp (a := arrow a b) (b := arrow a c) (by simp)
  apply introImp (a := a) (b := c) (by simp)
  apply useImp (a := a) (b := arrow b c) (by simp)
  · exact (ident x (by simp) (by simp)).raise (le_self_add.trans le_self_add)
  apply useImp (a := b) (b := c) (by simp)
  · apply useImp (a := a) (b := b) (by simp)
    · exact ident x (by simp) (by simp)
    · exact ident y (by simp) (by simp)
  · exact (ident z (by simp) (by simp)).raise le_self_add

theorem double (h : Small i a) :
    Der n (ω+1+1+1+1+1) {arrow (arrow (arrow a (.const false)) (.const false)) a} := by
  apply introImp (Set.mem_singleton _)
  apply useImp (a := arrow a (.const false)) (b := .const false) (by simp)
  · apply introImp (a := a) (b := .const false) (by simp)
    exact ident h (by simp) (by simp)
  · exact .truth (by simp [dual])

theorem spec {f : Nat → Expr} (t : Nat) (h : Small i (f t)) :
    Der n (ω+1+1+1) {arrow (conj f) (f t)} := by
  apply introImp (Set.mem_singleton _)
  apply useAt (f := f) t (by simp)
  exact ident h (by simp) (by simp)

theorem distribute {f : Nat → Expr} (x : Small i a) (y : ∀ t, Small j (f t)) :
    Der n (ω+1+1+1+1+1+1+1)
      {arrow (conj fun t => arrow a (f t)) (arrow a (conj f))} := by
  apply introImp (Set.mem_singleton _)
  apply introImp (a := a) (b := conj f) (by simp)
  apply every (f := f) (by simp)
  intro t
  apply useAt (f := fun t => arrow a (f t)) t (by simp)
  apply useImp (a := a) (b := f t) (by simp)
  · exact ident x (by simp) (by simp)
  · exact ident (y t) (by simp) (by simp)

theorem replace (v : Env) (p : Formula) (x y : Nat) :
    Der n (ω+1+1+1+1) {(arrow (.const (decide (x = y)))
      (arrow (read (push x v) p) (read (push y v) p)))} := by
  apply introImp (Set.mem_singleton _)
  by_cases e : x = y
  · subst y
    apply introImp (a := read (push x v) p) (b := read (push x v) p) (by simp)
    exact ident (read_small p (push x v)) (by simp) (by simp)
  · exact .truth (by simp [dual,e])

end Der

/-- The arithmetic axioms, except substitution and induction, are
    propositional combinations of evaluated numerical comparisons. -/
def ground : Formula → Prop
  | .bot | .eq .. | .lt .. => True
  | .imp p q => ground p ∧ ground q
  | _ => False

theorem ground_truth {p : Formula} (g : ground p) (v : Env) {Γ : Set Expr} :
    (p.holds v (fun _ _ => False) → read v p ∈ Γ → Der 0 (Der.allowance (depth p)) Γ) ∧
    (¬p.holds v (fun _ _ => False) → (read v p).dual ∈ Γ → Der 0 (Der.allowance (depth p)) Γ) := by
  induction p generalizing Γ with
  | bot => exact ⟨fun h => False.elim h, fun _ m => .truth m⟩
  | eq | lt =>
    constructor <;> intro h m <;> simp only [Formula.holds] at h <;>
      exact .truth (by simpa [read,dual,h] using m)
  | all | sets | mem => cases g
  | imp p q ih jh =>
    have le : ∀ {a b : Nat}, a ≤ b → Der.allowance a ≤ Der.allowance b := by
      intro a b l
      induction l with
      | refl => exact le_rfl
      | step _ h => exact h.trans (le_self_add.trans le_self_add)
    have u := le (le_max_left (depth p) (depth q))
    have t := le (le_max_right (depth p) (depth q))
    simp only [read,depth,Der.allowance]
    constructor
    · intro h m
      apply Der.introImp m
      by_cases a : p.holds v (fun _ _ => False)
      · exact ((jh g.2).1 (h a) (by simp)).raise t
      · exact ((ih g.1).2 a (by simp)).raise u
    · intro h m
      have l := Classical.byContradiction (p := p.holds v (fun _ _ => False))
        (fun a => h fun x => (a x).elim)
      exact (Der.useImp m (((ih g.1).1 l (by simp)).raise u)
        (((jh g.2).2 (fun y => h fun _ => y) (by simp)).raise t)).raise le_self_add

end Googology.Z.First.Omega
