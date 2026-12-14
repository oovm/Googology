import GoogologyProofs.Z.FirstBound

noncomputable section
namespace Googology.Z.First.Omega
open Ordinal
open scoped Ordinal

abbrev Height := Ordinal.{0}

/-- Binary connectives use the first branch and a constant tail. -/
inductive Expr where
  | const (b : Bool)
  | lit (i x : Nat) (b : Bool)
  | conj (f : Nat → Expr)
  | disj (f : Nat → Expr)

namespace Expr

def dual : Expr → Expr
  | .const b => .const (!b)
  | .lit i x b => .lit i x (!b)
  | .conj f => .disj fun n => (f n).dual
  | .disj f => .conj fun n => (f n).dual

@[simp] theorem twice (a : Expr) : a.dual.dual = a := by
  induction a <;> simp_all [dual]

/-- A finite bound on all branches, including the branches of an ω-rule. -/
inductive Small : Nat → Expr → Prop where
  | const {n b} : Small n (.const b)
  | lit {n i x b} : Small n (.lit i x b)
  | conj {n f} : (∀ i, Small n (f i)) → Small (n+1) (.conj f)
  | disj {n f} : (∀ i, Small n (f i)) → Small (n+1) (.disj f)

theorem Small.flip {a n} (h : Small n a) : Small n a.dual := by
  induction h with
  | const => exact .const
  | lit => exact .lit
  | conj _ ih => exact .disj ih
  | disj _ ih => exact .conj ih

theorem Small.raise {a n m} (h : Small n a) (l : n ≤ m) : Small m a := by
  induction h generalizing m with
  | const => exact .const
  | lit => exact .lit
  | conj _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .conj fun i => ih i (by omega)
  | disj _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .disj fun i => ih i (by omega)

end Expr

open Expr

/-- One-sided sequents. Keeping the principal formula permits repeated
    use at other numerical arguments. Height and cut complexity are independent. -/
inductive Der (n : Nat) : Height → Set Expr → Prop where
  | truth {α Γ} : const true ∈ Γ → Der n α Γ
  | clash {α Γ i x b} : lit i x b ∈ Γ → lit i x (!b) ∈ Γ → Der n α Γ
  | all {α Γ f} {b : Nat → Height} : conj f ∈ Γ →
      (∀ i, b i < α) → (∀ i, Der n (b i) (insert (f i) Γ)) → Der n α Γ
  | any {α Γ f i β} : disj f ∈ Γ → β < α →
      Der n β (insert (f i) Γ) → Der n α Γ
  | cut {α Γ a k β γ} : k < n → Small k a → β < α → γ < α →
      Der n β (insert a Γ) → Der n γ (insert a.dual Γ) → Der n α Γ

namespace Der
variable {n m : Nat} {α β : Height} {Γ Δ : Set Expr}

theorem lift (d : Der n α Γ) (s : Γ ⊆ Δ) (l : α ≤ β) (r : n ≤ m) :
    Der m β Δ := by
  induction d generalizing Δ β with
  | truth h => exact .truth (s h)
  | clash h k => exact .clash (s h) (s k)
  | @all _ _ _ b h t _ ih =>
    exact .all (b := b) (s h) (fun i => (t i).trans_le l)
      (fun i => ih i (Set.insert_subset_insert s) le_rfl)
  | @any _ _ _ j _ h t _ ih => exact .any (i := j) (s h) (t.trans_le l) (ih (Set.insert_subset_insert s) le_rfl)
  | cut k a t u _ _ ih jh =>
    exact .cut (k.trans_le r) a (t.trans_le l) (u.trans_le l)
      (ih (Set.insert_subset_insert s) le_rfl) (jh (Set.insert_subset_insert s) le_rfl)

theorem weaken (d : Der n α Γ) (s : Γ ⊆ Δ) : Der n α Δ := d.lift s le_rfl le_rfl

theorem raise (d : Der n α Γ) (l : α ≤ β) : Der n β Γ := d.lift (Set.Subset.refl _) l le_rfl

/-- Invert a conjunction everywhere it may be used, at no height cost. -/
theorem invert {f : Nat → Expr} (i : Nat) (d : Der n α Γ)
    (s : Γ ⊆ insert (conj f) Δ) (u : f i ∈ Δ) : Der n α Δ := by
  induction d generalizing Δ with
  | truth h => exact .truth ((Set.mem_insert_iff.mp (s h)).resolve_left (by simp))
  | clash h k =>
    exact .clash ((Set.mem_insert_iff.mp (s h)).resolve_left (by simp))
      ((Set.mem_insert_iff.mp (s k)).resolve_left (by simp))
  | @all _ _ _ b h t _ ih =>
    rcases Set.mem_insert_iff.mp (s h) with e|m
    · cases e
      exact (ih i (Set.insert_subset (Set.mem_insert_of_mem _ u) s) u).raise (t i).le
    · refine .all m t fun j => ih j ?_ (Set.mem_insert_of_mem _ u)
      rw [Set.insert_comm (conj f)]
      exact Set.insert_subset_insert s
  | @any _ _ _ j _ h t _ ih =>
    refine .any (i := j) ((Set.mem_insert_iff.mp (s h)).resolve_left (by simp)) t
      (ih ?_ (Set.mem_insert_of_mem _ u))
    rw [Set.insert_comm (conj f)]
    exact Set.insert_subset_insert s
  | cut k a t w _ _ ih jh =>
    refine .cut k a t w (ih ?_ (Set.mem_insert_of_mem _ u)) (jh ?_ (Set.mem_insert_of_mem _ u))
    all_goals rw [Set.insert_comm (conj f)]; exact Set.insert_subset_insert s

end Der
end Googology.Z.First.Omega
