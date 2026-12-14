import GoogologyProofs.Z.Omega

noncomputable section
namespace Googology.Z.First.Omega
open Ordinal Expr
open scoped Ordinal

/-- Choose the disjunctive side for recursion. At rank zero, the only
    difficult initial sequent is a pair of complementary literals. -/
inductive Side (n : Nat) : Expr → Prop where
  | no : Side n (.const false)
  | atom {i x b} : Side n (.lit i x b)
  | orF {f k} : k < n → (∀ i, Small k (f i)) → Side n (.disj f)

namespace Der
variable {n k : Nat} {α β : Height} {a : Expr} {Γ Δ : Set Expr}

private theorem swap_sub {a b : Expr} (s : Γ ⊆ insert a Δ) :
    insert b Γ ⊆ insert a (insert b Δ) := by
  rw [Set.insert_comm a]
  exact Set.insert_subset_insert s

private theorem finish (e : Der n β (insert a.dual Δ)) (m : a.dual ∈ Δ) :
    Der n (β + 1 + α) Δ :=
  (e.weaken (Set.insert_subset m (Set.Subset.refl _))).raise
    ((le_self_add).trans (le_self_add))

theorem reduce (side : Side n a) (d : Der n α Γ)
    (s : Γ ⊆ insert a Δ) (e : Der n β (insert a.dual Δ)) :
    Der n (β + 1 + α) Δ := by
  induction d generalizing Δ with
  | truth h =>
    rcases Set.mem_insert_iff.mp (s h) with rfl|m
    · cases side
    · exact .truth m
  | @clash _ _ i x b h l =>
    rcases Set.mem_insert_iff.mp (s h) with rfl|m
    · have u := (Set.mem_insert_iff.mp (s l)).resolve_left (by cases b <;> simp)
      exact finish e u
    rcases Set.mem_insert_iff.mp (s l) with rfl|t
    · apply finish e
      simpa [dual] using m
    exact .clash m t
  | @all _ _ f b h l _ ih =>
    rcases Set.mem_insert_iff.mp (s h) with rfl|m
    · cases side
    refine .all (b := fun i => β+1+b i) m (fun i => add_lt_add_of_le_of_lt le_rfl (l i)) fun i => ?_
    exact ih i (swap_sub s) (e.weaken (Set.insert_subset_insert (Set.subset_insert _ _)))
  | @any _ _ f i b h l _ ih =>
    have g := ih (swap_sub s) (e.weaken (Set.insert_subset_insert (Set.subset_insert _ _)))
    have lt : β+1+b < β+1+_ := add_lt_add_of_le_of_lt le_rfl l
    rcases Set.mem_insert_iff.mp (s h) with rfl|m
    · cases side with
      | orF k u =>
        refine .cut (γ := β) k (u i) lt ?_ g ?_
        · exact (lt_add_one β).trans_le (le_self_add)
        · exact invert (f := fun j => (f j).dual) i e
            (Set.insert_subset_insert (Set.subset_insert _ _)) (Set.mem_insert _ _)
    · exact .any (i := i) m lt g
  | cut k a t u _ _ ih jh =>
    refine .cut k a (add_lt_add_of_le_of_lt le_rfl t) (add_lt_add_of_le_of_lt le_rfl u)
      (ih (swap_sub s) ?_) (jh (swap_sub s) ?_)
    all_goals exact e.weaken (Set.insert_subset_insert (Set.subset_insert _ _))

theorem orient (h : Small n a) : Side n a ∨ Side n a.dual := by
  cases h with
  | @const _ b => cases b; exact .inl .no; exact .inr .no
  | lit => exact .inl .atom
  | conj t => exact .inr (.orF (Nat.lt_succ_self _) (fun i => (t i).flip))
  | disj t => exact .inl (.orF (Nat.lt_succ_self _) t)

def cost (α : Height) : Height := ω ^ (α+1)

theorem cost_lt (h : β < α) : cost β < cost α :=
  (isNormal_opow one_lt_omega0).strictMono (Order.succ_lt_succ h)

theorem cost_join {γ : Height} (l : β < α) (r : γ < α) :
    cost β + 1 + cost γ < cost α := by
  have p := isPrincipal_add_omega0_opow (α+1)
  have u : 1 < cost α := by
    simpa only [opow_zero,cost] using
      (isNormal_opow one_lt_omega0).strictMono (show (0 : Height) < α+1 from
        zero_le.trans_lt (lt_add_one α))
  exact p (p (cost_lt l) u) (cost_lt r)

/-- One reduction removes all cuts of maximum rank at once. -/
theorem lower (d : Der (n+1) α Γ) : Der n (cost α) Γ := by
  induction d with
  | truth m => exact .truth m
  | clash l r => exact .clash l r
  | @all _ _ _ b h l _ ih =>
    exact .all (b := fun i => cost (b i)) h (fun i => cost_lt (l i)) ih
  | @any _ _ _ i _ h l _ ih => exact .any (i := i) h (cost_lt l) ih
  | @cut _ _ a k _ _ l h r s _ _ ih jh =>
    by_cases u : k < n
    · exact .cut u h (cost_lt r) (cost_lt s) ih jh
    have eq : k = n := by omega
    subst k
    rcases orient h with m|m
    · exact (reduce m ih (Set.Subset.refl _) jh).raise (cost_join s r).le
    · rw [← twice a] at ih
      exact (reduce m jh (Set.Subset.refl _) ih).raise (cost_join r s).le

theorem cost_small (h : α < ε₀) : cost α < ε₀ := by
  have p := isPrincipal_add_omega0_opow (ε₀ : Height)
  rw [omega0_opow_epsilon] at p
  have l := p h (one_lt_omega0.trans (omega0_lt_epsilon _))
  exact ((isNormal_opow one_lt_omega0).strictMono l).trans_eq (omega0_opow_epsilon _)

theorem eliminate (d : Der n α Γ) (h : α < ε₀) : ∃ β < ε₀, Der 0 β Γ := by
  induction n generalizing α with
  | zero => exact ⟨α,h,d⟩
  | succ n ih => exact ih d.lower (cost_small h)

end Der
end Googology.Z.First.Omega
