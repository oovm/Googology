import GoogologyProofs.Z2.Hereditary

namespace Googology.Z2.Seeded
open Digits Hereditary Radix

theorem lift_strict {r : ℕ → ℕ → Prop} (h : Strict r) : Strict (Lift r) := by
  constructor
  · intro x y
    classical
    by_cases e : digit x = digit y
    · rcases lt_trichotomy x y with l|l|l
      · exact .inl (.inr ⟨e,l⟩)
      · exact .inr (.inl l)
      · exact .inr (.inr (.inr ⟨e.symm,l⟩))
    let f := (Finset.range (x+y)).filter (fun i => digit x i ≠ digit y i)
    have mem (i) : i ∈ f ↔ digit x i ≠ digit y i := by
      rw [Finset.mem_filter,Finset.mem_range,and_iff_right_of_imp]
      exact fun ne => of_not_not (fun g => ne ((outside (show x ≤ x+y by omega) g).trans
        (outside (show y ≤ x+y by omega) g).symm))
    obtain ⟨i,ne⟩ := Function.ne_iff.mp e
    obtain ⟨j,m,l⟩ := h.maximum f ⟨i,(mem i).mpr ne⟩
    have k (i) (u : r j i) : digit x i = digit y i :=
      Classical.byContradiction fun v => l i ((mem i).mpr v) u
    rcases lt_or_gt_of_ne ((mem j).mp m) with a|a
    · exact .inl (.inl ⟨j,a,k⟩)
    · exact .inr (.inr (.inl ⟨j,a,fun i u => (k i u).symm⟩))
  · rintro x y z (⟨i,l,e⟩|⟨e,l⟩) (⟨j,u,k⟩|⟨k,u⟩)
    · rcases h.linear i j with a|rfl|a
      · exact .inl ⟨j,(e j a).trans_lt u,fun t b => (e t (h.trans a b)).trans (k t b)⟩
      · exact .inl ⟨i,l.trans u,fun t b => (e t b).trans (k t b)⟩
      · exact .inl ⟨i,l.trans_eq (k i a),fun t b => (e t b).trans (k t (h.trans a b))⟩
    · exact .inl ⟨i,l.trans_eq (congrFun k i),fun t b => (e t b).trans (congrFun k t)⟩
    · exact .inl ⟨j,(congrFun e j).trans_lt u,fun t b => (congrFun e t).trans (k t b)⟩
    · exact .inr ⟨e.trans k,l.trans u⟩
  · rintro x (⟨_,l,_⟩|⟨_,l⟩) <;> exact Nat.lt_irrefl _ l

def Base (x : ℕ) := x.unpair.1 = 0

theorem square (a : ℕ) : Nat.pair 0 a = a*a := by
  cases a <;> simp [Nat.pair]

theorem unpack_base {x : ℕ} (h : Base x) : x = x.unpair.2*x.unpair.2 := by
  rw [← square,← show x.unpair.1 = 0 from h,Nat.pair_unpair]

theorem base_digit {x : ℕ} (h : Base x) (i) : digit x i = 0 := by
  simp [digit,show x.unpair.1 = 0 from h]

variable (Q : Presentation)

def Step (r : ℕ → ℕ → Prop) (x y : ℕ) :=
  (Base x ∧ (¬Base y ∨ Q.earlier x.unpair.2 y.unpair.2)) ∨
  (¬Base x ∧ ¬Base y ∧ Lift r x y)

theorem inside {r x y} (a : Base x) (b : Base y) :
    Step Q r x y ↔ Q.earlier x.unpair.2 y.unpair.2 := by simp [Step,a,b]

theorem outside_base {r x y} (a : ¬Base x) (b : ¬Base y) :
    Step Q r x y ↔ Lift r x y := by simp [Step,a,b]

theorem step_strict {r} (h : Strict r) : Strict (Step Q r) := by
  have t := lift_strict h
  constructor
  · intro x y
    by_cases a : Base x <;> by_cases b : Base y
    · rw [inside Q a b,inside Q b a]
      exact (Q.linear _ _).imp_right (Or.imp_left fun e =>
        Nat.pairEquiv.symm.injective (Prod.ext (a.trans b.symm) e))
    · exact .inl (.inl ⟨a,.inl b⟩)
    · exact .inr (.inr (.inl ⟨b,.inl a⟩))
    · rw [outside_base Q a b,outside_base Q b a];exact t.linear _ _
  · rintro x y z (⟨a,b⟩|⟨a,b,l⟩) (⟨c,d⟩|⟨c,d,k⟩)
    · exact .inl ⟨a,d.imp_right (Q.trans (b.resolve_left (not_not.mpr c)))⟩
    · exact .inl ⟨a,.inl d⟩
    · exact (b c).elim
    · exact .inr ⟨a,d,t.trans l k⟩
  · rintro x (⟨a,b⟩|⟨_,_,l⟩)
    · exact Q.wf.irrefl.irrefl _ (b.resolve_left (not_not.mpr a))
    · exact t.irrefl _ l

def stage : ℕ → ℕ → ℕ → Prop
  | 0 => Nat.lt
  | n+1 => Step Q (stage n)

theorem stage_strict (n) : Strict (stage Q n) := by
  induction n with
  | zero => exact ⟨lt_trichotomy,fun a b => Nat.lt_trans a b,Nat.lt_irrefl⟩
  | succ _ ih => exact step_strict Q ih

theorem locality {r s : ℕ → ℕ → Prop} {n x y} (b : x ≤ n) (c : y ≤ n)
    (e : ∀ i j, i < n → j < n → (r i j ↔ s i j)) : Step Q r x y ↔ Step Q s x y :=
  or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (local_eq b c e)))

theorem stable (n : ℕ) {m k : ℕ} (a : n ≤ m) (b : n ≤ k) {x y : ℕ}
    (hx : x < n) (hy : y < n) : stage Q m x y ↔ stage Q k x y := by
  induction n generalizing m k x y with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ k =>
        rw [stage,stage]
        exact locality Q (n := n) (by omega) (by omega)
          (fun _ _ h l => ih (by omega) (by omega) h l)

def Earlier (x y : ℕ) := stage Q (x+y+1) x y

theorem agrees {n x y : ℕ} (hx : x < n) (hy : y < n) :
    Earlier Q x y ↔ stage Q n x y :=
  stable Q (max x y + 1) (by omega) (by omega) (by omega) (by omega)

theorem unfold_order (x y : ℕ) : Earlier Q x y ↔ Step Q (Earlier Q) x y := by
  rw [Earlier,stage]
  exact locality Q (n := x+y) (by omega) (by omega) (fun _ _ h k => (agrees Q h k).symm)

theorem strict : Strict (Earlier Q) where
  linear x y := by
    let n := x+y+1
    have a : x < n := by omega
    have b : y < n := by omega
    rw [agrees Q a b,agrees Q b a]
    exact (stage_strict Q n).linear x y
  trans := by
    intro x y z a b
    let n := x+y+z+1
    have l : x < n := by omega
    have m : y < n := by omega
    have r : z < n := by omega
    exact (agrees Q l r).mpr ((stage_strict Q n).trans ((agrees Q l m).mp a) ((agrees Q m r).mp b))
  irrefl x := (stage_strict Q (x+x+1)).irrefl x

end Googology.Z2.Seeded
