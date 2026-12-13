import GoogologyProofs.Z2.EpsilonOrder

namespace Googology.Z2.EpsilonOrder
open Digits Hereditary Radix
open Seeded (Base)

def Support (t x y : ℕ) := ∀ i, 0 < digit x i → bit t i y

variable (Q : Presentation)

def Entry (t x y : ℕ) :=
  (Base y ∧ ((Base x ∧ Q.earlier x.unpair.2 y.unpair.2) ∨ (¬Base x ∧ Support t x y))) ∨
  (¬Base y ∧ ((Base x ∧ ¬Support t y x) ∨ (¬Base x ∧ Lift (bit t) x y)))

def Table (n t : ℕ) :=
  ∀ x, x < n → ∀ y, y < n → (bit t x y ↔ Entry Q t x y)

theorem as_mark {y} (b : Base y) : y = mark y.unpair.2 := by
  rw [mark,← show y.unpair.1 = 0 from b,Nat.pair_unpair]

theorem support_iff {t x y} (a : ¬Base x)
    (e : ∀ i, i < x → (bit t i y ↔ Cut Q y.unpair.2 i)) :
    Support t x y ↔ Cut Q y.unpair.2 x := by
  rw [cut_digit Q _ a]
  exact forall_congr' fun i => forall_congr' fun p => e i
    (by by_contra l;rw [outside le_rfl l] at p;omega)

theorem column {n t y} (h : Table Q n t) (b : Base y) (v : y < n)
    (x) (u : x < n) : bit t x y ↔ Cut Q y.unpair.2 x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [h x u y v]
    by_cases a : Base x
    · simp [Entry,b,a,cut_base Q _ a]
    · simp [Entry,b,a,support_iff Q a (fun i l => ih i l (l.trans u)) (t := t) (y := y)]

theorem entry_iff {t x y}
    (col : ∀ i j, i ≤ max x y → j ≤ max x y → Base j → (bit t i j ↔ Cut Q j.unpair.2 i))
    (eq : Lift (bit t) x y ↔ Lift (Earlier Q) x y) :
    Entry Q t x y ↔ Earlier Q x y := by
  rw [unfold_order,Step]
  by_cases a : Base x <;> by_cases b : Base y
  · simp [Entry,a,b,cut_base Q _ a]
  · simp [Entry,a,b,support_iff Q b (y := x) (t := t)
      (fun i l => col i x (by omega) (by omega) a)]
  · simp [Entry,a,b,support_iff Q a (y := y) (t := t)
      (fun i l => col i y (by omega) (by omega) b)]
  · simp [Entry,a,b,eq]

theorem correct {n t : ℕ} (h : Table Q n t) {x y} (a : x < n) (b : y < n) :
    bit t x y ↔ Earlier Q x y := by
  suffices ∀ k, k ≤ n → ∀ i j, i < k → j < k → (bit t i j ↔ Earlier Q i j) from
    this n le_rfl _ _ a b
  intro k
  induction k with
  | zero => intros;omega
  | succ k ih =>
    intro l i j u v
    rw [h i (by omega) j (by omega)]
    exact entry_iff Q (fun x y hx hy m => column Q h m (by omega) x (by omega))
      (local_eq (n := k) (by omega) (by omega) (ih (by omega)))

theorem exists_table (n : ℕ) : ∃ t, Table Q n t := by
  obtain ⟨t,eq⟩ := tabulate (Earlier Q) n
  refine ⟨t,fun i a j b => (eq i j a b).trans (entry_iff Q ?_ ?_).symm⟩
  · intro x y hx hy m
    rw [eq x y (by omega) (by omega)]
    exact (show Earlier Q x y ↔ Earlier Q x (mark y.unpair.2) by
      exact iff_of_eq (congrArg (Earlier Q x) (as_mark m))).trans (to_mark Q _ _)
  · exact local_eq (n := n) a.le b.le eq

end Googology.Z2.EpsilonOrder
