import GoogologyProofs.Z2.SelfOrder

namespace Googology.Z2.Hereditary
open Digits

def Lift (r : ℕ → ℕ → Prop) (x y : ℕ) :=
  (∃ i, digit x i < digit y i ∧ ∀ j, r i j → digit x j = digit y j) ∨
  (digit x = digit y ∧ x < y)

theorem lift_iff (P : Presentation) (x y) :
    Lift P.earlier x y ↔ P.omegaPower.earlier x y := by
  rw [P.power_order]
  exact or_congr Iff.rfl (and_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩ Iff.rfl)

theorem outside {n x : ℕ} (h : x ≤ n) {i} (g : ¬i < n) : digit x i = 0 := by
  have b := Nat.unpair_left_le x
  simp [digit,show ¬i < x.unpair.1 by omega]

theorem finite {n x y} (r : ℕ → ℕ → Prop) (b : x ≤ n) (c : y ≤ n) :
    Lift r x y ↔
      (∃ i, i < n ∧ digit x i < digit y i ∧
        ∀ j, j < n → (¬r i j ∨ digit x j = digit y j)) ∨
      ((∀ i, i < n → digit x i = digit y i) ∧ x < y) := by
  have eq (i) (g : ¬ i < n) := (outside b g).trans (outside c g).symm
  constructor
  · rintro (⟨i,h,e⟩ | ⟨e,h⟩)
    · exact .inl ⟨i,of_not_not (fun g => h.ne (eq i g)),h,
        fun j _ => or_iff_not_imp_left.mpr (fun l => e j (of_not_not l))⟩
    · exact .inr ⟨fun i _ => congrFun e i,h⟩
  · rintro (⟨i,_,h,e⟩ | ⟨e,h⟩)
    · exact .inl ⟨i,h,fun j g => if l : j < n then (e j l).resolve_left
        (not_not.mpr g) else eq j l⟩
    · exact .inr ⟨funext fun i => if l : i < n then e i l else eq i l,h⟩

theorem local_eq {r s : ℕ → ℕ → Prop} {n x y} (b : x ≤ n) (c : y ≤ n)
    (e : ∀ i j, i < n → j < n → (r i j ↔ s i j)) : Lift r x y ↔ Lift s x y := by
  rw [finite r b c,finite s b c]
  exact or_congr (exists_congr fun i => and_congr_right fun hi =>
    and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun hj =>
      or_congr (not_congr (e i j hi hj)) Iff.rfl)) Iff.rfl

theorem stable (n : ℕ) {m k : ℕ} (a : n ≤ m) (b : n ≤ k) {x y : ℕ}
    (hx : x < n) (hy : y < n) : (tower m).earlier x y ↔ (tower k).earlier x y := by
  induction n generalizing m k x y with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ k =>
        rw [tower,tower,← lift_iff,← lift_iff]
        exact local_eq (n := n) (by omega) (by omega)
          (fun _ _ h l => ih (by omega) (by omega) h l)

def Earlier (x y : ℕ) := (tower (x+y+1)).earlier x y

theorem stage {n x y : ℕ} (hx : x < n) (hy : y < n) :
    Earlier x y ↔ (tower n).earlier x y :=
  stable (max x y + 1) (by omega) (by omega) (by omega) (by omega)

theorem unfold_order (x y : ℕ) : Earlier x y ↔ Lift Earlier x y := by
  rw [Earlier,tower,← lift_iff]
  exact local_eq (n := x+y) (by omega) (by omega) (fun _ _ h k => (stage h k).symm)

theorem linear (x y) : Earlier x y ∨ x = y ∨ Earlier y x := by
  let n := x+y+1
  have a : x < n := by omega
  have b : y < n := by omega
  rw [stage a b,stage b a]
  exact (tower n).linear x y

theorem trans {x y z} (a : Earlier x y) (b : Earlier y z) : Earlier x z := by
  let n := x+y+z+1
  have l : x < n := by omega
  have m : y < n := by omega
  have r : z < n := by omega
  exact (stage l r).mpr ((tower n).trans ((stage l m).mp a) ((stage m r).mp b))

def bit (t i j : ℕ) := digit t (Nat.pair i j) = 1
def Table (n t : ℕ) :=
  ∀ x, x < n → ∀ y, y < n → (bit t x y ↔ Lift (bit t) x y)

theorem correct {n t : ℕ} (h : Table n t) {x y} (a : x < n) (b : y < n) :
    bit t x y ↔ Earlier x y := by
  suffices ∀ k, k ≤ n → ∀ i j, i < k → j < k → (bit t i j ↔ Earlier i j) from
    this n le_rfl _ _ a b
  intro k
  induction k with
  | zero => intros;omega
  | succ k ih =>
    intro l i j u v
    rw [h i (by omega) j (by omega),unfold_order]
    exact local_eq (n := k) (by omega) (by omega) (ih (by omega))

theorem tabulate (r : ℕ → ℕ → Prop) (n : ℕ) :
    ∃ t, ∀ i j, i < n → j < n → (bit t i j ↔ r i j) := by
  classical
  let f := fun z : ℕ => if z.unpair.1 < n ∧ z.unpair.2 < n ∧ r z.unpair.1 z.unpair.2
    then 1 else 0
  have support : FiniteDigits f := by
    refine ⟨Nat.pair n n + 1,fun i hi => ?_⟩
    unfold f
    split
    next h =>
      have l := Nat.pair_lt_pair_left i.unpair.2 h.1
      have g := Nat.pair_lt_pair_right n h.2.1
      rw [Nat.pair_unpair] at l
      omega
    · rfl
  let P := Natural.presentation
  let u : Vector P := ⟨f,support,fun i h => ((Ordinal.typein_lt_type P.earlier i).not_ge h).elim⟩
  obtain ⟨t,e⟩ := onto P u
  have eq (i j) (a : i < n) (b : j < n) : bit t i j ↔ r i j := by
    have q : digit t = f := congrArg Subtype.val e
    simp [bit,q,f,a,b]
  exact ⟨t,eq⟩

theorem exists_table (n : ℕ) : ∃ t, Table n t := by
  obtain ⟨t,eq⟩ := tabulate Earlier n
  exact ⟨t,fun i a j b => (eq i j a b).trans ((unfold_order i j).trans
    (local_eq a.le b.le (fun _ _ l r => (eq _ _ l r).symm)))⟩

end Googology.Z2.Hereditary
