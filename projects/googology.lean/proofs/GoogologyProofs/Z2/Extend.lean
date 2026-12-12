import GoogologyProofs.Z2.Natural

namespace Googology.Z2
open Formula

theorem Term.fixed {a : Term} {k} (ha : a.scopedAt k)
    {σ : Nat → Term} (h : ∀ i, i < k → σ i = .var i) : a.sub σ = a := by
  induction a with
  | var i => exact h i ha
  | zero => rfl
  | succ a ih => exact congrArg Term.succ (ih ha)
  | add a b ih jh => exact congrArg₂ Term.add (ih ha.1) (jh ha.2)
  | mul a b ih jh => exact congrArg₂ Term.mul (ih ha.1) (jh ha.2)

theorem Formula.fixed {p : Formula} {k} (a : arithmetic k p)
    {σ : Nat → Term} (h : ∀ i, i < k → σ i = .var i) : p.sub σ = p := by
  induction p generalizing k σ with
  | bot => rfl
  | eq _ _ | lt _ _ => simp only [sub,Term.fixed a.1 h,Term.fixed a.2 h]
  | mem _ _ | sets _ _ => exact False.elim a
  | imp _ _ ih jh => exact congrArg₂ imp (ih a.1 h) (jh a.2 h)
  | all _ ih =>
    apply congrArg Formula.all
    apply ih (k := k+1) a
    intro i l
    cases i with
    | zero => rfl
    | succ i =>
      change (σ i).shift = _
      rw [h i (by omega)];rfl

theorem Formula.rename_arith {p : Formula} {k} (a : arithmetic k p)
    (σ : Nat → Nat) : p.rename σ = p := by
  induction p generalizing k with
  | bot | eq | lt => rfl
  | mem _ _ | sets _ _ => exact False.elim a
  | imp _ _ ih jh => exact congrArg₂ imp (ih a.1) (jh a.2)
  | all _ ih => exact congrArg Formula.all (ih (k := k+1) a)

theorem Term.shift_sub (t : Term) (σ : Nat → Term) :
    t.shift.sub (up σ) = (t.sub σ).shift := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih => exact congrArg Term.succ ih
  | add _ _ ih jh => exact congrArg₂ Term.add ih jh
  | mul _ _ ih jh => exact congrArg₂ Term.mul ih jh

namespace From
variable {Γ : List Formula} {p q : Formula}

theorem right (h : From Γ (both p q)) : From Γ q := by
  apply From.mp (.known (.dne q))
  apply discharge
  apply From.mp h.add
  exact (hyp (by simp : neg q ∈ neg q :: Γ)).weaken _

theorem setGen (h : From (Γ.map Formula.shiftSet) p) : From Γ (sets p) := by
  induction Γ generalizing p with
  | nil => exact .known (.setGen (close h))
  | cons a Γ ih =>
    have f := ih (p := imp a.shiftSet p) (discharge h)
    have b : From Γ (imp a (sets p)) := .mp (.known (.setDist _ _)) f
    exact .mp b.add (.hyp (by simp))

theorem useSet (h : From Γ (someS p)) (k : From (p :: Γ.map Formula.shiftSet) q.shiftSet) :
    From Γ q := by
  apply From.mp (.known (.dne q))
  apply discharge
  apply From.mp h.add
  apply setGen
  apply discharge
  have v : From (p :: (neg q).shiftSet :: Γ.map Formula.shiftSet) q.shiftSet :=
    (discharge k).add.add.mp (.hyp (by simp))
  exact .mp (.hyp (p := (neg q).shiftSet) (by simp)) v

theorem move {a b : Term} {i} (e : From Γ (.eq a b)) (m : From Γ (.mem a i)) :
    From Γ (.mem b i) := .mp (.mp (.known (.replace (.mem (.var 0) i) a b)) e) m

end From

namespace Extend
abbrev v := Term.var
def positive (y : Term) := someN (eq y.shift (.succ (v 0)))
def test (p : Formula) (y x : Term) :=
  all (imp (eq x.shift (.succ (v 0))) (all (imp (eq y.shift.shift (.succ (v 0))) p)))
def edge (p : Formula) (y x : Term) := both (positive y) (test p y x)
def code (p : Formula) := edge p (v 0) (v 1)

variable {p : Formula} (a : arithmetic 2 p)
include a

theorem edge_sub (σ : Nat → Term) (y x : Term) :
    (edge p y x).sub σ = edge p (y.sub σ) (x.sub σ) := by
  have fix : p.sub (Term.up (Term.up σ)) = p := by
    apply Formula.fixed a
    intro i l
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  simp only [edge,positive,test,both,someN,neg,sub,Term.shift_sub,fix]
  rfl

theorem arith : arithmetic 2 (code p) := by
  have weak {q : Formula} {k l} (h : arithmetic k q) (b : k ≤ l) : arithmetic l q := by
    have term {t : Term} {i j} (s : t.scopedAt i) (le : i ≤ j) : t.scopedAt j := by
      induction t with
      | var _ => exact Nat.lt_of_lt_of_le s le
      | zero => exact True.intro
      | succ _ ih => exact ih s
      | add _ _ ih jh | mul _ _ ih jh => exact ⟨ih s.1,jh s.2⟩
    induction q generalizing k l with
    | bot => trivial
    | mem _ _ | sets _ _ => exact False.elim h
    | eq _ _ | lt _ _ => exact ⟨term h.1 b,term h.2 b⟩
    | imp _ _ ih jh => exact ⟨ih h.1 b,jh h.2 b⟩
    | all _ ih => exact ih (k := k+1) (l := l+1) h (by omega)
  have more : arithmetic 4 p := weak a (by decide)
  simp [code,edge,positive,test,both,someN,neg,arithmetic,Term.scopedAt,Term.shift,Term.sub,v,more]

theorem relation (y x : Nat) : rel (code p) y x ↔
    (∃ b, y = b+1) ∧ ∀ a, x = a+1 → ∀ b, y = b+1 → rel p b a := by
  unfold rel code edge
  rw [holds_both,positive,holds_someN]
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  apply imp_congr Iff.rfl
  apply forall_congr'
  intro j
  exact imp_congr Iff.rfl (rel_iff a _ _ j i)

end Extend
end Googology.Z2
