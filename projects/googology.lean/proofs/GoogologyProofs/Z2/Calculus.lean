import GoogologyProofs.Z2.Syntax

namespace Googology.Z2
open Formula

/-- The formula may itself contain set quantifiers. The new set variable
does not occur free on the right hand side of the biconditional. -/
def comprehension (p : Formula) :=
  someS (all (iffF (.mem (.var 0) 0) p.shiftSet))

def inductionF (p : Formula) :=
  imp (p.inst .zero) (imp (all (imp p (p.sub (push (.succ (.var 0)) (fun i => .var (i+1))))))
    (all p))

/-- Classical Hilbert calculus over the two-sorted arithmetic language.
Free variables in a theorem are parameters, never hypotheses. -/
inductive Proves : Formula → Prop where
  | k (p q) : Proves (imp p (imp q p))
  | s (p q r) : Proves (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | dne (p) : Proves (imp (neg (neg p)) p)
  | mp {p q} : Proves (imp p q) → Proves p → Proves q
  | gen {p} : Proves p → Proves (all p)
  | setGen {p} : Proves p → Proves (sets p)
  | spec (p t) : Proves (imp (all p) (inst p t))
  | setSpec (p i) : Proves (imp (sets p) (instSet p i))
  | dist (p q) : Proves (imp (all (imp p.shift q)) (imp p (all q)))
  | setDist (p q) : Proves (imp (sets (imp p.shiftSet q)) (imp p (sets q)))
  | refl (t) : Proves (eq t t)
  | replace (p a b) : Proves (imp (eq a b) (imp (inst p a) (inst p b)))
  | nonzero (a) : Proves (neg (eq (.succ a) .zero))
  | injective (a b) : Proves (imp (eq (.succ a) (.succ b)) (eq a b))
  | addZero (a) : Proves (eq (.add a .zero) a)
  | addSucc (a b) : Proves (eq (.add a (.succ b)) (.succ (.add a b)))
  | mulZero (a) : Proves (eq (.mul a .zero) .zero)
  | mulSucc (a b) : Proves (eq (.mul a (.succ b)) (.add (.mul a b) a))
  | ltZero (a) : Proves (neg (lt a .zero))
  | ltSucc (a b) : Proves (iffF (lt a (.succ b)) (imp (neg (lt a b)) (eq a b)))
  | induction (p) : Proves (inductionF p)
  | collect (p) : Proves (comprehension p)

namespace Formula

theorem holds_neg (v S p) : holds v S (neg p) ↔ ¬holds v S p := Iff.rfl

theorem holds_both (v S p q) : holds v S (both p q) ↔ holds v S p ∧ holds v S q := by
  classical
  change (¬(holds v S p → ¬holds v S q)) ↔ _
  simp

theorem holds_iff (v S p q) : holds v S (iffF p q) ↔ (holds v S p ↔ holds v S q) := by
  rw [iffF,holds_both,holds,holds]
  exact iff_iff_implies_and_implies.symm

theorem holds_someN (v S p) : holds v S (someN p) ↔ ∃ x, holds (push x v) S p := by
  simp only [someN,holds_neg,holds,Classical.not_forall,not_not]

theorem holds_someS (v S p) : holds v S (someS p) ↔ ∃ X, holds v (push X S) p := by
  simp only [someS,holds_neg,holds,Classical.not_forall,not_not]

theorem holds_shift (p : Formula) (v S x) : holds (push x v) S p.shift ↔ holds v S p :=
  holds_sub _ _ _ _

theorem holds_shiftSet (p : Formula) (v S X) : holds v (push X S) p.shiftSet ↔ holds v S p :=
  holds_rename _ _ _ _

end Formula

theorem comprehension_true (p : Formula) (v S) : holds v S (comprehension p) := by
  apply (holds_someS _ _ _).mpr
  refine ⟨fun n => holds (push n v) S p,?_⟩
  intro x
  rw [holds_iff,holds_shiftSet]
  exact Iff.rfl

theorem induction_true (p : Formula) (v S) : holds v S (inductionF p) := by
  intro base step x
  induction x with
  | zero => exact (holds_inst p .zero v S).mp base
  | succ x ih =>
    have h := (holds_sub _ _ _ _).mp (step x ih)
    have e : (fun i => (push (.succ (.var 0) : Term) (fun j => .var (j+1)) i).eval (push x v)) =
        push (x+1) v := by
      funext i;cases i <;> rfl
    rwa [e] at h

theorem Proves.sound {p} (d : Proves p) (v S) : holds v S p := by
  induction d generalizing v S with
  | k => exact fun a _ => a
  | s => exact fun h g a => h a (g a)
  | dne => exact Classical.byContradiction
  | mp _ _ ih jh => exact ih v S (jh v S)
  | gen _ ih => exact fun x => ih (push x v) S
  | setGen _ ih => exact fun X => ih v (push X S)
  | spec p t => exact fun h => (holds_inst p t v S).mpr (h _)
  | setSpec p i => exact fun h => (holds_instSet p i v S).mpr (h _)
  | dist p q => exact fun h a x => h x ((holds_shift p v S x).mpr a)
  | setDist p q => exact fun h a X => h X ((holds_shiftSet p v S X).mpr a)
  | refl => exact Eq.refl _
  | replace p a b =>
    intro e h
    rw [holds_inst] at h ⊢
    exact (show a.eval v = b.eval v from e) ▸ h
  | nonzero => exact Nat.succ_ne_zero _
  | injective => exact Nat.succ.inj
  | addZero => exact Nat.add_zero _
  | addSucc => exact Nat.add_succ _ _
  | mulZero => exact Nat.mul_zero _
  | mulSucc => exact Nat.mul_succ _ _
  | ltZero => exact Nat.not_lt_zero _
  | ltSucc a b =>
    rw [holds_iff]
    change (a.eval v < (b.eval v).succ) ↔ (¬a.eval v < b.eval v → a.eval v = b.eval v)
    omega
  | induction p => exact induction_true p v S
  | collect p => exact comprehension_true p v S

theorem consistent : ¬Proves bot := fun d => d.sound (fun _ => 0) (fun _ _ => False)

end Googology.Z2
