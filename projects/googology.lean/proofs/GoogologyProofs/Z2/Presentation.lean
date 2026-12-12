import GoogologyProofs.Z2.Calculus
import GoogologyProofs.VM.Rank
import Mathlib.Computability.RE

namespace Googology.Z2
open Formula Ordinal

def rel (p : Formula) (x y : Nat) :=
  p.holds (push x (push y (fun _ => 0))) (fun _ _ => False)

/-- A nonempty set has a least element, in contrapositive form:
if excluding all predecessors suffices to exclude x, the set is empty.
Inside the inner universal, variable 0 is the predecessor and 1 is x. -/
def excluded := neg (.mem (.var 0) 0)
def smaller (p : Formula) := all (imp p excluded)
def progressive (p : Formula) := all (imp (smaller p) excluded)
def least (p : Formula) := sets (imp (progressive p) (all excluded))

theorem rel_iff {p} (arith : arithmetic 2 p) (v S x y) :
    holds (push x (push y v)) S p ↔ rel p x y := by
  apply agree arith
  intro i l
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

theorem least_iff {p} (a : arithmetic 2 p) (v S) :
    holds v S (least p) ↔ WellFounded (rel p) := by
  change (∀ X : Nat → Prop, (∀ x, (∀ y, holds (push y (push x v)) (push X S) p → ¬X y) →
    ¬X x) → ∀ x, ¬X x) ↔ _
  simp only [rel_iff a]
  constructor
  · intro d
    have h := d (fun i => ¬Acc (rel p) i)
      (fun i ih no => no (Acc.intro i fun j l => Classical.byContradiction (ih j l)))
    exact ⟨fun i => Classical.byContradiction (h i)⟩
  · intro wf X step x
    exact wf.induction x step

theorem least_element {p} (a : arithmetic 2 p) (proof : Proves (least p))
    (X : Nat → Prop) (ne : ∃ x, X x) : ∃ x, X x ∧ ∀ y, rel p y x → ¬X y := by
  obtain ⟨x,hx⟩ := ne
  have wf := (least_iff a (fun _ => 0) (fun _ _ => False)).mp (proof.sound _ _)
  induction x using wf.induction with
  | h x ih =>
    by_cases pred : ∃ y, rel p y x ∧ X y
    · obtain ⟨y,l,h⟩ := pred
      exact ih y l h
    · exact ⟨x,hx,fun y l h => pred ⟨y,l,h⟩⟩

/-- The data contain a finite derivation, not a semantic well-order
certificate. The comparison algorithm need only be total recursive. -/
structure Presentation where
  code : Formula
  arith : arithmetic 2 code
  recursive : ComputablePred (fun t : Nat × Nat => rel code t.1 t.2)
  linear : ∀ x y, rel code x y ∨ x = y ∨ rel code y x
  trans : ∀ {x y z}, rel code x y → rel code y z → rel code x z
  proof : Proves (least code)

namespace Presentation
variable (P : Presentation)

abbrev earlier := rel P.code

theorem wf : WellFounded P.earlier :=
  (least_iff P.arith (fun _ => 0) (fun _ _ => False)).mp (P.proof.sound _ _)

instance : IsWellOrder Nat P.earlier where
  wf := P.wf
  trichotomous x y l r := ((P.linear x y).resolve_left l).resolve_right r

def machine : VM Nat Nat where
  exec y i x := x = i ∧ P.earlier x y

theorem instruction {x y : Nat} : P.machine.Step x y ↔ P.earlier x y :=
  ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨x,rfl,e⟩⟩

theorem terminates : P.machine.Terminates :=
  Subrelation.wf (fun e => P.instruction.mp e) P.wf

theorem paths : P.machine.Steps = P.earlier := by
  funext x y
  exact propext ⟨P.machine.sound_paths _ (fun _ _ e => P.instruction.mp e)
    (fun a b => P.trans a b),fun e => .single (P.instruction.mpr e)⟩

noncomputable def height := type P.earlier

theorem exact_rank (x) : P.machine.ordinalRank P.terminates x = typein P.earlier x :=
  (P.machine.covers_iff_rank P.terminates P.earlier (fun _ _ e => P.instruction.mp e)).mp
    (fun _ _ l => ⟨_,P.instruction.mpr l,.inl rfl⟩) x

theorem height_eq : P.height = ⨆ x, Order.succ (P.machine.ordinalRank P.terminates x) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro l
    obtain ⟨x,e⟩ := typein_surj P.earlier l
    have b := Ordinal.le_iSup (fun i => Order.succ (P.machine.ordinalRank P.terminates i)) x
    rw [P.exact_rank,e] at b
    exact (Order.lt_succ _).not_ge b
  · exact Ordinal.iSup_le fun i => Order.succ_le_iff.mpr
      ((P.exact_rank i).trans_lt (typein_lt_type _ i))

end Presentation

noncomputable def pto : Ordinal.{0} := ⨆ P : Presentation, P.height

theorem height_le (P : Presentation) : P.height ≤ pto := Ordinal.le_iSup Presentation.height P

theorem lt_pto {a : Ordinal.{0}} : a < pto ↔ ∃ P : Presentation, a < P.height :=
  Ordinal.lt_iSup_iff

end Googology.Z2
