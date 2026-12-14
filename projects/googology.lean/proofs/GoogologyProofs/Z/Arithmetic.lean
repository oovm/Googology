import GoogologyProofs.Z.SecondOrder
import GoogologyProofs.Z.Calibration

noncomputable section
namespace Googology.Z.Arithmetic
open Z2 Uniform Ordinal

/-- The zero-cost comparison is the ordinary order of the number domain.
    All other comparisons require a derivation of induction with a free
    unary predicate. The same certificates are used at every bound. -/
inductive Evidence : Formula → Type where
  | nat : Evidence natural
  | proof {p} (d : Deriv (Form.include₂ (inductionOn p))) : Evidence p

def Evidence.cost {p} : Evidence p → Nat
  | .nat => 0
  | .proof d => d.cost

theorem Evidence.wf {p} (e : Evidence p) (a : Formula.arithmetic 2 p) :
    WellFounded (rel p) := by
  cases e with
  | nat => exact Nat.lt_wfRel.wf
  | @proof p d =>
    apply (least_iff a (fun _ => 0) (fun _ _ => False)).mp
    intro X
    let E : Env := fun _ _ _ => False
    have h := (Form.holds_include _ (fun _ => 0) (put E 0 X)).mp (d.sound _ _)
    exact h

/-- An unrestricted finite-type presentation. There is no global bound
    on types in this definition and the matrix does not occur in it. -/
structure OrderCode where
  code : Formula
  arith : Formula.arithmetic 2 code
  recursive : ComputablePred (fun t : Nat × Nat => rel code t.1 t.2)
  linear : ∀ x y, rel code x y ∨ x = y ∨ rel code y x
  trans : ∀ {x y z}, rel code x y → rel code y z → rel code x z
  evidence : Evidence code

namespace OrderCode
abbrev earlier (P : OrderCode) := rel P.code

instance (P : OrderCode) : IsWellOrder Nat P.earlier where
  wf := P.evidence.wf P.arith
  trichotomous x y l r := ((P.linear x y).resolve_left l).resolve_right r

def height (P : OrderCode) : O := type P.earlier

def base : OrderCode where
  code := natural
  arith := Natural.presentation.arith
  recursive := Natural.presentation.recursive
  linear := Natural.presentation.linear
  trans := Natural.presentation.trans
  evidence := .nat

theorem cost_zero (P : OrderCode) (h : P.evidence.cost ≤ 0) : P.code = natural := by
  obtain ⟨p,a,r,l,t,e⟩ := P
  cases e with
  | nat => rfl
  | proof d =>
    have u := d.level_le.trans h
    simp [inductionOn,Form.include₂,Form.level,excluded,Formula.neg] at u

theorem to_second (P : OrderCode) (h : P.evidence.cost ≤ 2) : Z2.Proves (least P.code) := by
  obtain ⟨p,a,r,l,t,e⟩ := P
  cases e with
  | nat => exact Natural.least_nat
  | proof d => exact (open_iff a).mp ⟨d,h⟩

end OrderCode

def theory : Theory where
  Entry n := {P : OrderCode // P.evidence.cost ≤ n}
  rel P := P.val.earlier
  recursive P := P.val.recursive
  wellOrder P := inferInstanceAs (IsWellOrder Nat P.val.earlier)
  weaken := fun h P => ⟨⟨P.val,P.property.trans h⟩,rfl⟩

def finitePTO (n : Nat) := theory.pto n
def omegaPTO : O := ⨆ P : OrderCode, P.height

theorem zero_pto : finitePTO 0 = omega0 := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨P,h⟩
    have e := P.cost_zero h
    exact (Theory.same_type (r := P.earlier) (s := OrderCode.base.earlier) _ _
      (congrArg rel e)).le.trans Natural.height.le
  · exact Natural.height.ge.trans
      (Ordinal.le_iSup (fun P : theory.Entry 0 => theory.height P) ⟨OrderCode.base,le_rfl⟩)

/-- Both directions preserve the comparison itself, not just its type. -/
theorem second_iff (r : Nat → Nat → Prop) :
    (∃ P : theory.Entry 2, theory.rel P = r) ↔
    ∃ P : Z2.Presentation, P.earlier = r := by
  constructor
  · rintro ⟨⟨P,h⟩,e⟩
    exact ⟨⟨P.code,P.arith,P.recursive,P.linear,P.trans,P.to_second h⟩,e⟩
  · rintro ⟨P,e⟩
    obtain ⟨d,h⟩ := (open_iff P.arith).mpr P.proof
    exact ⟨⟨⟨P.code,P.arith,P.recursive,P.linear,P.trans,.proof d⟩,h⟩,e⟩

theorem second_pto : finitePTO 2 = Z2.pto := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro P
    obtain ⟨Q,e⟩ := (second_iff _).mp ⟨P,rfl⟩
    exact (Theory.same_type (theory.wellOrder P) _ e.symm).le.trans (height_le Q)
  · apply Ordinal.iSup_le
    intro Q
    obtain ⟨P,e⟩ := (second_iff _).mpr ⟨Q,rfl⟩
    exact (Theory.same_type _ (theory.wellOrder P) e.symm).le.trans
      (Ordinal.le_iSup (fun P : theory.Entry 2 => theory.height P) P)

theorem exhausted : omegaPTO = ⨆ n, finitePTO n := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro P
    exact (Ordinal.le_iSup (fun Q : theory.Entry P.evidence.cost => theory.height Q)
      ⟨P,le_rfl⟩).trans (Ordinal.le_iSup finitePTO _)
  · apply Ordinal.iSup_le
    intro n
    apply Ordinal.iSup_le
    intro P
    exact Ordinal.le_iSup OrderCode.height P.val

abbrev matrixRank (b : Bound) := theory.family.rank (.inl b)
abbrev sequenceRank (w : Word) := theory.family.sequence.ordinalRank theory.family.word_wf w

theorem finite (n : Nat) :
    matrixRank (.finite (n+1)) = finitePTO n ∧ sequenceRank [1,n+1] = finitePTO n :=
  ⟨theory.finite n,theory.sequence_finite n⟩

theorem one : matrixRank (.finite 1) = omega0 ∧ sequenceRank [1,1] = omega0 :=
  zero_pto ▸ finite 0

theorem three : matrixRank (.finite 3) = Z2.pto ∧ sequenceRank [1,3] = Z2.pto :=
  second_pto ▸ finite 2

theorem limit : matrixRank .omega = omegaPTO ∧ sequenceRank [1] = omegaPTO :=
  ⟨theory.limit.trans exhausted.symm,theory.sequence_limit.trans exhausted.symm⟩

end Googology.Z.Arithmetic
