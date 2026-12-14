import GoogologyProofs.Z.Translate
import GoogologyProofs.Z.FirstBound

noncomputable section
namespace Googology.Z.Sorts
open Z2 Arithmetic Uniform Ordinal

/-- From order two on the least-element sentence is closed over its
    predicate. Order one uses the open induction schema. Order zero
    designates the number domain with its usual comparison. -/
def accepts : Nat → Formula → Prop
  | 0,p => p = natural
  | 1,p => First.TI p
  | n+2,p => Proves (finite n) (Form.include₂ (least p))

def acceptsOmega (p : Formula) := Proves unrestricted (Form.include₂ (least p))

/-- The reference ordinal only uses recursive arithmetic well-orders
    with a proof of the specified sentence. -/
structure Line where
  code : Formula
  arith : Formula.arithmetic 2 code
  recursive : ComputablePred (fun t : Nat × Nat => rel code t.1 t.2)
  wellOrder : IsWellOrder Nat (rel code)

def Line.height (P : Line) := @Ordinal.type Nat (rel P.code) P.wellOrder

def norm (A : Formula → Prop) : O := ⨆ P : {P : Line // A P.code}, P.val.height
def pto (n : Nat) := norm (accepts n)
def omega := norm acceptsOmega

theorem open_sentence (n : Nat) {p : Formula} (a : Formula.arithmetic 2 p) :
    Proves (finite n) (Form.include₂ (least p)) ↔
      Proves (finite n) (Form.include₂ (Arithmetic.inductionOn p)) := by
  let q := Arithmetic.inductionOn p
  have eq : (Form.include₂ q).instAt 0 0 = Form.include₂ q := by
    have e : q.instSet 0 = q := by
      simp only [q,Arithmetic.inductionOn,Formula.instSet,Z2.progressive,Z2.smaller,
        Z2.excluded,Formula.neg,Formula.rename,rename_arith a,push]
    have h := Form.include_rename q (changeAt 0 (push 0 id))
    change Form.include₂ (q.instSet 0) = (Form.include₂ q).instAt 0 0 at h
    exact h.symm.trans (congrArg Form.include₂ e)
  have b := (in_finite (Form.include₂ q) n).mpr
    ((Form.include_level _).trans (Nat.le_add_left _ _))
  constructor
  · intro d
    have t : Proves (finite n) ((Form.include₂ q).instAt 0 0) :=
      .mp (.setSpec 0 (Nat.zero_le n) b) d
    exact eq ▸ t
  · exact fun d => .setGen (Nat.zero_le n) d

theorem admits (n : Nat) {p : Formula} (a : Formula.arithmetic 2 p) :
    accepts n p ↔ ∃ e : Evidence p, e.cost ≤ n := by
  match n with
  | 0 =>
    constructor
    · intro h
      change p = natural at h
      subst p
      exact ⟨.nat,le_rfl⟩
    · rintro ⟨e,l⟩
      cases e with
      | nat => rfl
      | proof d =>
        have h := d.level_le.trans l
        simp [Arithmetic.inductionOn,Form.include₂,Form.level,excluded,Formula.neg] at h
  | 1 => exact (First.evidence_iff a).symm
  | n+2 =>
    rw [accepts,open_sentence n a,finite_iff]
    constructor
    · rintro ⟨d,l⟩
      exact ⟨.proof d,l⟩
    · rintro ⟨e,h⟩
      cases e with
      | nat =>
        exact ((First.induction_iff Natural.presentation.arith).mpr
          First.Number.natural_ti).weaken (by omega)
      | proof d => exact ⟨d,h⟩

theorem admits_omega {p : Formula} (a : Formula.arithmetic 2 p) :
    acceptsOmega p ↔ Nonempty (Evidence p) := by
  rw [acceptsOmega,compact]
  constructor
  · rintro ⟨n,d⟩
    obtain ⟨e,_⟩ := (admits (n+2) a).mp d
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact ⟨e.cost,(admits (e.cost+2) a).mpr ⟨e,Nat.le_add_right _ _⟩⟩

def line (P : OrderCode) : Line :=
  ⟨P.code,P.arith,P.recursive,inferInstanceAs (IsWellOrder Nat P.earlier)⟩

def present (P : Line) (e : Evidence P.code) : OrderCode where
  code := P.code
  arith := P.arith
  recursive := P.recursive
  linear := by
    let _ := P.wellOrder
    intro x y
    exact trichotomous_of (rel P.code) x y
  trans := by
    let _ := P.wellOrder
    intro x y z h k
    exact _root_.trans_of (rel P.code) h k
  evidence := e

theorem exact_finite (n : Nat) : pto n = finitePTO n := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨P,d⟩
    obtain ⟨e,k⟩ := (admits n P.arith).mp d
    exact Ordinal.le_iSup (fun Q : theory.Entry n => theory.height Q) ⟨present P e,k⟩
  · apply Ordinal.iSup_le
    rintro ⟨P,h⟩
    exact Ordinal.le_iSup (fun Q : {Q : Line // accepts n Q.code} => Q.val.height)
      ⟨line P,(admits n P.arith).mpr ⟨P.evidence,h⟩⟩

theorem exact_omega : omega = omegaPTO := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨P,d⟩
    obtain ⟨e⟩ := (admits_omega P.arith).mp d
    exact Ordinal.le_iSup OrderCode.height (present P e)
  · apply Ordinal.iSup_le
    intro P
    exact Ordinal.le_iSup (fun Q : {Q : Line // acceptsOmega Q.code} => Q.val.height)
      ⟨line P,(admits_omega P.arith).mpr ⟨P.evidence⟩⟩

theorem union : omega = ⨆ n, pto n := by
  rw [exact_omega,exhausted]
  exact congrArg iSup (funext exact_finite).symm

end Googology.Z.Sorts
