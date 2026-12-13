import GoogologyProofs.Z2.Fragment
import GoogologyProofs.Z2.Tower
import GoogologyProofs.Y.One.SpineRows

noncomputable section
namespace Googology.Z2.Fragment
open Ordinal BM4

/-- Restrict only the derivation; the recursive comparison and the VM
are the very same ones used by the full theory. -/
abbrev Certified (n : ℕ) := {P : Presentation // Proof n (least P.code)}

def bound (n : ℕ) : Ordinal.{0} := ⨆ P : Certified n, P.val.height

variable {m n : ℕ} {a : Ordinal.{0}}

theorem lt_bound : a < bound n ↔ ∃ P : Presentation, Proof n (least P.code) ∧ a < P.height := by
  rw [bound,Ordinal.lt_iSup_iff]
  exact ⟨fun ⟨P,h⟩ => ⟨P.val,P.property,h⟩,fun ⟨P,p,h⟩ => ⟨⟨P,p⟩,h⟩⟩

theorem height_bound {P : Presentation} (d : Proof n (least P.code)) :
    P.height ≤ bound n :=
  Ordinal.le_iSup (fun Q : Certified n => Q.val.height) ⟨P,d⟩

theorem monotone : Monotone bound := by
  intro n m le
  exact Ordinal.iSup_le (fun P : Certified n => height_bound (P := P.val) (P.property.raise le))

theorem bound_le_pto (n : ℕ) : bound n ≤ pto :=
  Ordinal.iSup_le (fun P : Certified n => height_le P.val)

theorem cofinal : (⨆ n, bound n) = pto := by
  refine le_antisymm (Ordinal.iSup_le bound_le_pto) (Ordinal.iSup_le fun P : Presentation => ?_)
  obtain ⟨n,h⟩ := exhaust P.proof
  exact (height_bound (P := P) h).trans (Ordinal.le_iSup bound n)

theorem machine_limit (n : ℕ) :
    bound n = ⨆ P : Certified n, ⨆ x, Order.succ
      (P.val.machine.ordinalRank P.val.terminates x) := by
  exact congrArg iSup (funext fun P : Certified n => P.val.height_eq)

theorem attained {P : Presentation} (d : Proof n (least P.code)) (x : ℕ) :
    P.machine.ordinalRank P.terminates x < bound n := by
  rw [P.exact_rank]
  exact (typein_lt_type P.earlier _).trans_le (height_bound (P := P) d)

theorem witness : a < bound n ↔ ∃ P : Certified n, ∃ x,
    P.val.machine.ordinalRank P.val.terminates x = a := by
  constructor
  · intro h
    obtain ⟨P,d,l⟩ := lt_bound.mp h
    obtain ⟨x,e⟩ := typein_surj P.earlier l
    exact ⟨⟨P,d⟩,x,(P.exact_rank x).trans e⟩
  · rintro ⟨P,x,rfl⟩
    exact attained (P := P.val) P.property x

theorem columns : (⨆ n, rowType (n+1)) = type Y.Zero.Native.Earlier := by
  rw [Y.Zero.Native.orderType]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => Ordinal.le_iSup rowType (n+1)
  · exact Ordinal.iSup_le fun n => (rowType_strict (Nat.lt_succ_self n)).le.trans
      (Ordinal.le_iSup (fun k => rowType (k+1)) n)

/-- A fixed row is covered by cofinally many cuts. A single proof of
the entire row in that fragment is neither needed nor assumed. -/
theorem row_lower : rowType (n+1) ≤ bound n ↔
    ∀ d, ∃ P : Certified n, ∃ x, P.val.machine.ordinalRank P.val.terminates x =
      Cuts.boundary (n+1) d := by
  simp_rw [← witness]
  constructor
  · intro h d
    have l := Cuts.increasing (n+1) (Nat.lt_succ_self d)
    have u := Ordinal.le_iSup (Cuts.boundary (n+1)) (d+1)
    rw [Cuts.limit] at u
    exact l.trans_le (u.trans h)
  · intro h
    rw [← Cuts.limit]
    exact Ordinal.iSup_le fun d => (h d).le

theorem row_upper : bound n ≤ rowType (n+1) ↔
    ∀ P : Certified n, Nonempty (P.val.earlier ↪r RowLt (n+1)) :=
  ⟨fun h P => type_le_iff'.mp ((height_bound (P := P.val) P.property).trans h),
    fun e => Ordinal.iSup_le fun P : Certified n => type_le_iff'.mpr (e P)⟩

theorem assemble (rows : ∀ n, bound n = rowType (n+1)) :
    type Y.Zero.Native.Earlier = pto := by
  rw [← cofinal,← columns]
  exact congrArg iSup (funext rows).symm

theorem spine_column (h : bound n = rowType (n+1)) :
    Y.One.Spine.slots (Y.One.Spine.costs Y.One.Spine.three) n
      (Y.One.Spine.digit [1,3] (n+1)-2) = bound n :=
  (Y.One.Spine.three_column n).trans h.symm

end Googology.Z2.Fragment
