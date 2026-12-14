import GoogologyProofs.Z.Top
import GoogologyProofs.Z.Powers
import GoogologyProofs.Z.Arithmetic

noncomputable section
namespace Googology.Z.First
open Z2 Arithmetic Uniform Ordinal
open scoped Ordinal

/-- The base ticket also admits a proof by ordinary number induction. -/
theorem evidence_iff {p} (a : Formula.arithmetic 2 p) :
    (∃ e : Evidence p, e.cost ≤ 1) ↔ TI p := by
  constructor
  · rintro ⟨e,l⟩
    cases e with
    | nat => exact Number.natural_ti
    | proof d => exact (induction_iff a).mp ⟨d,l⟩
  · intro h
    obtain ⟨d,l⟩ := (induction_iff a).mpr h
    exact ⟨.proof d,l⟩

theorem height_le (P : Presentation) (d : TI P.code) : P.height ≤ finitePTO 1 := by
  obtain ⟨e,l⟩ := (evidence_iff P.arith).mpr d
  let Q : theory.Entry 1 := ⟨⟨P.code,P.arith,P.recursive,P.linear,P.trans,e⟩,l⟩
  exact Ordinal.le_iSup (fun R : theory.Entry 1 => theory.height R) Q

theorem below {α : O} (h : α < finitePTO 1) :
    ∃ P : Presentation, TI P.code ∧ α < P.height := by
  obtain ⟨⟨P,l⟩,k⟩ := Ordinal.lt_iSup_iff.mp h
  exact ⟨⟨P.code,P.arith,P.recursive,P.linear,P.trans,P.to_second (by omega)⟩,
    (evidence_iff P.arith).mp ⟨P.evidence,l⟩,k⟩

theorem first_limit : Order.IsSuccLimit (finitePTO 1) := by
  have bound := height_le Natural.presentation Number.natural_ti
  rw [Natural.height] at bound
  refine Ordinal.isSuccLimit_iff.mpr ⟨(omega0_pos.trans_le bound).ne',
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro α l
  obtain ⟨P,d,k⟩ := below l
  have u := height_le P.extend (with_top P.arith d)
  rw [P.extend_height] at u
  exact (Order.succ_lt_succ k).trans_le u

theorem first_fixed : ω ^ finitePTO 1 = finitePTO 1 := by
  refine le_antisymm ((opow_le_of_isSuccLimit omega0_pos.ne' first_limit).mpr ?_)
    (isNormal_opow one_lt_omega0).strictMono.le_apply
  intro α l
  obtain ⟨P,d,k⟩ := below l
  have u := height_le P.omegaPower (Powers.power_ti P.arith d)
  rw [P.power_height] at u
  exact ((isNormal_opow one_lt_omega0).strictMono k).le.trans u

theorem epsilon_lower : ε₀ ≤ finitePTO 1 :=
  epsilon_zero_le_of_omega0_opow_le first_fixed.le

end Googology.Z.First
