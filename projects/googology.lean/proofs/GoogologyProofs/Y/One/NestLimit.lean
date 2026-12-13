import GoogologyProofs.Y.One.NestBranch

noncomputable section
namespace Googology.Y.One.Nest
open Prime Graft Triangle Ribbon Ordinal Double

theorem above : H < ceiling := by
  have h : H < arg 1 := epsilon_zero_type.symm.trans_lt
    (normal_epsilon.strictMono (lt_add_of_pos_right zeroIndex (pos 0)))
  exact h.trans_le (Ordinal.le_iSup (fun d => arg (d+1)) 0)

theorem weight_eq : weight ceiling = ceiling := by
  unfold ceiling
  rw [Ribbon.continuous]
  refine le_antisymm (Ordinal.iSup_le fun d => Ordinal.le_iSup (fun n => arg (n+1)) (d+1)) ?_
  apply Ordinal.iSup_le
  intro d
  have h : arg (d+1) ≤ weight (arg (d+1)) :=
    le_add_self.trans normal_epsilon.strictMono.le_apply
  exact h.trans (Ordinal.le_iSup (fun n => weight (arg (n+1))) d)

theorem index_le : zeroIndex ≤ H :=
  normal_epsilon.strictMono.le_apply.trans_eq epsilon_zero_type

theorem omega_fixed : ω ^ ceiling = ceiling := by
  have g := omega0_opow_epsilon (zeroIndex + ceiling)
  change ω ^ weight ceiling = weight ceiling at g
  rwa [weight_eq] at g

theorem absorb {a : Ordinal.{0}} (l : H < a) (h : ω ^ a = a) : zeroIndex + a = a := by
  simpa only [h] using (Ordinal.add_omega0_opow (a := zeroIndex) (b := a)
    (by rw [h];exact index_le.trans_lt l))

theorem fixed : epsilon ceiling = ceiling := by
  have e := weight_eq
  rwa [weight,absorb above omega_fixed] at e

theorem least {a : Ordinal.{0}} (l : H < a) (h : epsilon a = a) : ceiling ≤ a := by
  have e : ω ^ a = a := by
    have g := omega0_opow_epsilon a
    rwa [h] at g
  have bound : weight a = a := by rw [weight,absorb l e,h]
  have le (d) : arg d ≤ a := by
    induction d with
    | zero => exact (Band.high a).le.trans_eq h
    | succ d ih =>
      exact (normal_epsilon.monotone ((isNormal_add_right zeroIndex).monotone ih)).trans_eq bound
  exact Ordinal.iSup_le fun d => le (d+1)

theorem calibration : ceiling = nfp epsilon (H+1) := by
  apply le_antisymm
  · exact least ((Order.lt_succ H).trans_le (by rw [Order.succ_eq_add_one];exact le_nfp _ _))
      (nfp_fp normal_epsilon _)
  · exact nfp_le_fp normal_epsilon.monotone (by
      rw [← Order.succ_eq_add_one];exact Order.succ_le_iff.mpr above) fixed.le

theorem exact_index : index head accessible = ceiling := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ index head accessible = ω ^ ceiling
  exact (power head accessible).symm.trans (exact_rank.trans omega_fixed.symm)

theorem lower_bound (wf : program.Terminates) :
    epsilon (ceiling+1) ≤ One.limit wf := by
  let _ := ordered wf
  have eq : One.rank wf Stride.top = ceiling := by
    rw [One.exact_rank,← type_subrel];exact exact_rank
  have h : epsilon ceiling < One.limit wf := by
    rw [fixed,← eq,One.exact_rank];exact typein_lt_type _ _
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  rw [← e] at h ⊢
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp h))

end Googology.Y.One.Nest
