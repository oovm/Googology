import GoogologyProofs.Y.One.ZetaStep

noncomputable section
namespace Googology.Y.One.Zeta
open Prime Ribbon Nest Ordinal Double
variable {α β : Ordinal.{0}}

theorem mono : Monotone (weight : Ordinal.{0} → Ordinal.{0}) :=
  fun _ _ l => normal_epsilon.monotone ((isNormal_add_right zeroIndex).monotone l)

theorem expansive (α : Ordinal.{0}) : α ≤ weight α :=
  le_add_self.trans normal_epsilon.strictMono.le_apply

theorem greater (α : Ordinal.{0}) : α < bound α := by
  have h : α < arg α 0 := by rw [arg,← Order.succ_eq_add_one];exact Order.lt_succ _
  exact h.trans_le ((expansive _).trans (Ordinal.le_iSup (fun d => weight (arg α d)) 0))

theorem above (α : Ordinal.{0}) : H < bound α := by
  have h : H < weight (arg α 0) := epsilon_zero_type.symm.trans_lt
    (normal_epsilon.strictMono (lt_add_of_pos_right zeroIndex (by
      rw [arg,← Order.succ_eq_add_one];exact lt_of_le_of_lt bot_le (Order.lt_succ _))))
  exact h.trans_le (Ordinal.le_iSup (fun d => weight (arg α d)) 0)

theorem weight_eq (α : Ordinal.{0}) : weight (bound α) = bound α := by
  refine le_antisymm ?_ (expansive _)
  unfold bound
  rw [Ribbon.continuous]
  refine Ordinal.iSup_le fun d => le_trans (mono (show weight (arg α d) ≤ arg α (d+1) from le_add_self)) ?_
  exact Ordinal.le_iSup (fun n => weight (arg α n)) (d+1)

theorem fixed (α : Ordinal.{0}) : epsilon (bound α) = bound α := by
  have h := omega0_opow_epsilon (zeroIndex + bound α)
  change ω ^ weight (bound α) = weight (bound α) at h
  rw [weight_eq] at h
  have e := weight_eq α
  rwa [weight,Nest.absorb (above α) h] at e

theorem least (a : H < β) (b : α < β) (e : epsilon β = β) : bound α ≤ β := by
  have g := omega0_opow_epsilon β
  rw [e] at g
  have f : weight β = β := by rw [weight,Nest.absorb a g,e]
  have absorb : α + β = β := by
    simpa only [g] using (Ordinal.add_omega0_opow (a := α) (b := β) (by rw [g];exact b))
  have cap (d) : arg α d ≤ β := by
    induction d with
    | zero => rw [arg,← Order.succ_eq_add_one];exact Order.succ_le_iff.mpr b
    | succ d ih =>
      rw [arg]
      exact ((isNormal_add_right α).monotone ((mono ih).trans_eq f)).trans_eq absorb
  exact Ordinal.iSup_le fun d => (mono (cap d)).trans_eq f

theorem calibration (a : H ≤ α) : bound α = nfp epsilon (α+1) := by
  have l : α < nfp epsilon (α+1) :=
    (Order.lt_succ α).trans_le (by rw [Order.succ_eq_add_one];exact le_nfp _ _)
  apply le_antisymm
  · exact least (a.trans_lt l) l (nfp_fp normal_epsilon _)
  · exact nfp_le_fp normal_epsilon.monotone (by
      rw [← Order.succ_eq_add_one];exact Order.succ_le_iff.mpr (greater α)) (fixed α).le

theorem advance {v : Word} (h : ∀ B, Holds B v α) (B : Base) :
    Holds B (v ++ [1,3]) (bound α) := by
  refine ⟨append_positive (h B).1 (Even.carried B).1,fun k => ?_⟩
  rw [weight_eq]
  exact action h B k

def series : ℕ → Ordinal.{0}
  | 0 => ceiling
  | d+1 => bound (series d)

theorem series_above (d) : H < series d := by
  cases d with
  | zero => exact Nest.above
  | succ d => exact above _

theorem series_step (d) : series (d+1) = nfp epsilon (series d + 1) :=
  calibration (series_above d).le

theorem series_fixed (d) : epsilon (series d) = series d := by
  cases d with
  | zero => exact Nest.fixed
  | succ d => exact fixed _

theorem carries (d) (B : Base) : Holds B (copies [1,3] d) (series d) := by
  induction d generalizing B with
  | zero => exact Even.carried B
  | succ d ih => rw [copies_succ];exact advance ih B

end Googology.Y.One.Zeta
