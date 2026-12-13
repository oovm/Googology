import GoogologyProofs.Y.One.RibbonStair

noncomputable section
namespace Googology.Y.One.Ribbon
open Prime Graft Triangle Ordinal Period

def endpoint : State := ⟨⟨_,standard⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 7 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem exec (d) : raw.exec [1,3,2,5,4,5,7] d ([1,3] ++ block 0 (Flat.stair (d+1))) :=
  ⟨by decide,stairs d⟩

def child (d : ℕ) : State := ⟨⟨_,.next standard ⟨d,exec d⟩⟩,
  large (legal standard) endpoint.property (n := 6) rfl (by decide) (exec d)⟩

theorem ranks (d : ℕ) : ∃ a : Acc program.Step (child d).val,
    before a = weight (BM4.Cuts.boundary 1 (d+1)) := by
  have l : 0 < BM4.Cuts.boundary 1 (d+1) :=
    lt_of_le_of_lt bot_le (BM4.Cuts.increasing 1 (Nat.lt_succ_self d))
  have e : word (child d) = [1,3] ++ block 0 (Zero.word (diagonal (d+1)).val.val) := by
    change [1,3] ++ block 0 (Flat.stair (d+1)) = _
    rw [show Zero.word (diagonal (d+1)).val.val = Flat.stair (d+1) from Flat.stair_word _]
  exact Band.apply_factor (factor (diagonal (d+1)) 0) (lt_add_of_pos_right _ l) e

theorem cofinal : (⨆ d, BM4.Cuts.boundary 1 (d+1)) = ε₀ := by
  have a := (BM4.Cuts.limit 1).trans BM4.OneRow.rowType_one
  rw [← a]
  refine le_antisymm (Ordinal.iSup_le fun d => Ordinal.le_iSup (BM4.Cuts.boundary 1) (d+1)) ?_
  exact Ordinal.iSup_le fun d => (BM4.Cuts.increasing 1 (Nat.lt_succ_self d)).le.trans
    (Ordinal.le_iSup (fun i => BM4.Cuts.boundary 1 (i+1)) d)

theorem rank : ∃ a : Acc program.Step endpoint.val, before a = epsilon (zeroIndex+ε₀) := by
  change ∃ a : Acc program.Step endpoint.val, before a = weight ε₀
  rw [← cofinal,continuous]
  exact Double.evaluate (z := endpoint) (n := 6) rfl (by decide) _
    (fun d => ⟨child d,exec d,ranks d⟩)

theorem accessible : Acc program.Step endpoint.val := rank.choose

theorem exact_rank : before accessible = epsilon (zeroIndex+ε₀) := rank.choose_spec

theorem exact_index : index endpoint accessible = epsilon (zeroIndex+ε₀) := by
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ index endpoint accessible = ω ^ epsilon (zeroIndex+ε₀)
  rw [← power endpoint accessible,exact_rank,omega0_opow_epsilon]

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,5,7]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = endpoint.val from Subtype.ext e];exact accessible

theorem lower_bound (wf : program.Terminates) :
    epsilon (zeroIndex+ε₀+1) ≤ One.limit wf := by
  let _ := ordered wf
  have eq : One.rank wf endpoint.val = epsilon (zeroIndex+ε₀) := by
    rw [One.exact_rank,← type_subrel];exact exact_rank
  have h : epsilon (zeroIndex+ε₀) < One.limit wf := by
    rw [← eq,One.exact_rank];exact typein_lt_type _ _
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  rw [← e] at h ⊢
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp h))

end Googology.Y.One.Ribbon
