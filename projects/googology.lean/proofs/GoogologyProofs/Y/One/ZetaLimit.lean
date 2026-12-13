import GoogologyProofs.Y.One.ZetaRank

noncomputable section
namespace Googology.Y.One.Zeta
open Prime Graft Triangle Ordinal Nest Ribbon Double

theorem standard : Standard [1,3,2,5,4,6,5] := by
  have top : Standard [1,3,2,5,4,6,8] := (Even.child 2).property
  have down (k) (a : Standard [1,3,2,5,4,6,k+2]) : Standard [1,3,2,5,4,6,k+1] :=
    lower_last (w := [1,3,2,5,4,6]) a
  exact down 4 (down 5 (down 6 top))

def endpoint : State := ⟨⟨_,standard⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 7 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem step (d) : raw.exec [1,3,2,5,4,6,5] d ([1,3] ++ block 0 (copies [1,3] d)) := by
  have r : Batch.Rooted [4,6] 4 := by
    refine ⟨by decide,rfl,fun i l h => ?_⟩
    change i < 2 at h;rw [show i = 1 by omega];decide
  refine ⟨by decide,?_⟩
  change instruction ([1,3,2,5] ++ [4,6] ++ [4+1]) d =
    some ([1,3,2,5] ++ Ribbon.moved 0 (copies [1,3] d))
  rw [Batch.repeat_eq r,Ribbon.repeat_move];rfl

def child (d : ℕ) : State := ⟨⟨_,.next standard ⟨d,step d⟩⟩,
  large (legal standard) endpoint.property (n := 6) rfl (by decide) (step d)⟩

theorem ranks (d) : ∃ a : Acc program.Step (child d).val, before a = series d := by
  have f : Tower.Acts 0 (block 0 (copies [1,3] d)) (weight (series d)) := (carries d native).2 0
  have e : ω ^ series d = series d := by
    have t := omega0_opow_epsilon (series d)
    rwa [series_fixed] at t
  rw [weight,Nest.absorb (series_above d) e] at f
  have l := Nest.index_le.trans_lt (series_above d)
  simpa only [series_fixed] using Band.apply_factor (z := child d) f l rfl

def limit : Ordinal.{0} := ⨆ d, series d

theorem rank : ∃ a : Acc program.Step endpoint.val, before a = limit :=
  Double.evaluate (z := endpoint) (n := 6) rfl (by decide) series
    (fun d => ⟨child d,step d,ranks d⟩)

theorem accessible : Acc program.Step endpoint.val := rank.choose

theorem exact_rank : before accessible = limit := rank.choose_spec

theorem limit_fixed : epsilon limit = limit := by
  unfold limit
  have h : epsilon (⨆ d, series d) = ⨆ d, epsilon (series d) :=
    normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
  simpa only [series_fixed] using h

theorem exact_index : index endpoint accessible = limit := by
  have h := omega0_opow_epsilon limit
  rw [limit_fixed] at h
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  exact (power endpoint accessible).symm.trans (exact_rank.trans h.symm)

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4,6,5]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = endpoint.val from Subtype.ext e];exact accessible

theorem lower_bound (wf : program.Terminates) : epsilon (limit+1) ≤ One.limit wf := by
  let _ := ordered wf
  have eq : One.rank wf endpoint.val = limit := by
    rw [One.exact_rank,← type_subrel];exact exact_rank
  have h : epsilon limit < One.limit wf := by
    rw [limit_fixed,← eq,One.exact_rank];exact typein_lt_type _ _
  obtain ⟨i,e⟩ := mem_range_epsilon.mpr (Prime.fixed wf)
  rw [← e] at h ⊢
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp h))

end Googology.Y.One.Zeta
