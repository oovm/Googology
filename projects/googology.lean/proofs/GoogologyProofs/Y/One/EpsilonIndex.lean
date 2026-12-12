import GoogologyProofs.Y.One.RowFixed

noncomputable section
namespace Googology.Y.One.Prime
open BM4 Ordinal Triangle

/-- The index is uniquely determined by the corresponding positive row cap. -/
def epsilonIndex (h : ℕ) : Ordinal.{0} :=
  (mem_range_epsilon.mpr (row_fixed (h+1) (by omega))).choose

theorem epsilon_height (h : ℕ) : epsilon (epsilonIndex h) = rowType (h+1) :=
  (mem_range_epsilon.mpr (row_fixed (h+1) (by omega))).choose_spec

theorem normal_epsilon : Order.IsNormal (epsilon : Ordinal.{0} → Ordinal.{0}) :=
  isNormal_veblen 1

theorem index_zero : epsilonIndex 0 = 0 := by
  apply normal_epsilon.strictMono.injective
  rw [epsilon_height,OneRow.rowType_one]

theorem index_strict : StrictMono epsilonIndex := by
  intro i j lt
  apply normal_epsilon.strictMono.lt_iff_lt.mp
  rw [epsilon_height,epsilon_height]
  exact rowType_strict (by omega)

theorem index_bound (h : ℕ) : (h : Ordinal) ≤ epsilonIndex h := by
  induction h with
  | zero => simp [index_zero]
  | succ h ih =>
    rw [Nat.cast_succ,← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (ih.trans_lt (index_strict (Nat.lt_succ_self h)))

def zeroIndex : Ordinal.{0} := ⨆ h, epsilonIndex h

theorem zero_index_limit : Order.IsSuccLimit zeroIndex := by
  have below (n) : epsilonIndex n < zeroIndex :=
    (index_strict (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup epsilonIndex (n+1))
  refine Ordinal.isSuccLimit_iff.mpr ⟨(show 0 < zeroIndex from
    (show 0 ≤ epsilonIndex 0 from bot_le).trans_lt (below 0)).ne',
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro a h
  obtain ⟨i,b⟩ := Ordinal.lt_iSup_iff.mp h
  exact (Order.succ_le_iff.mpr b).trans_lt (below i)

theorem epsilon_zero_type : epsilon zeroIndex = type Zero.Native.Earlier := by
  have cont : epsilon zeroIndex = ⨆ h, epsilon (epsilonIndex h) :=
    normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
  rw [cont,← units_limit]
  simp only [units_width,epsilon_height]

theorem epsilon_bound : epsilon ω ≤ type Zero.Native.Earlier := by
  rw [← epsilon_zero_type]
  apply normal_epsilon.strictMono.monotone
  rw [← iSup_natCast]
  exact Ordinal.iSup_le fun n => (index_bound n).trans (Ordinal.le_iSup epsilonIndex n)

theorem next_epsilon (wf : program.Terminates) :
    epsilon (zeroIndex+1) ≤ One.limit wf := by
  obtain ⟨a,e⟩ := mem_range_epsilon.mpr (fixed wf)
  have lt := First.strict wf
  rw [← epsilon_zero_type,← e] at lt
  rw [← e]
  exact normal_epsilon.strictMono.monotone (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp lt))

theorem three_two_index :
    let u : State := ⟨Repeat.boundary 1,by
      refine ⟨by decide,fun i p b => ?_⟩
      change i < 3 at b
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> decide⟩
    index u (Repeat.accessible three_accessible) = type Zero.Native.Earlier + 1 := by
  intro u
  apply (isNormal_opow one_lt_omega0).strictMono.injective
  change ω ^ index u (Repeat.accessible three_accessible) = ω ^ (type Zero.Native.Earlier + 1)
  rw [← power u _,opow_add_one,zero_fixed]
  exact Repeat.three

end Googology.Y.One.Prime
