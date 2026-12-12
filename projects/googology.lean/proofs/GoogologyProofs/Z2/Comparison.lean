import GoogologyProofs.Z2.Natural
import GoogologyProofs.Y.Native
import Mathlib.Tactic.DeriveCountable
import Mathlib.SetTheory.Cardinal.Regular

noncomputable section
namespace Googology.Z2
open Ordinal BM4

deriving instance Countable for Term
deriving instance Countable for Formula

instance : Countable Presentation := by
  apply Function.Injective.countable (f := Presentation.code)
  rintro ⟨p,_,_,_,_,_⟩ ⟨q,_,_,_,_,_⟩ e
  cases (show p = q from e)
  rfl

theorem countable_height (P : Presentation) : P.height < ω₁ := by
  rw [← Cardinal.ord_aleph,Cardinal.lt_ord]
  simp [Presentation.height]

theorem countable_pto : pto < ω₁ := Ordinal.iSup_lt_omega_one countable_height

/-- Each zero-row step drops exactly one column. -/
theorem zero_rank (x : State) (b : Bounded 0 x.val) : BM4.rank x ≤ x.val.length := by
  induction x using BM4.terminates.induction with
  | h x ih =>
    rw [BM4.rank,vm.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨t,e⟩
    apply Order.succ_le_iff.mpr
    apply lt_of_le_of_lt (ih t e (bounded_step e b))
    obtain ⟨d,ne,eq⟩ := e
    have l := List.length_pos_iff.mpr ne
    have z := Nat.eq_zero_of_le_zero (b (x.val.length-1) (by omega))
    have fixed : grow x.val = x.val := by simp only [grow,z]
    rw [eq,BM4.expand,Function.iterate_fixed fixed,List.length_dropLast]
    exact_mod_cast (show x.val.length-1 < x.val.length by omega)

theorem zero_row : rowType 0 = ω := by
  rw [← Cuts.limit]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro d
    have b : Bounded 0 (diagonal 0 d).val :=
      (below_seed_iff _ _).mp (.single ⟨d,by simp [seedAt,seed],rfl⟩)
    exact (zero_rank _ b).trans (natCast_lt_omega0 _).le
  · rw [← iSup_natCast]
    apply Ordinal.iSup_le
    intro d
    apply le_trans _ (Ordinal.le_iSup (Cuts.boundary 0) d)
    induction d with
    | zero => rw [Nat.cast_zero];exact zero_le
    | succ d ih =>
      rw [Nat.cast_succ,← Order.succ_eq_add_one,Order.succ_le_iff]
      exact ih.trans_lt (Cuts.increasing _ (Nat.lt_succ_self d))

theorem first_match :
    Y.Zero.Native.program.ordinalRank Y.Zero.Native.terminates (Y.Zero.Native.seedTerm 1) =
      Natural.presentation.height :=
  (Y.Zero.Native.seed_rank 0).trans (zero_row.trans Natural.height.symm)

/-- Every proof must be accounted for, not just a cofinal-looking sample. -/
theorem upper_iff :
    pto ≤ type Y.Zero.Native.Earlier ↔
      ∀ P : Presentation, Nonempty (P.earlier ↪r vm.Steps) := by
  rw [type_eq.mpr ⟨Y.Zero.Native.orderIso.symm⟩]
  exact ⟨fun h P => type_le_iff'.mp ((height_le P).trans h),
    fun h => Ordinal.iSup_le fun P => type_le_iff'.mpr (h P)⟩

/-- Strict increase of the finite row bounds lets the converse use a
different derivation for each height, even if the supremum is not attained. -/
theorem lower_iff :
    type Y.Zero.Native.Earlier ≤ pto ↔
      ∀ h, ∃ P : Presentation, Nonempty (RowLt h ↪r P.earlier) := by
  rw [Y.Zero.Native.orderType]
  constructor
  · intro le h
    have l := (rowType_strict (Nat.lt_succ_self h)).trans_le
      ((Ordinal.le_iSup rowType (h+1)).trans le)
    obtain ⟨P,u⟩ := lt_pto.mp l
    exact ⟨P,type_le_iff'.mp u.le⟩
  · intro embeds
    apply Ordinal.iSup_le
    intro h
    obtain ⟨P,e⟩ := embeds h
    exact (type_le_iff'.mpr e).trans (height_le P)

theorem base_lower : Nonempty (RowLt 0 ↪r Natural.presentation.earlier) := by
  apply type_le_iff'.mp
  change rowType 0 ≤ Natural.presentation.height
  rw [zero_row,Natural.height]

theorem base_upper : Nonempty (Natural.presentation.earlier ↪r vm.Steps) := by
  apply type_le_iff'.mp
  change Natural.presentation.height ≤ type vm.Steps
  rw [Natural.height,← zero_row,full_eq_sup]
  exact Ordinal.le_iSup rowType 0

end Googology.Z2
