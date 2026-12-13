import GoogologyProofs.Z2.NextEpsilon

noncomputable section
namespace Googology.Z2
open Ordinal BM4 Y.One.Prime

abbrev finiteStage (n : ℕ) := Hereditary.presentation.iterateEpsilon n

theorem finite_limit : (⨆ n, (finiteStage n).height) = epsilon ω := by
  simp only [finiteStage,finite_epsilon]
  rw [← iSup_natCast,normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small]

theorem finite_row (n : ℕ) : (finiteStage n).height ≤ rowType (n+1) := by
  rw [finiteStage,finite_epsilon,← epsilon_height]
  exact normal_epsilon.strictMono.monotone (index_bound n)

theorem finite_cut_exists (n : ℕ) : ∃ s : BM4.State, rank s = (finiteStage n).height := by
  have lt : (finiteStage n).height < type vm.Steps := by
    rw [full_eq_sup]
    exact (finite_row n).trans_lt ((rowType_strict (Nat.lt_succ_self (n+1))).trans_le
      (Ordinal.le_iSup rowType (n+2)))
  obtain ⟨s,e⟩ := typein_surj vm.Steps lt
  exact ⟨s,(rank_exact s).trans e⟩

def finiteCut (n : ℕ) := (finite_cut_exists n).choose

theorem cut_height (n : ℕ) : rank (finiteCut n) = (finiteStage n).height :=
  (finite_cut_exists n).choose_spec

theorem cut_strict {n m : ℕ} : vm.Steps (finiteCut n) (finiteCut m) ↔ n < m := by
  rw [← rank_lt,cut_height,cut_height,finiteStage,finiteStage,finite_epsilon,finite_epsilon,
    normal_epsilon.strictMono.lt_iff_lt,Nat.cast_lt]

theorem cut_bounded (n : ℕ) (x : Segment (finiteCut n)) : Bounded (n+1) x.val.val := by
  apply (below_seed_iff x.val (n+1)).mp
  apply rank_lt.mp
  rw [← rowType_rank]
  exact (rank_lt.mpr x.property).trans_le ((cut_height n).trans_le (finite_row n))

theorem match_finite (n : ℕ) :
    (∀ x, ∃ m, (fromSegment (finiteCut n) (finiteStage n)).holds x m) ∧
    (∀ m, ∃ x, (intoSegment (finiteCut n) (finiteStage n)).holds m x) :=
  match_segment (cut_height n).symm

theorem covered_iff (x : BM4.State) :
    (∃ n, vm.Steps x (finiteCut n)) ↔ rank x < epsilon ω := by
  rw [← finite_limit,Ordinal.lt_iSup_iff]
  exact exists_congr fun n => by rw [← rank_lt,cut_height]

theorem native_covered_iff (x : Y.Zero.Native.Term) :
    (∃ n, Y.Zero.Native.Earlier x (Y.Zero.Native.showWord (finiteCut n))) ↔
      Y.Zero.Native.program.ordinalRank Y.Zero.Native.terminates x < epsilon ω := by
  obtain ⟨s,rfl⟩ := Y.Zero.Native.onto x
  rw [Y.Zero.Native.rank_eq,← covered_iff]
  exact exists_congr fun n => Y.Zero.Native.orderIso.map_rel_iff

end Googology.Z2
