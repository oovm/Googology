import GoogologyProofs.Z2.Exponent
import GoogologyProofs.Y.One.EpsilonIndex

noncomputable section
namespace Googology.Z2
open BM4 Ordinal

def tower : ℕ → Presentation
  | 0 => Natural.presentation
  | n+1 => (tower n).omegaPower

theorem tower_height (n : ℕ) : (tower n).height = Cuts.boundary 1 (n+1) := by
  unfold Cuts.boundary
  rw [OneRow.diagonal_rank]
  induction n with
  | zero => simp [tower,Natural.height,Function.iterate_succ_apply']
  | succ n ih => rw [tower,Presentation.power_height,ih,Function.iterate_succ_apply' _ (n+1+1)]

theorem tower_limit : (⨆ n, (tower n).height) = rowType 1 := by
  simp_rw [tower_height]
  rw [← Cuts.limit]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => Ordinal.le_iSup (Cuts.boundary 1) (n+1)
  · exact Ordinal.iSup_le fun n => (Cuts.increasing 1 (Nat.lt_succ_self n)).le.trans
      (Ordinal.le_iSup (fun i => Cuts.boundary 1 (i+1)) n)

/-- Restrict the same VM to the strict predecessors of a chosen state. -/
abbrev Segment (s : State) := {x : State // vm.Steps x s}
abbrev SegmentLt (s : State) := Subrel vm.Steps (fun x => vm.Steps x s)

def segmentVM (s : State) : VM (Segment s) ℕ where
  exec x i y := vm.exec x.val i y.val

def fromSegment (s : State) (P : Presentation) : (segmentVM s).Descent P.earlier where
  holds x m := rank x.val = typein P.earlier m
  lower := by
    intro x y n h e
    have l : rank y.val < typein P.earlier n := (rank_lt.mpr (.single e)).trans_eq h
    obtain ⟨m,u⟩ := typein_surj P.earlier (l.trans (typein_lt_type _ _))
    exact ⟨m,(typein_lt_typein _).mp (u.trans_lt l),u.symm⟩

def intoSegment (s : State) (P : Presentation) : P.machine.Descent (SegmentLt s) where
  holds n x := typein P.earlier n = rank x.val
  lower := by
    intro n m x h e
    have l := ((typein_lt_typein _).mpr (P.instruction.mp e)).trans_eq h
    obtain ⟨y,u⟩ := typein_surj vm.Steps (l.trans
      ((rank_exact x.val).trans_lt (typein_lt_type _ _)))
    have eq := (rank_exact y).trans u
    have g := rank_lt.mp (eq.trans_lt l)
    exact ⟨⟨y,g.trans x.property⟩,g,eq.symm⟩

theorem match_segment {s : State} {P : Presentation} (e : P.height = rank s) :
    (∀ x, ∃ n, (fromSegment s P).holds x n) ∧
    (∀ n, ∃ x, (intoSegment s P).holds n x) := by
  constructor
  · intro x
    obtain ⟨n,h⟩ := typein_surj P.earlier ((rank_lt.mpr x.property).trans_eq e.symm)
    exact ⟨n,h.symm⟩
  · intro n
    have lt := (typein_lt_type P.earlier n).trans_eq e
    obtain ⟨x,h⟩ := typein_surj vm.Steps (lt.trans ((rank_exact s).trans_lt (typein_lt_type _ _)))
    have u := (rank_exact x).trans h
    exact ⟨⟨x,rank_lt.mp (u.trans_lt lt)⟩,u.symm⟩

theorem match_tower (n : ℕ) :
    (∀ x, ∃ m, (fromSegment (diagonal 1 (n+1)) (tower n)).holds x m) ∧
    (∀ m, ∃ x, (intoSegment (diagonal 1 (n+1)) (tower n)).holds m x) :=
  match_segment (tower_height n)

theorem covers_one (x : Rows 1) : ∃ n, vm.Steps x.val (diagonal 1 (n+1)) := by
  have h := (rank_lt.mpr x.property).trans_eq (rowType_rank 1).symm
  rw [← tower_limit] at h
  obtain ⟨n,l⟩ := Ordinal.lt_iSup_iff.mp h
  exact ⟨n,rank_lt.mp (l.trans_eq (tower_height n))⟩

theorem seed_two :
    Y.Zero.Native.program.ordinalRank Y.Zero.Native.terminates (Y.Zero.Native.seedTerm 2) =
      ⨆ n, (tower n).height := (Y.Zero.Native.seed_rank 1).trans tower_limit.symm

def ptoIndex : Ordinal.{0} := (mem_range_epsilon.mpr pto_fixed).choose

theorem epsilon_pto : epsilon ptoIndex = pto := (mem_range_epsilon.mpr pto_fixed).choose_spec

theorem same_index : type Y.Zero.Native.Earlier = pto ↔ Y.One.Prime.zeroIndex = ptoIndex := by
  rw [← Y.One.Prime.epsilon_zero_type,← epsilon_pto]
  exact Y.One.Prime.normal_epsilon.strictMono.injective.eq_iff

end Googology.Z2
