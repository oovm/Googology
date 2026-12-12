import GoogologyProofs.Y.One.Threshold

noncomputable section
namespace Googology.Y.One
open Ordinal

theorem seed_cofinal (x : Term) : ∃ n, WordLt x (seed n) := by
  obtain ⟨n,p⟩ := generated_iff.mp x.property
  have le := (below_iff (x := x) (y := seed n)).mpr p
  exact ⟨n+1,lt_of_le_of_lt le (sound (a := seed n) (b := seed (n+1)) (seed_step n))⟩

theorem seed_test : program.Terminates ↔ ∀ n, Acc program.Step (seed n) := by
  refine ⟨fun wf n => wf.apply _,fun check => ⟨fun x => ?_⟩⟩
  obtain ⟨n,l⟩ := seed_cofinal x
  have p : program.Steps x (seed n) := by rw [paths];exact l
  exact accessible_of_path p (check n)

theorem termination_iff : program.Terminates ↔ WellFounded WordLt := by
  constructor
  · intro wf
    rw [← paths]
    exact wf.transGen
  · exact fun wf => Subrelation.wf (fun e => sound e) wf

theorem ordered (wf : program.Terminates) : IsWellOrder Term WordLt where
  wf := termination_iff.mp wf
  trichotomous _ _ h k := Subtype.ext (le_antisymm (le_of_not_gt k) (le_of_not_gt h))

def rank (wf : program.Terminates) := program.ordinalRank wf
def limit (wf : program.Terminates) : Ordinal.{0} :=
  letI := ordered wf
  type WordLt

variable (wf : program.Terminates)

theorem exact_rank (x : Term) :
    letI := ordered wf
    rank wf x = typein WordLt x := by
  let _ := ordered wf
  exact (program.covers_iff_rank wf WordLt sound).mp covers x

theorem rank_lt {x y : Term} : rank wf x < rank wf y ↔ WordLt x y := by
  let _ := ordered wf
  rw [exact_rank,exact_rank,typein_lt_typein]

theorem rank_threshold : rank wf threshold = ε₀ := by
  let _ := ordered wf
  rw [exact_rank,← type_subrel]
  exact threshold_type

theorem seeds_strict : StrictMono (fun n => rank wf (seed n)) := by
  apply strictMono_nat_of_lt_succ
  exact fun n => program.rank_lt wf (seed_step n)

theorem limit_eq : limit wf = ⨆ n, rank wf (seed n) := by
  let _ := ordered wf
  unfold limit
  apply le_antisymm
  · apply le_of_not_gt
    intro lt
    obtain ⟨x,eq⟩ := typein_surj WordLt lt
    obtain ⟨n,b⟩ := seed_cofinal x
    have r := (rank_lt wf).mpr b
    rw [exact_rank wf x,eq] at r
    exact r.not_ge (Ordinal.le_iSup (fun n => rank wf (seed n)) n)
  · apply Ordinal.iSup_le
    intro n
    rw [exact_rank]
    exact (typein_lt_type _ _).le

theorem isLimit : Order.IsSuccLimit (limit wf) := by
  have lt (n) : rank wf (seed n) < limit wf := by
    rw [limit_eq]
    exact (seeds_strict wf (Nat.lt_succ_self n)).trans_le
      (Ordinal.le_iSup (fun i => rank wf (seed i)) (n+1))
  refine Ordinal.isSuccLimit_iff.mpr ⟨(zero_le.trans_lt (lt 0)).ne',
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro a ha
  rw [limit_eq,Ordinal.lt_iSup_iff] at ha
  obtain ⟨n,b⟩ := ha
  exact (Order.succ_le_iff.mpr b).trans_lt (lt n)

def powerTerm (n : ℕ) : Term :=
  ⟨Lift.branch n,.next (seed 1).property ⟨n,routes.lift n⟩⟩

theorem powers_strict : StrictMono (fun n => rank wf (powerTerm n)) :=
  fun _ _ lt => (rank_lt wf).mpr (Lift.increasing lt)

theorem powers_cofinal : rank wf (seed 1) = ⨆ n, rank wf (powerTerm n) := by
  apply le_antisymm
  · unfold rank
    rw [program.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨x,d,_,e⟩
    change instruction [1,3] d = some x.val at e
    rw [lifted_branch] at e
    have same : x = powerTerm d := Subtype.ext (Option.some.inj e).symm
    subst x
    exact (Order.succ_le_iff.mpr (powers_strict wf (Nat.lt_succ_self d))).trans
      (Ordinal.le_iSup (fun n => rank wf (powerTerm n)) (d+1))
  · exact Ordinal.iSup_le fun n =>
      (program.rank_lt wf (a := powerTerm n) (b := seed 1) ⟨n,routes.lift n⟩).le

theorem power_lower (n : ℕ) : ε₀ + n ≤ rank wf (powerTerm (n+2)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero,← rank_threshold wf]
    exact le_rfl
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]
    exact Order.succ_le_iff.mpr (ih.trans_lt (powers_strict wf (by omega)))

theorem seed_lower : ε₀ + ω ≤ rank wf (seed 1) := by
  rw [← iSup_natCast,Ordinal.add_iSup,powers_cofinal]
  exact Ordinal.iSup_le fun n => (power_lower wf n).trans
    (Ordinal.le_iSup (fun d => rank wf (powerTerm d)) (n+2))

end Googology.Y.One
