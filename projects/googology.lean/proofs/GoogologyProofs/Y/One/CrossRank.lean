import GoogologyProofs.Y.One.CrossRead

noncomputable section
namespace Googology.Y.One.Cross
open Prime Triangle Ordinal Double

def edge : State := ⟨⟨_,boundary⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 5 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl <;> decide⟩

theorem accessible : Acc program.Step edge.val :=
  (limit_rank (p := Prime.seed 1) (z := edge) three_accessible rfl).choose

theorem exact_rank : before accessible = H ^ ω := by
  have b := (limit_rank (p := Prime.seed 1) (z := edge) three_accessible rfl).choose_spec
  have a : before three_accessible = H := First.initial_type
  have c : before accessible = H * H ^ ω := b.trans (congrArg (· * H ^ ω) a)
  have h : (1 : Ordinal) + ω = ω := by simp
  have g := opow_add H 1 ω
  rw [h,opow_one] at g
  exact c.trans g.symm

theorem exact_index : index edge accessible = H * ω := by
  have f : ω ^ (H * ω) = before accessible := by
    rw [opow_mul,show ω ^ H = H from zero_fixed,exact_rank]
  exact (isNormal_opow one_lt_omega0).strictMono.injective ((power edge accessible).symm.trans f.symm)

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,3]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = edge.val from Subtype.ext e];exact accessible

def top : Term := ⟨_,standard⟩
def child (d : ℕ) : Term := ⟨_,child_standard d⟩
theorem step (d) : program.exec top d (child d) := ⟨by decide,instruction_eq d⟩

theorem criterion : Acc program.Step top ↔ ∀ d, Acc program.Step (child (d+2)) := by
  refine ⟨fun a d => a.inv ⟨_,step _⟩,fun a => ?_⟩
  constructor
  rintro y ⟨d,e⟩
  rw [Offset.unique e (step d)]
  match d with
  | 0 => exact three_accessible
  | 1 => exact Return.accessible
  | d+2 => exact a d

theorem lower_bound (a : Acc program.Step top) : H ^ ω < before a := by
  rw [← exact_rank]
  exact Offset.rank_lt _ a (by change [1,3,2,5,3] < [1,3,3];decide)

end Googology.Y.One.Cross
