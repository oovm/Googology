import GoogologyProofs.Y.One.LadderRead

noncomputable section
namespace Googology.Y.One.Ladder
open Prime Triangle Ordinal Double

theorem standard : Standard [1,3,2,5,4] :=
  prefix_standard (show Standard [1,3,2,5,4,9] from Cross.child_standard 2) ⟨[9],rfl⟩

def top : State := ⟨⟨_,standard⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 5 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl <;> decide⟩

theorem raw_step (d) : raw.exec [1,3,2,5,4] d (branch d) := ⟨by decide,instruction_eq d⟩

def child (d : ℕ) : State :=
  ⟨⟨_,.next standard ⟨d,raw_step d⟩⟩,
    large (legal standard) top.property (n := 4) rfl (by decide) (raw_step d)⟩

theorem step (d) : program.exec top.val d (child d).val := raw_step d

theorem next_pair (d : ℕ) : branch (d+1) = branch d ++ [2+(d+1),5+(d+1)] := by
  unfold branch
  rw [show 2+(d+1)*2 = 2+d*2+1+1 by omega,List.range_succ,List.range_succ]
  have a : digit (2+d*2) = 2+(d+1) := by unfold digit;split <;> omega
  have b : digit (2+d*2+1) = 5+(d+1) := by unfold digit;split <;> omega
  simp [a,b]

theorem criterion : Acc program.Step top.val ↔ ∀ d, Acc program.Step (child (d+2)).val := by
  refine ⟨fun a d => a.inv ⟨_,step _⟩,fun a => ?_⟩
  constructor
  rintro y ⟨d,e⟩
  rw [Offset.unique e (step d)]
  match d with
  | 0 => exact Return.accessible
  | 1 => exact Panel.accessible
  | d+2 => exact a d

theorem limit (a : Acc program.Step top.val) :
    before a = ⨆ d, before (a.inv ⟨d,step d⟩) := by
  have g := Double.evaluate (z := top) (n := 4) rfl (by decide)
    (fun d => before (a.inv ⟨d,step d⟩)) (fun d => ⟨child d,step d,_,rfl⟩)
  exact g.choose_spec

theorem lower_bound (a : Acc program.Step top.val) : H ^ H < before a := by
  rw [← Panel.exact_rank]
  exact Offset.rank_lt _ a (by change [1,3,2,5,3,6] < [1,3,2,5,4];decide)

theorem cross_lower_bound (a : Acc program.Step Cross.top) : H ^ H < before a := by
  rw [← Panel.exact_rank]
  exact Offset.rank_lt _ a (by change [1,3,2,5,3,6] < [1,3,3];decide)

end Googology.Y.One.Ladder
