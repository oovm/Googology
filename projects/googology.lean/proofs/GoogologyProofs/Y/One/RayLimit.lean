import GoogologyProofs.Y.One.RayStep

noncomputable section
namespace Googology.Y.One.Ray
open Triangle Ordinal

def node (k d : ℕ) : Term :=
  ⟨branch k d,.next (Cross.child_standard k) ⟨d,by simp [Cross.branch],instruction_eq k d⟩⟩

theorem step (k d) : program.exec (Cross.child k) d (node k d) :=
  ⟨by simp [Cross.child,Cross.branch],instruction_eq k d⟩

theorem criterion (k) : Acc program.Step (Cross.child k) ↔ ∀ d, Acc program.Step (node k d) := by
  refine ⟨fun a d => a.inv ⟨d,step k d⟩,fun a => ?_⟩
  constructor
  rintro y ⟨d,e⟩
  rw [Offset.unique e (step k d)]
  exact a d

theorem first_iff : Acc program.Step (Cross.child 2) ↔ ∀ d, Acc program.Step (node 2 (d+1)) := by
  rw [criterion]
  refine ⟨fun a d => a _,fun a d => ?_⟩
  cases d with
  | zero => exact Tower.accessible
  | succ d => exact a d

theorem rising (k d) : (node k d).val < (node k (d+1)).val := by
  have a : (node k d).val = branch k d := rfl
  have b : (node k (d+1)).val = branch k (d+1) := rfl
  rw [a,b,next]
  induction branch k d with
  | nil => exact List.Lex.nil
  | cons x xs ih => exact List.Lex.cons ih

theorem limit (k) (a : Acc program.Step (Cross.child k)) :
    before a = ⨆ d, before (a.inv ⟨d,step k d⟩) := by
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,e⟩
    obtain rfl := Offset.unique e (step k d)
    exact (Offset.rank_lt _ (a.inv ⟨d+1,step k (d+1)⟩) (rising k d)).trans_le
      (Ordinal.le_iSup (fun j => before (a.inv ⟨j,step k j⟩)) (d+1))
  · exact Ordinal.iSup_le fun d => (Offset.rank_lt _ a (One.sound ⟨d,step k d⟩)).le

end Googology.Y.One.Ray
