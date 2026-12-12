import GoogologyProofs.Y.One.GraftRank

noncomputable section
namespace Googology.Y.One.Return
open Prime Triangle Ordinal Graft

def endpoint : State := ⟨top,by
  refine ⟨by decide,fun i l b => ?_⟩
  change i < 4 at b
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide⟩

def block (d : ℕ) : State :=
  ⟨child d,large (n := 3) (legal top.property) endpoint.property rfl (by decide) (step d)⟩

theorem joined (d) : word (block d) = attach (Prime.seed 1) (word (peak d)) := by
  change branch d = [1,3] ++ (Lift.branch (d+1)).tail
  rw [branch,Lift.branch,List.range_succ_eq_map (n := d+1),List.map_cons,List.tail_cons,List.map_map]
  simp [Function.comp_def,Lift.double_eq]

theorem below (d) : word (peak d) < [1,3] :=
  One.sound (a := powerTerm (d+1)) (b := One.seed 1) ⟨d+1,routes.lift _⟩

theorem child_acc (d) : Acc program.Step (child d) :=
  Graft.accessible three_accessible (below d) (joined d)

theorem child_rank (d) :
    before (child_acc d) = type Zero.Native.Earlier * BM4.rowType d := by
  have g := Graft.full_rank three_accessible (below d) (joined d)
    (First.power_acc (d+1)) (child_acc d)
  exact g.trans (congrArg₂ (· * ·) First.initial_type (First.power_type d))

theorem accessible : Acc program.Step top := criterion.mpr fun _ => child_acc _

theorem exact_rank : before accessible = type Zero.Native.Earlier * type Zero.Native.Earlier := by
  have eq : before accessible = ⨆ d, before (child_acc d) := by
    apply le_antisymm
    · rw [limit accessible]
      exact Ordinal.iSup_le fun d => Ordinal.le_iSup (fun i => before (child_acc i)) (d+2)
    · exact Ordinal.iSup_le fun d => (Offset.rank_lt (child_acc d) accessible (sound ⟨d,step d⟩)).le
  rw [eq]
  simp only [child_rank]
  conv => rhs;rhs;rw [Zero.Native.orderType]
  rw [Ordinal.mul_iSup]

theorem exact_index : index endpoint accessible =
    type Zero.Native.Earlier + type Zero.Native.Earlier := by
  have e : ω ^ (type Zero.Native.Earlier + type Zero.Native.Earlier) = before accessible := by
    rw [opow_add,zero_fixed,exact_rank]
  exact (isNormal_opow one_lt_omega0).strictMono.injective ((power endpoint accessible).symm.trans e.symm)

theorem through {x : Term} (h : x.val ≤ [1,3,2,5]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = top from Subtype.ext e];exact accessible

end Googology.Y.One.Return
