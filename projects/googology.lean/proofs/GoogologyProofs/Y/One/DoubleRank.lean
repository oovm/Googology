import GoogologyProofs.Y.One.ReturnStrip

noncomputable section
namespace Googology.Y.One.Double
open Prime Graft Triangle Ordinal

/-- For a branching single block the direct children are strictly
increasing, so their ranks already give the supremum without successors. -/
theorem evaluate {z : State} {n : ℕ} (len : (word z).length = n+1)
    (h : 2 < (initial (word z)).value n) (f : ℕ → Ordinal.{0})
    (branches : ∀ d, ∃ y : State, program.exec z.val d y.val ∧
      ∃ a : Acc program.Step y.val, before a = f d) :
    ∃ b : Acc program.Step z.val, before b = ⨆ d, f d := by
  choose y ex a rank using branches
  have b : Acc program.Step z.val := by
    constructor
    rintro t ⟨d,e⟩
    rw [Offset.unique e (ex d)]
    exact a d
  refine ⟨b,le_antisymm ((Offset.rank_le b _).mpr ?_) (Ordinal.iSup_le fun d => ?_)⟩
  · rintro t ⟨d,e⟩
    obtain rfl := Offset.unique e (ex d)
    have lt := branching len h (ex d) (ex (d+1))
    exact (Offset.rank_lt _ (a (d+1)) lt).trans_le
      ((rank (d+1)).le.trans (Ordinal.le_iSup f (d+1)))
  · rw [← rank]
    exact (Offset.rank_lt (a d) b (sound ⟨d,ex d⟩)).le

variable {p z : State} (a : Acc program.Step p.val) (e : word z = word p ++ [2,5])
include e

theorem branch (d) : ∃ y : State, program.exec z.val d y.val ∧ word y = attach p (word (peak d)) := by
  have h : Sequence.Legal (word p ++ [2,5]) := e ▸ legal z.val.property
  have b : raw.exec (word z) d (word p ++ powers d) :=
    ⟨z.property.1,by rw [e];exact instruction_eq h d⟩
  have len : (word z).length = (word p).length+1+1 := by simp [e]
  have big : 2 < (initial (word z)).value ((word p).length+1) := by simp [e,initial]
  refine ⟨⟨⟨_,.next z.val.property ⟨d,b⟩⟩,large (legal z.val.property) z.property len big b⟩,b,?_⟩
  change word p ++ powers d = word p ++ (Lift.branch (d+1)).tail
  rw [powers,Lift.branch,List.range_succ_eq_map (n := d+1),List.map_cons,List.tail_cons,List.map_map]
  simp [Function.comp_def,Lift.double_eq]

include a

theorem rank : ∃ b : Acc program.Step z.val, before b = before a * type Zero.Native.Earlier := by
  have len : (word z).length = (word p).length+1+1 := by simp [e]
  have big : 2 < (initial (word z)).value ((word p).length+1) := by simp [e,initial]
  rw [Zero.Native.orderType,Ordinal.mul_iSup]
  apply evaluate len big
  intro d
  obtain ⟨y,r,f⟩ := branch e d
  have c := Graft.accessible a (Return.below d) f
  refine ⟨y,r,c,?_⟩
  exact (Graft.full_rank a (Return.below d) f (First.power_acc (d+1)) c).trans
    (congrArg (before a * ·) (First.power_type d))

end Googology.Y.One.Double
