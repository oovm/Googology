import GoogologyProofs.Y.One.TreeGap

noncomputable section
namespace Googology.Y.One.TreeSum
open Spine Triangle Ordinal
open Suffix (weight)

variable {n k : ℕ}

/-- The extra 5 on the next stack costs strictly more than the complete
native return at the previous width, including its waiting prefix. -/
theorem jump (b : Acc Suffix.machine.Step (stack n (k+1)))
    (a : Acc Suffix.machine.Step (stack n k)) : weight a.rank < b.rank := by
  let c := (gate_iff n k).mpr a
  let p := (recover b).choose
  have cap : before c ≤ p.rank := by
    rw [SumRow.native]
    rcases (earlier n k).lt_or_eq with l|e
    · exact (Offset.rank_lt c p l).le
    · exact (Stack.same (w := (gate n k).val.val) (v := (Cell.top n (k+1)).val.val)
        ⟨_,c⟩ ⟨_,p⟩ e).le
  rw [price c a] at cap
  let x := b.inv (pop n (k+1))
  have up : weight a.rank ≤ 1 + x.rank := cap.trans (recover b).choose_spec
  have large : ω ≤ weight a.rank := by
    have lo : (1 : Ordinal) ≤ ω ^ a.rank := by
      simpa using Order.succ_le_iff.mpr (opow_pos a.rank omega0_pos)
    simpa only [weight,opow_one] using opow_le_opow_right omega0_pos lo
  have big : ω ≤ x.rank := by
    by_contra! lt
    obtain ⟨i,eq⟩ := lt_omega0.mp lt
    rw [eq,← Nat.cast_one (R := Ordinal),← Nat.cast_add] at up
    exact (natCast_lt_omega0 _).not_ge (large.trans up)
  rw [one_add_of_omega0_le big] at up
  exact up.trans_lt (b.rank_lt_of_rel (pop n (k+1)))

theorem certificate {L : Type} {lt : L → L → Prop} (D : Suffix.machine.Descent lt)
    {x : L} (a : Acc lt x) (h : D.holds (stack n (k+1)) x) :
    ∃ b : Acc Suffix.machine.Step (stack n k), weight b.rank < a.rank :=
  ⟨previous (D.accessible a h),(jump (D.accessible a h) _).trans_le (D.rank_le a h)⟩

theorem start (n : ℕ) : stack n 0 = [5] := by
  have eq : geometric (n+2) 0 = [1] := by simp [geometric]
  unfold stack Cell.branch Cell.row
  rw [eq];rfl

theorem first (n) : Acc Suffix.machine.Step (stack n 0) := by
  rw [start];exact Grid.five_ready

theorem four : Acc program.Step (One.seed 2) ↔
    ∀ k, Acc Suffix.machine.Step (Cell.branch 1 k ++ [5]) := seed 0

theorem limit (wf : program.Terminates) :
    One.limit wf = ⨆ n, ⨆ k, ((global.mp wf) n k).rank := by
  have formula (n) : (⨆ k, ((global.mp wf) n k).rank) =
      One.rank wf (One.seed (n+2)) := (height n (wf.apply _)).symm
  simp_rw [formula]
  rw [One.limit_eq]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact ((seeds_strict wf).monotone (show n ≤ n+2 by omega)).trans
      (Ordinal.le_iSup (fun j => One.rank wf (One.seed (j+2))) n)
  · exact Ordinal.iSup_le fun n => Ordinal.le_iSup (fun j => One.rank wf (One.seed j)) (n+2)

end Googology.Y.One.TreeSum
end
