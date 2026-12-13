import GoogologyProofs.Y.One.SpineLiftSum

namespace Googology.Y.One.Spine
open BM4

variable {m t : Layer} {n r c k : ℕ}

theorem ZeroLift.head_rows (h : ZeroLift m n) (anc : Anchored m n)
    (row : r ≤ (m.col n).height) :
    liftValue m n 0 r + 1 = (m.atRow r).value n := by
  have cols (i) (hi : i < n) : cell (liftTape m n) i = m.col i := by
    unfold liftTape
    rw [read_tab (by omega),lifted,ite_eq_left hi]
  have correctTop : Correct m.extract n 2 (liftedTop m n) :=
    terminal_correct anc.extract (by rw [h.ht];decide) h.cap
  have old := prefix_value (m := m) (cap := (liftedTop m n).value) cols correctTop.before
  unfold liftValue
  rw [Nat.add_zero]
  apply propagate old le_rfl (by rw [h.head]) (by simp [h.head]) _ row
  rw [integrate,dite_eq_right (by rw [h.head];omega),m.cap]
  exact correctTop.down (by decide)

theorem Insert.Pair.row_value (pair : Insert.Pair c k m t) (i r : ℕ) :
    (t.atRow r).value (Insert.move c k i) = (m.atRow r).value i := by
  induction r generalizing m t with
  | zero => exact pair.val i
  | succ r ih =>
    rw [Layer.atRow,Layer.atRow,Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih pair.next

/-- Insertions in front of the marker preserve every boundary value,
including all the lower rows to which the old tip contributes. -/
theorem ZeroLift.head_agree (h : ZeroLift m n) (other : ZeroLift t (k+n))
    (anc : Anchored m n) (anc' : Anchored t (k+n))
    (pair : Insert.Pair c k m t) (le : c ≤ n) :
    (t.col (k+n)).height = (m.col n).height ∧
    ∀ r ≤ (m.col n).height, liftValue m n 0 r = liftValue t (k+n) 0 r := by
  have sz := (pair.summit n).2.ht
  rw [Insert.after _ le] at sz
  refine ⟨sz,fun r hr => ?_⟩
  have val := pair.row_value n r
  rw [Insert.after _ le,← h.head_rows anc hr,← other.head_rows anc' (by omega)] at val
  exact Nat.succ.inj val.symm

end Googology.Y.One.Spine
