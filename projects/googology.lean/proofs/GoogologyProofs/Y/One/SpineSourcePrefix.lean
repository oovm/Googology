import GoogologyProofs.Y.One.SpineFixedBarrier
import GoogologyProofs.Y.One.FanClimb

namespace Googology.Y.One.Spine.Insert
open BM4

variable {m t : Layer} {c k n i j b r : ℕ} {w u v : Word}

/-- Agreement at the original addresses, independent of the shift of the tip. -/
theorem same_initial (left : w <+: u) (right : w <+: v) :
    Fan.Agree (initial u) (initial v) w.length := by
  intro i hi
  exact ⟨(prefix_value_eq left hi).trans (prefix_value_eq right hi).symm,rfl⟩

theorem same_climb {m t : Layer} (a : Fan.Agree m t b) (hi : i < b) :
    m.climb i = t.climb i := by
  have par : m.parent i = t.parent i := by
    rw [Layer.parent,Layer.parent,(a i hi).1,Fan.agree_seek a i hi]
  rw [Layer.climb,Layer.climb.eq_1 t]
  cases e : m.parent i with
  | none => rw [par.symm.trans e,(a i hi).1]
  | some p => rw [par.symm.trans e,same_climb (Fan.agree_next a) hi]
termination_by m.value i
decreasing_by exact (Layer.decreases e).2

theorem same_col (a : Fan.Agree m t b) (hi : i < b) : m.col i = t.col i :=
  congrArg Layer.Summit.tower (same_climb a hi)

theorem same_ancestor (a : Fan.Agree m t b) (hi : i < b) (r : ℕ) :
    ancestor m.col r i = ancestor t.col r i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have eq : link m.col r i = link t.col r i := by rw [link,link,same_col a hi]
    rw [ancestor,ancestor.eq_1 t.col,eq]
    by_cases lt : link t.col r i < i
    · rw [dite_eq_left lt,dite_eq_left lt,ih _ lt (lt.trans hi)]
    · rw [dite_eq_right lt,dite_eq_right lt]

theorem same_extract (a : Fan.Agree m t b) : Fan.Agree m.extract t.extract b := by
  intro i hi
  refine ⟨congrArg Layer.Summit.top (same_climb a hi),?_⟩
  change (match (m.col i).height with | 0 => i | r+1 => ancestor m.col r i) =
    (match (t.col i).height with | 0 => i | r+1 => ancestor t.col r i)
  rw [same_col a hi]
  cases (t.col i).height with
  | zero => rfl
  | succ r => exact same_ancestor a hi r

theorem same_ascends (a : Fan.Agree m t b) (hi : i < b) (r j : ℕ) :
    ascends m r j i = ascends t r j i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have eq : link m.col r i = link t.col r i := by rw [link,link,same_col a hi]
    rw [ascends,ascends.eq_1 t,eq]
    by_cases le : i ≤ j
    · rw [ite_eq_left le,ite_eq_left le]
    rw [ite_eq_right le,ite_eq_right le]
    by_cases lt : link t.col r i < i
    · rw [dite_eq_left lt,dite_eq_left lt,ih _ lt (lt.trans hi)]
    · rw [dite_eq_right lt,dite_eq_right lt]

/-- Once a parent at or to the right of the root is copied, the two
different widths absorb the shift, even beyond the insertion point. -/
theorem copy_bump (lo : j < c) (le : c ≤ n) (k i : ℕ) :
    bump j (k+n-j) i = move c k (bump j (n-j) i) := by
  unfold bump move
  split <;> split <;> omega

end Googology.Y.One.Spine.Insert
