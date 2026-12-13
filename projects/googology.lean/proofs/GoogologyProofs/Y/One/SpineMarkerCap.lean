import GoogologyProofs.Y.One.SpineRestartHeight

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {p s v w u z : Word} {b k d : ℕ}

/-- A new marker in a periodic output starts a whole copy. -/
theorem copied_marker (hi : ∀ y ∈ s, b < y)
    (pre : u ++ [b] <+: p ++ copies (b :: s) d)
    (settled : (p ++ b :: s).length ≤ u.length) :
    ∃ k, u = p ++ copies (b :: s) k := by
  obtain ⟨j,t,eq,r,part⟩ := locate_copy pre settled
  cases t with
  | nil => exact ⟨j,by simpa using eq⟩
  | cons a t =>
    have e := (List.cons.inj part).2
    have mem : b ∈ s := by rw [← e];simp
    exact ((hi _ mem).false).elim

theorem high_before_marker (hi : ∀ y ∈ v, b < y) (le : v ≤ s ++ b :: w) : v ≤ s := by
  by_contra! lt
  obtain ⟨t,eq⟩ := common_prefix (show s <+: s ++ b :: w from ⟨_,rfl⟩) lt.le le
  cases t with
  | nil => simp at eq;exact lt.ne eq
  | cons y t =>
    have big := hi y (by rw [← eq];simp)
    rw [← eq] at le
    exact le.not_gt (at_digit big)

/-- Subsequent edits may change the root arbitrarily. Only the
lexicographic upper bound from the periodic source is required. -/
theorem after_copies (hi : ∀ y ∈ v, b < y)
    (le : copies (b :: s) k ++ b :: v ≤ copies (b :: s) d) : v ≤ s := by
  induction k generalizing d with
  | zero =>
    cases d with
    | zero => exact (le.not_gt (by
        change b :: s < (b :: s) ++ b :: v
        exact lt_of_le_of_ne (prefix_le ⟨_,rfl⟩) (by
          intro bad;have := congrArg List.length bad;simp at this))).elim
    | succ d =>
      rw [copies_front] at le
      have one : b :: v ≤ copies (b :: s) d := tail_cancel (b :: s) le
      cases d with
      | zero => exact tail_cancel [b] one
      | succ d =>
        rw [copies_front,List.cons_append] at one
        have bound : v ≤ s ++ copies (b :: s) d := tail_cancel [b] one
        cases d with
        | zero => exact high_before_marker hi bound
        | succ d =>
          rw [copies_front,List.cons_append] at bound
          exact high_before_marker hi bound
  | succ k ih =>
    rw [copies_front,List.append_assoc] at le
    cases d with
    | zero =>
      change (b :: s) ++ (copies (b :: s) k ++ b :: v) ≤ b :: s at le
      exact (le.not_gt (lt_of_le_of_ne (prefix_le ⟨_,rfl⟩) (by
        intro bad;have := congrArg List.length bad;simp at this))).elim
    | succ d =>
      rw [copies_front] at le
      exact ih (tail_cancel _ le)

theorem copied_ceiling (pos : 0 < b) (hi : ∀ y ∈ s, b < y)
    (g : Node (p ++ (b :: s) ++ [b+1])) (good : Standard w)
    (lt : w < p ++ (b :: s) ++ [b+1])
    (le : p ++ copies (b :: s) k ++ b :: v ≤ w) (above : ∀ y ∈ v, b < y) :
    v ≤ s := by
  obtain ⟨d,larger⟩ := cofinal g.std g.active (x := ⟨w,good⟩) lt
  obtain ⟨o,e,pre,_⟩ := observed g.std g.active d
  have out := e.2
  rw [plain_output pos hi] at out
  obtain rfl := Option.some.inj out.symm
  have cmp := le.trans (larger.le.trans (prefix_le pre))
  rw [List.append_assoc p] at cmp
  exact after_copies above (tail_cancel p cmp)

end Googology.Y.One.Spine
