import GoogologyProofs.Y.One.SpineLiftHead

namespace Googology.Y.One.Spine

variable {w v z : Word} {n n' i j p q r : ℕ}

/-- A suffix minimum occurs on the bottom chain of every subsequent
column before the end of the suffix. Each added row is increasing on it. -/
theorem ZeroLift.chain_le (h : ZeroLift (initial w) n) (bot : Bottom (initial w) 0 n)
    (low : r < ((initial w).col n).height) (inside : q ≤ n) (left : p ≤ q)
    (pos : 0 < (initial w).value p)
    (minimum : ∀ a, p < a → a ≤ q → (initial w).value p < (initial w).value a) :
    liftValue (initial w) n p r ≤ liftValue (initial w) n q r := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rcases left.eq_or_lt with rfl|lt
    · exact le_rfl
    have live := (bot (by omega : 0 < q) inside).1
    have e : (initial w).parent q = some (((initial w).col q).parent 0) :=
      (initial w).edge q 0 live
    have back := (Layer.hit e).1
    have bound := seek_floor lt pos (minimum q lt le_rfl) e
    have prev := ih _ back (back.le.trans inside) bound
      (fun a pa aq => minimum a pa (aq.trans back.le))
    rw [h.sum bot inside low e]
    exact prev.trans (Nat.le_add_left _ _)

/-- Below the common prefix the two reconstructions agree on every
row despite their different copy widths. -/
theorem ZeroLift.common (h : ZeroLift (initial w) n) (l : ZeroLift (initial v) n')
    (bot : Bottom (initial w) 0 n) (bot' : Bottom (initial v) 0 n')
    (size : ((initial v).col n').height = ((initial w).col n).height)
    (head : ∀ r ≤ ((initial w).col n).height, liftValue (initial w) n 0 r = liftValue (initial v) n' 0 r)
    (pw : z <+: w) (pv : z <+: v) (left : z.length ≤ n) (right : z.length ≤ n')
    (col : i < z.length) (row : r ≤ ((initial w).col n).height) :
    liftValue (initial w) n i r = liftValue (initial v) n' i r := by
  induction i using Nat.strongRecOn generalizing r with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · exact head _ row
    have eq : (initial v).parent i = (initial w).parent i := by
      rw [Layer.parent,Layer.parent,prefix_value_eq pw col,prefix_value_eq pv col,
        prefix_seek_eq pw col,prefix_seek_eq pv col]
    have live := (bot pos (by omega)).1
    have e : (initial w).parent i = some (((initial w).col i).parent 0) := (initial w).edge i 0 live
    have back := (Layer.hit e).1
    induction row using Nat.decreasingInduction with
    | self =>
      rw [h.original bot (by omega),← size,l.original bot' (by omega),
        prefix_value_eq pw col,prefix_value_eq pv col,ite_eq_right (by omega : i ≠ n),
        ite_eq_right (by omega : i ≠ n')]
    | of_succ r low next =>
      rw [h.sum bot (by omega) low e,l.sum bot' (by omega) (by omega) (eq.trans e),
        next,ih _ back (back.trans col) low.le]

end Googology.Y.One.Spine
