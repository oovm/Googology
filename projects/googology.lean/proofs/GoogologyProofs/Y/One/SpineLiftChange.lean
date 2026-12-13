import GoogologyProofs.Y.One.SpineLiftOrder

namespace Googology.Y.One.Spine

variable {w v z : Word} {n n' i p q r : ℕ}

/-- At the first unequal position the larger threshold can select
a later parent, but it must still descend through the earlier one. -/
theorem parent_order (legal : Sequence.Legal w) (pw : z <+: w) (pv : z <+: v)
    (e : (initial w).parent z.length = some p) (f : (initial v).parent z.length = some q)
    (le : (initial w).value z.length ≤ (initial v).value z.length) :
    p ≤ q ∧ 0 < (initial v).value p ∧
      ∀ a, p < a → a ≤ q → (initial v).value p < (initial v).value a := by
  obtain ⟨lp,pos,small⟩ := Layer.hit e
  have lq := (Layer.hit f).1
  have same (i) (lt : i < z.length) : (initial v).value i = (initial w).value i := by
    rw [prefix_value_eq pw lt,prefix_value_eq pv lt]
  have pq := seek_floor lp (show 0 < (initial v).value p by rw [same p lp];exact pos)
    (show (initial v).value p < (initial v).value z.length by rw [same p lp];omega) f
  refine ⟨pq,by rw [same p lp];exact pos,?_⟩
  intro a pa aq
  have lt := aq.trans_lt lq
  rw [same p lp,same a lt]
  have positive : 0 < (initial w).value a := by
    have inside := lt.trans_le pw.length_le
    simpa [initial,List.getElem?_eq_getElem inside] using legal.1 _ (List.getElem_mem inside)
  by_contra! low
  exact pa.not_ge (seek_floor lt positive (low.trans_lt small) e)

/-- A strict gap in the lowered words cannot shrink when summing
through any number of the added bottom rows. -/
theorem ZeroLift.change (h : ZeroLift (initial w) n) (l : ZeroLift (initial v) n')
    (bot : Bottom (initial w) 0 n) (bot' : Bottom (initial v) 0 n')
    (size : ((initial v).col n').height = ((initial w).col n).height)
    (head : ∀ r ≤ ((initial w).col n).height, liftValue (initial w) n 0 r = liftValue (initial v) n' 0 r)
    (legal : Sequence.Legal w) (pw : z <+: w) (pv : z <+: v)
    (pos : 0 < z.length) (left : z.length ≤ n) (right : z.length < n')
    (le : (initial w).value z.length ≤ (initial v).value z.length)
    (row : r ≤ ((initial w).col n).height) :
    liftValue (initial w) n z.length r + (initial v).value z.length ≤
      liftValue (initial v) n' z.length r +
        ((initial w).value z.length - (if z.length = n then 1 else 0)) := by
  obtain ⟨p,e⟩ : ∃ p, (initial w).parent z.length = some p :=
    ⟨_,(initial w).edge z.length 0 (bot pos left).1⟩
  obtain ⟨q,f⟩ : ∃ q, (initial v).parent z.length = some q :=
    ⟨_,(initial v).edge z.length 0 (bot' pos right.le).1⟩
  obtain ⟨pq,positive,minimum⟩ := parent_order legal pw pv e f le
  have lp := (Layer.hit e).1
  have lq := (Layer.hit f).1
  induction row using Nat.decreasingInduction with
  | self =>
    rw [h.original bot left,← size,l.original bot' right.le,ite_eq_right right.ne,Nat.sub_zero]
    exact (Nat.add_comm _ _).le
  | of_succ r low next =>
    have old := h.common l bot bot' size head pw pv left right.le lp low.le
    have step := l.chain_le bot' (r := r) (by omega) (lq.trans right).le pq positive minimum
    rw [h.sum bot left low e,l.sum bot' right.le (by omega) f,old]
    omega

end Googology.Y.One.Spine
