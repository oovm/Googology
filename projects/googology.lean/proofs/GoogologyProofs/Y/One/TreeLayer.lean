import GoogologyProofs.Y.One.TreeSum

namespace Googology.Y.One.TreeSum
open Spine

variable {v : Word} {n i j p : ℕ}

namespace Input
variable (h : Input v n)
include h

/-- On the new first difference row, the inherited search can jump
straight to the old parent: the omitted entries all failed that test. -/
theorem next_parent (b : i ≤ n) :
    (initial (code v)).next.parent (1+i) = ((initial v).parent i).map (1+·) := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · rw [Layer.stop (by rw [h.diff b,h.one]),Layer.stop h.one.le];rfl
  obtain ⟨p,e⟩ := h.edge pos b
  obtain ⟨lt,lo,hi⟩ := Layer.hit e
  have back : (initial (code v)).next.prior (1+i) = 1+p := by simp [Layer.next,h.parent b e]
  rw [e,Layer.parent,Layer.seek,back,dite_eq_left (by omega),h.diff b,h.diff (lt.le.trans b),
    ite_eq_left ⟨lo,hi⟩];rfl

theorem aligned : Offset.Aligned 1 (initial v).next (initial (code v)).next.next := by
  have out (i) (u : ¬i ≤ n) : (initial v).parent i = none ∧
      (initial (code v)).next.parent (1+i) = none := by
    have old : (initial v).value i = 1 := by
      simp [initial,List.getElem?_eq_none (by rw [h.len];omega : v.length ≤ i)]
    have new : (initial (code v)).value (1+i) = 1 := by
      have l : (code v).length ≤ 1+i := by simp [code,row,h.len];omega
      simp only [initial,List.getElem?_eq_none l,Option.getD_none]
    exact ⟨Layer.stop old.le,Layer.stop (by simp [Layer.next,Layer.stop new.le])⟩
  apply Offset.Aligned.of_prior
  · intro i
    change (match (initial (code v)).next.parent (1+i) with
      | none => 0 | some j => (initial (code v)).next.value (1+i) - (initial (code v)).next.value j) =
      (match (initial v).parent i with | none => 0 | some j => (initial v).value i - (initial v).value j)
    by_cases b : i ≤ n
    · rw [h.next_parent b,h.diff b]
      cases f : (initial v).parent i with
      | none => rfl
      | some j => simp [h.diff ((Layer.hit f).1.le.trans b)]
    · simp [(out i b).1,(out i b).2]
  · intro i
    change ((initial (code v)).next.parent (1+i)).getD (1+i) = 1+((initial v).parent i).getD i
    by_cases b : i ≤ n
    · rw [h.next_parent b];cases (initial v).parent i <;> rfl
    · simp [(out i b).1,(out i b).2]

theorem upper (b : i ≤ n) :
    (initial (code v)).next.roof (1+i) = (initial v).roof i ∧
    Offset.Moved 1 ((initial v).col i) ((initial (code v)).next.col (1+i)) := by
  unfold Layer.roof Layer.col
  rw [Layer.climb,Layer.climb.eq_1 (initial v),h.next_parent b]
  cases e : (initial v).parent i with
  | none => exact ⟨h.diff b,rfl,fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
  | some p =>
    obtain ⟨a,c⟩ := h.aligned.summit i
    refine ⟨a,congrArg Nat.succ c.ht,?_⟩
    intro r hr
    cases r with
    | zero => rfl
    | succ r => exact c.par r (Nat.lt_of_succ_lt_succ hr)

theorem lower (b : i ≤ n) : ∃ j, (initial (code v)).parent (1+i) = some j := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · refine ⟨0,?_⟩
    rw [Layer.parent,Layer.seek,h.base,show (initial (code v)).prior (1+0) = 0 from rfl,
      dite_eq_left (by decide),show (initial (code v)).value 0 = 1 from rfl,ite_eq_left (by decide)]
  obtain ⟨p,e⟩ := h.edge pos b
  exact ⟨_,h.parent b e⟩

theorem roof (b : i ≤ n) : (initial (code v)).roof (1+i) = (initial v).roof i := by
  obtain ⟨_,e⟩ := h.lower b
  unfold Layer.roof
  rw [Layer.climb,e]
  exact (h.upper b).1

theorem ht (b : i ≤ n) :
    ((initial (code v)).col (1+i)).height = ((initial v).col i).height+1 := by
  obtain ⟨_,e⟩ := h.lower b
  unfold Layer.col
  rw [Layer.climb,e]
  exact congrArg Nat.succ (h.upper b).2.ht

theorem par (b : i ≤ n) {r} (l : r < ((initial v).col i).height) :
    ((initial (code v)).col (1+i)).parent (r+1) = 1+((initial v).col i).parent r := by
  obtain ⟨_,e⟩ := h.lower b
  unfold Layer.col
  rw [Layer.climb,e]
  exact (h.upper b).2.par r l

theorem bottom (a : 0 < i) (b : i ≤ n) :
    ((initial (code v)).col (1+i)).parent 0 = 1+((initial v).col i).parent 0 := by
  have u := (anchored h.legal h.len).active b (h.high i a b)
  exact Option.some.inj (((initial (code v)).edge _ 0 (by rw [h.ht b];omega)).symm.trans
    (h.parent b ((initial v).edge _ 0 u)))

end Input
end Googology.Y.One.TreeSum
