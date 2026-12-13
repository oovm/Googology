import GoogologyProofs.Y.One.SharedRank

namespace Googology.Y.One.TreeSum
open Spine

/-- One bottom row, summed along the nearest smaller parent of each
column. The root starts at 2, and an implicit unit precedes it. -/
def row (v : Word) := (List.range v.length).map (Grid.entry (initial v) 1)
def code (v : Word) := 1 :: row v

variable {v : Word} {n i p j : ℕ}

theorem get (l : i < v.length) :
    (initial (code v)).value (1+i) = Grid.entry (initial v) 1 i := by
  simp [initial,code,row,Nat.add_comm 1 i,List.getElem?_range l]

structure Input (v : Word) (n : ℕ) : Prop where
  len : v.length = n+1
  one : (initial v).value 0 = 1
  high : ∀ i, 0 < i → i ≤ n → 1 < (initial v).value i

namespace Input
variable (h : Input v n)
include h

theorem legal : Sequence.Legal v := by
  constructor
  · intro x mem
    obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp mem
    have u : 0 < (initial v).value i := by
      rcases Nat.eq_zero_or_pos i with rfl|p
      · rw [h.one];decide
      · exact lt_trans (by decide : 0 < 1) (h.high i p (by rw [h.len] at l;omega))
    simpa [initial,List.getElem?_eq_getElem l] using u
  · exact .inr (by
      have e := h.one
      have l : 0 < v.length := by rw [h.len];omega
      simp only [initial,List.getElem?_eq_getElem l,Option.getD_some] at e
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem l,e])

theorem edge (a : 0 < i) (b : i ≤ n) : ∃ p, (initial v).parent i = some p :=
  ⟨_,(initial v).edge i 0 ((anchored h.legal h.len).active b (h.high i a b))⟩

theorem add (b : i ≤ n) (e : (initial v).parent i = some p) :
    (initial (code v)).value (1+i) =
      (initial v).value i + (initial (code v)).value (1+p) := by
  have l := (Layer.hit e).1
  have u := (anchored h.legal h.len).active b (h.high i (by omega) b)
  have id := Option.some.inj (((initial v).edge _ 0 u).symm.trans e)
  rw [get (by rw [h.len];omega),get (by rw [h.len];omega)]
  cases i with
  | zero => omega
  | succ i => rw [Grid.entry,id,min_eq_right (by omega),Grid.entry]

theorem base : (initial (code v)).value (1+0) = 2 := by
  rw [get (by rw [h.len];omega),Grid.entry];rfl

theorem above (b : i ≤ n) : 2 ≤ (initial (code v)).value (1+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl|u
    · exact h.base.ge
    obtain ⟨p,e⟩ := h.edge u b
    have l := (Layer.hit e).1
    rw [h.add b e]
    exact (ih _ l (l.le.trans b)).trans (Nat.le_add_left _ _)

/-- No column skipped by the old search can become the new parent. -/
theorem skipped (b : i ≤ n) (e : (initial v).parent i = some p) (lo : p < j) (hi : j < i) :
    (initial (code v)).value (1+i) ≤ (initial (code v)).value (1+j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have pos := (anchored h.legal h.len).pos j (hi.le.trans b)
    have weak : (initial v).value i ≤ (initial v).value j := by
      by_contra! bad
      exact lo.not_ge (seek_floor hi pos bad e)
    obtain ⟨q,f⟩ := h.edge (by omega : 0 < j) (hi.le.trans b)
    obtain ⟨lt,u,t⟩ := Layer.hit e
    have l := (Layer.hit f).1
    have bound := seek_floor lo u (t.trans_le weak) f
    have old : (initial (code v)).value (1+p) ≤ (initial (code v)).value (1+q) := by
      rcases bound.eq_or_lt with rfl|g
      · exact le_rfl
      · exact (Nat.le_add_left _ _).trans ((h.add b e).symm.le.trans (ih _ l g (l.trans hi)))
    rw [h.add b e,h.add (hi.le.trans b) f]
    exact Nat.add_le_add weak old

theorem parent (b : i ≤ n) (e : (initial v).parent i = some p) :
    (initial (code v)).parent (1+i) = some (1+p) := by
  let m := initial (code v)
  have l := (Layer.hit e).1
  have pos : 0 < m.value (1+p) := lt_of_lt_of_le (by decide : 0 < 2) (h.above (l.le.trans b))
  have small : m.value (1+p) < m.value (1+i) := by
    rw [show m.value (1+i) = _ from h.add b e]
    exact Nat.lt_add_of_pos_left ((anchored h.legal h.len).pos i b)
  suffices ∀ k, p < k → k ≤ i → m.seek (1+k) (m.value (1+i)) = some (1+p) from this i l le_rfl
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro left right
    have back : m.prior (1+(k+1)) = 1+k := rfl
    rw [Layer.seek,back,dite_eq_left (by omega)]
    rcases (show p ≤ k by omega).eq_or_lt with rfl|q
    · rw [ite_eq_left ⟨pos,small⟩]
    · rw [ite_eq_right (fun g => (h.skipped b e q right).not_gt g.2)]
      exact ih q (by omega)

theorem diff (b : i ≤ n) : (initial (code v)).next.value (1+i) = (initial v).value i := by
  rcases Nat.eq_zero_or_pos i with rfl|a
  · have e : (initial (code v)).parent (1+0) = some 0 := by
      rw [Layer.parent,Layer.seek,h.base,show (initial (code v)).prior (1+0) = 0 from rfl,
        dite_eq_left (by decide),show (initial (code v)).value 0 = 1 from rfl,ite_eq_left (by decide)]
    simp [Layer.next,e,h.base,h.one,show (initial (code v)).value 0 = 1 from rfl]
  obtain ⟨p,e⟩ := h.edge a b
  simp [Layer.next,h.parent b e,h.add b e]

end Input
end Googology.Y.One.TreeSum
