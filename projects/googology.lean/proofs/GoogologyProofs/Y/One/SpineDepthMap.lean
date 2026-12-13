import GoogologyProofs.Y.One.SpineDepth

namespace Googology.Y.One.Spine
open RootSearch

variable {m t : Layer} {a b : Plan} {n j c k : ℕ}

theorem Insert.Pair.sparse (pair : Insert.Pair c k m t) :
    Insert.Pair c k (Diagonal.sparse m) (Diagonal.sparse t) := by
  have p := Insert.pair_extract pair
  exact ⟨p.val,fun i => by rw [Diagonal.parent,Diagonal.parent];exact p.par i⟩

/-- Removing a block leaves both components of the actual search
profile unchanged, even when the root lies before the removed block. -/
theorem Insert.Pair.plan {m t : Layer} {a b : Plan} (pair : Insert.Pair c k m t)
    (left : RootSearch.search m n = some a) (right : RootSearch.search t (Insert.move c k n) = some b) :
    b.root (Insert.move c k n) = Insert.move c k (a.root n) ∧
    b.depth = a.depth ∧ terminalRow (Insert.move c k n) b = terminalRow n a := by
  have h := pair.summit n
  rw [RootSearch.search] at left right
  split at left
  next active =>
    rw [dite_eq_left (by rw [h.2.ht];exact active),h.1] at right
    split at left
    next one =>
      rw [ite_eq_left one] at right
      obtain rfl := Option.some.inj left
      obtain rfl := Option.some.inj right
      simp only [Plan.root,Plan.depth,terminalRow,h.2.ht]
      exact ⟨h.2.par _ (by omega),trivial,trivial⟩
    next ne =>
      rw [ite_eq_right ne] at right
      obtain ⟨u,e,rfl⟩ := Option.map_eq_some_iff.mp left
      obtain ⟨v,f,rfl⟩ := Option.map_eq_some_iff.mp right
      obtain ⟨id,d,r⟩ := Insert.Pair.plan (a := u) (b := v) pair.sparse e f
      exact ⟨id,congrArg Nat.succ d,r⟩
  · contradiction
termination_by m.value n
decreasing_by exact Layer.extract_lt (m := m) (i := n) (by assumption)

/-- The first vertical subtraction uses the actual root value. -/
theorem adjacent_budget (f : RowScan.First m) (anc : Anchored m n)
    (found : search m n = some a) (id : a.root n = j)
    (parent : m.parent (j+1) = some j) :
    m.value j + a.depth + terminalRow n a + 1 ≤ m.value (j+1) := by
  obtain ⟨lt,bound,_⟩ := neighbour_budget f anc found
  rw [id] at lt bound
  have pos : 0 < m.roof (j+1) := (m.climb_le _).2.2 (anc.pos _ lt)
  have charge := height_charge m.next (j+1)
  have dec := (Layer.decreases parent).1
  unfold Layer.col Layer.roof at bound
  unfold Layer.roof at pos
  rw [Layer.climb,parent] at bound pos
  simp only at bound pos
  unfold Layer.col Layer.roof at charge
  have eq : m.next.value (j+1) = m.value (j+1) - m.value j := by simp [Layer.next,parent]
  omega

end Googology.Y.One.Spine
