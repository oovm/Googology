import GoogologyProofs.Y.One.SpineLocalFloor

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {m a k : ℕ}

/-- A digit occurs somewhere in the block settled at step k. -/
def Settles (x : ℕ → Word) (a k : ℕ) : Prop :=
  ∃ u : Word, (x k).dropLast ++ u = (x (k+1)).dropLast ∧ a ∈ u

theorem Cut.prefix_ne (c : Cut x i r) (k : ℕ) : (x k).dropLast ≠ [] := by
  obtain ⟨n,z⟩ := c.seed
  have pre := c.trace.keep z (Nat.zero_le k)
  rw [z] at pre
  exact fun h => by rw [h] at pre;simp at pre

/-- Once the floor has occurred, lowering a newly settled digit back
to it requires either a minimal tip or a root in the old prefix. -/
theorem Cut.renewal (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (le : m ≤ k) (seen : ∃ t : Word, (x m).dropLast ++ t = (x k).dropLast ∧ a ∈ t)
    (again : Settles x a k) (big : a+1 < tip (x k)) :
    ∃ j < (x m).dropLast.length, RowScan.root (x k) = some j := by
  obtain ⟨v,e,bound⟩ := f.extend le
  obtain ⟨w,eq,mem⟩ := seen
  obtain rfl := List.append_cancel_left (e.trans eq.symm)
  obtain ⟨u,t,rfl,miss⟩ := last_mark mem
  rw [List.forall_mem_append,List.forall_mem_cons] at bound
  have high : ∀ y ∈ t, a < y := fun y hy =>
    lt_of_le_of_ne (bound.2.2 y hy) (by rintro rfl;contradiction)
  let p := (x m).dropLast
  have g := (c.critical k).toNode
  have form : (x k).dropLast = (p ++ u) ++ a :: t := by rw [List.append_assoc];exact e.symm
  obtain ⟨z,ez,mz⟩ := again
  by_contra! no
  have localRoot (j) (hit : RowScan.root (x k) = some j) : (p ++ u).length ≤ j := by
    by_contra! lt
    have id : x k = p ++ u ++ a :: (t ++ [tip (x k)]) := by
      rw [← List.cons_append,← List.append_assoc,← form];exact word_tip g
    have hi : ∀ y ∈ t ++ [tip (x k)], a ≤ y :=
      List.forall_mem_append.mpr ⟨bound.2.2,by simp;omega⟩
    have h := hit
    rw [id] at g h
    exact no j (root_gap pos bound.1 hi (c.prefix_ne m) g h lt) hit
  exact (lt_irrefl a) (g.local_floor form high big localRoot (c.trace.step k) ez a mz)

theorem Cut.settled_recurrence (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (many : Often (Settles x a)) :
    ∃ j < (x m).dropLast.length, Often (fun k => RowScan.root (x k) = some j) := by
  by_cases low : Often (fun k => tip (x k) = a+1)
  · exact c.recurrent_root pos f low
  unfold Often at low
  push Not at low
  obtain ⟨l,avoid⟩ := low
  obtain ⟨n,seed⟩ := c.seed
  obtain ⟨q,lo,t,eq,mem⟩ := many m
  apply Often.bounded (f := fun k => RowScan.root (x k))
  intro b
  obtain ⟨k,le,again⟩ := many (max (q+1) (max l b))
  obtain ⟨u,eu⟩ := c.trace.keep seed lo
  obtain ⟨v,ev⟩ := c.trace.keep seed (show q+1 ≤ k by omega)
  have seen : ∃ w : Word, (x m).dropLast ++ w = (x k).dropLast ∧ a ∈ w :=
    ⟨u ++ t ++ v,by rw [← List.append_assoc,← List.append_assoc,eu,eq,ev],by simp [mem]⟩
  have large := (f k (by omega)).1
  have ne := avoid k (by omega)
  exact ⟨k,by omega,c.renewal pos f (by omega) seen again (by omega)⟩

end Googology.Y.One.Spine
