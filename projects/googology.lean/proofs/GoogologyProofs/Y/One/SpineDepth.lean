import GoogologyProofs.Y.One.SpinePinned

namespace Googology.Y.One.Spine
open RootSearch

/-- Row of the final parent search, after all diagonal transfers. -/
def terminalRow (n : ℕ) : Plan → ℕ
  | .base m => (m.col n).height-1
  | .push _ t => terminalRow n t

variable {m : Layer} {n j r : ℕ} {t : Plan}

/-- At least one unit is consumed by every vertical edge. -/
theorem height_charge (m : Layer) (i : ℕ) :
    (m.col i).height + m.roof i ≤ m.value i := by
  unfold Layer.col Layer.roof
  rw [Layer.climb]
  split
  · exact Nat.zero_add _ |>.le
  next p e =>
    have dec := (Layer.decreases e).2
    have h := height_charge m.next i
    change (m.next.col i).height+1 + m.next.roof i ≤ m.value i
    omega
termination_by m.value i
decreasing_by assumption

theorem sparse_anchored (anc : Anchored m n) : Anchored (Diagonal.sparse m) n := by
  refine ⟨anc.extract.pos,fun i hi big => ?_⟩
  obtain ⟨p,e⟩ := seek_hit anc.extract hi big le_rfl
  have hit : (Diagonal.sparse m).parent i = some p := by rw [Diagonal.parent];exact e
  rw [Layer.parent,Layer.seek] at hit
  split at hit
  · assumption
  · contradiction

/-- The neighbour of the root must still be active on the final
search row. Each intervening transfer consumes some of its value. -/
theorem neighbour_budget {m : Layer} {t : Plan} (f : RowScan.First m) (anc : Anchored m n)
    (found : search m n = some t) :
    t.root n < n ∧ t.depth + terminalRow n t + 1 ≤ (m.col (t.root n+1)).height +
      (m.roof (t.root n+1) - 1) ∧
    t.depth + terminalRow n t + 2 ≤ m.value (t.root n+1) := by
  rw [search] at found
  split at found
  next live =>
    split at found
    next =>
      obtain rfl := Option.some.inj found
      let r := (m.col n).height-1
      let j := (m.col n).parent r
      have hr : r < (m.col n).height := by unfold r;omega
      have lt : j < n := m.backward n r hr
      have edge : (m.atRow r).parent (j+1) = some j := (f.row r (m.edge n r hr)).1
      have h := (RowScan.at_edge edge).1
      have charge := height_charge m (j+1)
      have pos : 0 < m.roof (j+1) := (m.climb_le _).2.2 (anc.pos _ lt)
      change j < n ∧ 0 + r + 1 ≤ (m.col (j+1)).height + (m.roof (j+1)-1) ∧
        0 + r + 2 ≤ m.value (j+1)
      omega
    next =>
      obtain ⟨v,e,rfl⟩ := Option.map_eq_some_iff.mp found
      have upper := sparse_anchored anc
      obtain ⟨lt,_,budget⟩ := neighbour_budget (t := v) f.sparse upper e
      let j := v.root n
      have high : 1 < (Diagonal.sparse m).value (j+1) := by unfold j;omega
      have u := upper.prior (j+1) lt high
      have active : 0 < (m.col (j+1)).height := by
        by_contra! none
        simp [Diagonal.sparse,Nat.eq_zero_of_le_zero none] at u
      change v.depth + terminalRow n v + 2 ≤ m.roof (j+1) at budget
      have charge := height_charge m (j+1)
      change j < n ∧ v.depth+1 + terminalRow n v + 1 ≤ (m.col (j+1)).height +
        (m.roof (j+1)-1) ∧ v.depth+1 + terminalRow n v + 2 ≤ m.value (j+1)
      change j < n at lt
      omega
  · contradiction
termination_by m.value n
decreasing_by exact Layer.extract_lt (m := m) (i := n) (by assumption)

end Googology.Y.One.Spine
