import GoogologyProofs.Y.One.RowScan

namespace Googology.Y.One.RowScan

/-- The inclusive search window ends at the last input column. The row
index is common to every horizontal coordinate and cancels in comparisons. -/
def ceiling (v : ℕ → ℕ) (n a : ℕ) : Option ℕ :=
  (List.range' a (n+1-a)).find? fun j => decide (0 < v j)

def contiguous (v : ℕ → ℕ) (n j : ℕ) : Bool :=
  match ceiling v n (j+1) with
  | none => true
  | some k => decide (k = j+1)

/-- The lower row determines the chain; the upper row supplies both
the first occupied slot and the gap test. -/
def probe (below : ℕ → Option ℕ) (v : ℕ → ℕ) (n i z : ℕ) : Option ℕ :=
  match below i with
  | none => none
  | some p =>
    if _h : p < i then
      match ceiling v n p with
      | none => none
      | some j =>
        if contiguous v n j then
          if v j < z then some j else probe below v n p z
        else none
    else none
termination_by i

theorem here {v : ℕ → ℕ} {n a : ℕ} (b : a ≤ n) (pos : 0 < v a) :
    ceiling v n a = some a := by
  rw [ceiling, show n+1-a = (n-a)+1 by omega]
  simp [List.range',pos]

theorem hole {v : ℕ → ℕ} {n a : ℕ} (b : a < n) (miss : v a = 0)
    (pos : 0 < v (a+1)) : ceiling v n a = some (a+1) := by
  rw [ceiling, show n+1-a = (n+1-(a+1))+1 by omega,List.range']
  have eq := here (n := n) (a := a+1) b pos
  simp only [ceiling] at eq
  simpa [miss] using eq

theorem probe_eq {m : Layer} (f : First m) {n i z : ℕ} (b : i ≤ n)
    (le : z ≤ m.next.value i) :
    probe m.parent m.next.value n i z = m.next.seek i z := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [probe,Layer.seek]
    cases e : m.parent i with
    | none =>
      have eq : m.next.prior i = i := by simp [Layer.next,e]
      rw [eq,dite_eq_right (lt_irrefl _)]
    | some p =>
      have lt := (Layer.hit e).1
      have a : m.next.prior i = p := by simp [Layer.next,e]
      obtain ⟨child,dom⟩ := f e
      have pos := (Layer.decreases child).1
      have after := here (n := n) (a := p+1) (lt.trans_le b) pos
      simp only [a,dite_eq_left lt]
      cases ep : m.parent p with
      | none =>
        have zero : m.next.value p = 0 := by simp [Layer.next,ep]
        have endAt : m.next.prior p = p := by simp [Layer.next,ep]
        have ge : z ≤ m.next.value (p+1) := le.trans (by
          simp only [Layer.next,e,child]
          exact Nat.sub_le_sub_right dom _)
        rw [hole (lt.trans_le b) zero pos,ite_eq_right (by omega),Layer.seek,
          endAt,dite_eq_right (lt_irrefl _)]
        have no : probe m.parent m.next.value n p z = none := by rw [probe,ep]
        simp [no,not_lt_of_ge ge]
      | some q =>
        have present := (Layer.decreases ep).1
        have adj : contiguous m.next.value n p = true := by simp [contiguous,after]
        simp only [here (lt.le.trans b) present,adj,ite_true,present,true_and]
        split
        · rfl
        next h => exact ih p lt (lt.le.trans b) (le_of_not_gt h)

theorem parent_eq {m : Layer} (f : First m) {n i : ℕ} (b : i ≤ n) :
    probe m.parent m.next.value n i (m.next.value i) = m.next.parent i :=
  probe_eq f b le_rfl

end Googology.Y.One.RowScan
