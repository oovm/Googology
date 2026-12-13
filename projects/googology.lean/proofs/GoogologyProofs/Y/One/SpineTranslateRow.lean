import GoogologyProofs.Y.One.SpineWindowCopy

namespace Googology.Y.One.Spine
open BM4

variable {m : Layer} {q n i r : ℕ}

/-- In the first copy every link of an interior column is translated.
At the head only the bottom link is spliced. -/
theorem Wall.first_rows (wall : Wall m q n) (anc : Anchored m n)
    (ht : (m.col n).height = 2) (root : (m.col n).parent 1 = q) (one : m.roof n = 1)
    (left : q ≤ i) (right : i < n) (row : r ≤ (m.col i).height) :
    let s := BM4.expand (m.diagram n) 1
    let cap := fun k => m.roof (origin n q k)
    integrate s cap (i+(n-q)) r + (if r = 0 then m.value q else 0) =
      (m.atRow r).value i + (if r = 0 then m.value n - 1 else 0) := by
  let s := BM4.expand (m.diagram n) 1
  let cap := fun k => m.roof (origin n q k)
  let W := n-q
  have qn : q < n := left.trans_lt right
  have qh : (m.col q).height = 1 := by
    have l := m.parent_height n 1 (by omega)
    rw [root] at l
    by_contra ne
    have e : m.next.parent q = some ((m.col q).parent 1) := m.edge q 1 (by omega)
    rw [Layer.stop wall.base.le] at e
    contradiction
  have src (k) (l : q ≤ k) (h : k < n) : cap (k+W) = m.roof k := by
    have eq : k+W-n = k-q := by unfold W;omega
    simp only [cap,origin,ite_eq_right (show ¬k+W < n by unfold W;omega),eq,
      Nat.mod_eq_of_lt (show k-q < n-q by omega),Nat.add_sub_of_le l]
  have cellAt (k) (l : q ≤ k) (h : k < n) :
      cell s (k+W) = if k = q then splice 1 (m.col q) (m.col n) else shift q W (m.col k) := by
    unfold s
    rw [Insert.first_cell m (r := 1) ht root (by unfold W;omega),
      ite_eq_right (by unfold W;omega),show k+W-(n-q) = k by unfold W;omega]
    by_cases eq : k = q
    · rw [ite_eq_left eq,ite_eq_left (show k+W = n by unfold W;omega)]
    rw [ite_eq_right eq,ite_eq_right (show k+W ≠ n by unfold W;omega)]
  change integrate s cap (i+W) r + _ = _
  induction i using Nat.strongRecOn generalizing r with
  | ind i ih =>
    rcases left.eq_or_lt with eq|lt
    · subst i
      rcases Nat.eq_zero_or_pos r with rfl|pos
      · have down := (terminal_correct (d := 1) anc (by omega) one).down (by decide)
        simp only [One.terminal,ht,root] at down
        have hv : integrate s cap (q+W) 0 + 1 = m.value n := by
          rw [show q+W = n by unfold W;omega]
          exact down
        change integrate s cap (q+W) 0 + m.value q = m.value q + (m.value n-1)
        omega
      rw [show r = 1 by omega,integrate,dite_eq_right (by
        rw [cellAt _ le_rfl qn,ite_eq_left rfl];simp [splice,qh]),src _ le_rfl qn]
      simpa [qh] using (m.cap q).symm
    have eq := cellAt i lt.le right
    rw [ite_eq_right lt.ne'] at eq
    induction row using Nat.decreasingInduction with
    | self =>
      rw [integrate,dite_eq_right (by rw [eq];simp [shift]),src _ lt.le right,m.cap]
      have live := (wall.edge i lt right.le).1
      simp [Nat.ne_of_gt live]
    | of_succ r hr next =>
      have floor : q ≤ (m.col i).parent r := by
        cases r with
        | zero => exact (wall.edge i lt right.le).2
        | succ r => exact wall.high_edge lt.le right.le hr
      have back := m.backward i r hr
      have par : (cell s (i+W)).parent r = (m.col i).parent r + W := by
        rw [eq];simp [shift,bump,not_lt.mpr floor]
      have low := ih _ back floor (back.trans right) (m.parent_height i r hr)
      rw [integrate,dite_eq_left ⟨by rw [eq];exact hr,by rw [par];omega⟩,par,m.split_value i r hr]
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_zero] at next
      omega

end Googology.Y.One.Spine
