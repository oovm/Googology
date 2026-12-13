import GoogologyProofs.Y.One.SpineTranslateTest

namespace Googology.Y.One.Spine
open BM4

variable {s : Tape} {n q p : ℕ}

/-- A second insertion uses the first head as its root and keeps
the translated bottom link of the pending column. -/
theorem second_cell (len : s.length = n+1) (lt : q < n)
    (ht : (cell s n).height = 2) (root : (cell s n).parent 1 = q)
    (unit : (cell s q).height = 1) (par : (cell s n).parent 0 = p) (left : q ≤ p) :
    let w := n-q
    let c := cell (BM4.expand s 2) (n+w)
    c.height = 1 ∧ c.parent 0 = p+w := by
  let w := n-q
  have first : grow s = BM4.insert s n q 1 := by simp [grow,len,ht,root]
  have size : (grow s).length = n+w+1 := by simp [first,BM4.insert,w]
  have head : cell (grow s) n = splice 1 (cell s q) (cell s n) := by
    rw [first]
    unfold BM4.insert
    rw [read_tab (by omega),ite_eq_right (by omega),ite_eq_left rfl]
  have last : cell (grow s) (n+w) = shift q w (cell s n) := by
    rw [first]
    unfold BM4.insert
    rw [read_tab (by unfold w;omega),ite_eq_right (by omega),ite_eq_right (by unfold w;omega)]
    simp [w]
  have high : (cell (grow s) (n+w)).height = 2 := by rw [last];exact ht
  have addr : (cell (grow s) (n+w)).parent 1 = n := by
    rw [last];simp [shift,bump,root,w,Nat.add_sub_of_le lt.le]
  have second : grow (grow s) = BM4.insert (grow s) (n+w) n 1 := by
    rw [grow]
    simp only [size,Nat.add_sub_cancel,high,addr]
  have atHead : cell (BM4.expand s 2) (n+w) =
      splice 1 (cell (grow s) n) (cell (grow s) (n+w)) := by
    change cell (grow (grow s)).dropLast (n+w) = _
    rw [second]
    have live : n+w < (BM4.insert (grow s) (n+w) n 1).length-1 := by
      simp [BM4.insert];unfold w;omega
    have drop (t : Tape) (h : n+w < t.length-1) : cell t.dropLast (n+w) = cell t (n+w) := by
      simp only [cell,List.getElem?_dropLast,ite_eq_left h]
    rw [drop _ live]
    unfold BM4.insert
    rw [read_tab (by unfold w;omega),ite_eq_right (by omega),ite_eq_left rfl]
  change (cell (BM4.expand s 2) (n+w)).height = 1 ∧ (cell (BM4.expand s 2) (n+w)).parent 0 = p+w
  rw [atHead,head,last]
  simp [splice,shift,bump,unit,par,not_lt.mpr left]

end Googology.Y.One.Spine
