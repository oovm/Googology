import GoogologyProofs.Y.One.Cascade

namespace Googology.Y.One.Cascade
open BM4

structure Shape (m : Layer) (j h : ℕ) : Prop where
  base : (m.col j).height = h
  cap : m.roof j = 1
  rows : ∀ r, r ≤ h → (m.atRow r).value j = 2^(h-r)
  ht : (m.col (j+1)).height = h+1
  top : m.roof (j+1) = 1
  par : ∀ r, r < h+1 → (m.col (j+1)).parent r = j

variable {m : Layer} {j h : ℕ} (u : Shape m j h)
include u

theorem root (d) : (terminal m (j+1) d).root = j := by
  simp [terminal,u.ht,u.par h (by omega)]

theorem read (d i r : ℕ) (hi : i ≤ d) (hr : r ≤ h) :
    integrate (BM4.expand (m.diagram (j+1)) d) (fun x => m.roof (origin (j+1) j x))
      (j+i) r = entry (h-r) i := by
  let s := BM4.expand (m.diagram (j+1)) d
  let f := fun x => m.roof (origin (j+1) j x)
  have cap (a) : f (j+a) = 1 := by
    have e : origin (j+1) j (j+a) = j := by
      unfold origin
      split
      · omega
      · rw [Nat.add_sub_cancel_left,Nat.mod_one,Nat.add_zero]
    unfold f;rw [e,u.cap]
  change integrate s f (j+i) r = _
  induction i generalizing r with
  | zero =>
    have c (a) (l : a < j+1) : cell s a = m.col a := Panel.old l d
    have b (a) (l : a < j+1) : f a = m.roof a := by simp only [f,origin,ite_eq_left l]
    rw [start,Nat.add_zero,prefix_value c b j (by omega) r (by rw [u.base];exact hr)]
    exact u.rows r hr
  | succ i ih =>
    have t (a) (l : a ≤ j+1) : cell (m.diagram (j+1)) a = m.col a := read_tab (by omega)
    obtain ⟨ht,par⟩ := columns (j := j) (h := h) (s := m.diagram (j+1)) (tab_length _ _)
      (by rw [t _ (by omega)];exact u.base) (by rw [t _ le_rfl];exact u.ht)
      (by rw [t _ le_rfl];exact u.par) d i hi
    rw [show j+1+i = j+(i+1) by omega] at ht par
    change (cell s (j+(i+1))).height = h at ht
    change ∀ r, r < h → (cell s (j+(i+1))).parent r = j+i at par
    induction hr using Nat.decreasingInduction with
    | self => rw [integrate,dite_eq_right (by omega),cap,Nat.sub_self,entry]
    | of_succ r l next =>
      have e := par r l
      rw [integrate,dite_eq_left (by omega),e,next,ih r (by omega) l.le,
        show h-r = h-(r+1)+1 by omega,entry]

theorem values (d i) (hi : i ≤ d) : (terminal m (j+1) d).value (j+i) = entry h i := by
  change integrate _ (fun x => m.roof (origin (j+1) (terminal m (j+1) d).root x)) _ _ = _
  rw [root u,read u d i 0 hi (Nat.zero_le _),Nat.sub_zero]

end Googology.Y.One.Cascade
