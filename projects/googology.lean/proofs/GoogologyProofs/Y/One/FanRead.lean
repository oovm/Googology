import GoogologyProofs.Y.One.Fan

namespace Googology.Y.One.Fan
open BM4 Ribbon

/-- Row k is counted down from the splice. The initial column is the only input. -/
def sum (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => v 0
  | k+1, 0 => v (k+1)
  | k+1, b+1 => sum v k (b+1) + sum v (k+1) b

structure Shape (m : Layer) (j w h : ℕ) (v : ℕ → ℕ) : Prop where
  width : 0 < w
  ht : h ≤ (m.col j).height
  rows : ∀ r, r ≤ h → (m.atRow r).value j = v (h-r)
  inner : ∀ i, 0 < i → i ≤ w → Full (m.col (j+i)) j (h+1) ∧ m.roof (j+i) = 1

variable {m : Layer} {j w h : ℕ} {v : ℕ → ℕ} (a : Shape m j w h v)
include a

theorem stage : Stage (m.diagram (j+w)) j w h := by
  have z (i) (l : i ≤ j+w) : cell (m.diagram (j+w)) i = m.col i := read_tab (by omega)
  refine ⟨tab_length _ _,by rw [z _ (by omega)];exact a.ht,fun i lo hi => ?_⟩
  rw [z _ (by omega)];exact (a.inner i lo hi).1

theorem upper (d b) (le : b ≤ d) (l : 0 < b) (r) (lo : h ≤ r) (hi : r ≤ (m.col j).height) :
    integrate (tape m j w d) (roof m j w) (j+b*w) r = (m.atRow r).value j := by
  have p := a.width
  have z : cell (m.diagram (j+w)) j = m.col j := read_tab (by omega)
  have u := (refs (stage a) p d _ le).1 l
  rw [z] at u
  have ht : (cell (tape m j w d) (j+b*w)).height = (m.col j).height := u.ht
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [integrate,dite_eq_right (by omega),roof_at _ j le_rfl (by omega),m.cap]
  | of_succ r lt ih =>
    have back := m.backward j r lt
    have old := prefix_value (m := m) (n := j+w) (s := tape m j w d) (cap := roof m j w)
      (fun _ l => Panel.old l d) (fun _ l => by simp only [roof,origin,ite_eq_left l])
      ((m.col j).parent r) (by omega) r (m.parent_height j r lt)
    have eq : (cell (tape m j w d) (j+b*w)).parent r = (m.col j).parent r := u.high r lo
    rw [integrate,dite_eq_left ⟨by omega,by rw [eq];omega⟩,eq,ih (by omega),old,m.split_value j r lt]

theorem read (d b r : ℕ) (le : b ≤ d) (hr : r ≤ h) :
    integrate (tape m j w d) (roof m j w) (j+b*w) r = sum v (h-r) b := by
  have p := a.width
  induction b generalizing r with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    have old := prefix_value (m := m) (n := j+w) (s := tape m j w d) (cap := roof m j w)
      (fun _ l => Panel.old l d) (fun _ l => by simp only [roof,origin,ite_eq_left l])
      j (by omega) r (hr.trans a.ht)
    rw [old,a.rows r hr]
    rcases hr.lt_or_eq with l | rfl
    · rw [show h-r = h-r-1+1 by omega,sum]
    · rw [Nat.sub_self,sum]
  | succ b ih =>
    have u := (refs (stage a) p d _ le).1 (by omega)
    rw [show cell (m.diagram (j+w)) j = m.col j from read_tab (by omega)] at u
    have ht : h ≤ (cell (tape m j w d) (j+(b+1)*w)).height := a.ht.trans_eq u.ht.symm
    induction hr using Nat.decreasingInduction with
    | self => rw [upper a d _ le (by omega) _ le_rfl a.ht,a.rows h le_rfl,Nat.sub_self,sum]
    | of_succ r l next =>
      have e : (cell (tape m j w d) (j+(b+1)*w)).parent r = j+b*w :=
        (u.low _ l).trans (by rw [Nat.succ_mul];omega)
      rw [integrate,dite_eq_left ⟨by omega,by rw [e,Nat.succ_mul];omega⟩,
        e,next,ih r (by omega) l.le,show h-r = h-(r+1)+1 by omega,sum]

theorem filled (d b i r) (le : b ≤ d) (lo : 0 < i) (hi : i < w) (hr : r ≤ h) :
    integrate (tape m j w d) (roof m j w) (j+b*w+i) r = sum v (h-r) (b+1) + 1 := by
  obtain ⟨ht,par⟩ := (refs (stage a) a.width d b le).2 i lo hi
  change (cell (tape m j w d) (j+b*w+i)).height = h+1 at ht
  have f (k) (l : k ≤ h) : (cell (tape m j w d) (j+b*w+i)).parent k = j+b*w := par k (by omega)
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [integrate,dite_eq_left ⟨by omega,by rw [f h le_rfl];omega⟩,f h le_rfl,
      read a d b h le le_rfl,integrate,dite_eq_right (by omega),
      show j+b*w+i = j+i+b*w by omega,roof_at _ (j+i) (by omega) (by omega),
      (a.inner i lo hi.le).2,Nat.sub_self,sum,sum,Nat.add_comm]
  | of_succ r l next =>
    rw [integrate,dite_eq_left ⟨by omega,by rw [f r l.le];omega⟩,f r l.le,next,read a d b r le l.le,
      show h-r = h-(r+1)+1 by omega,sum]
    omega

end Googology.Y.One.Fan
