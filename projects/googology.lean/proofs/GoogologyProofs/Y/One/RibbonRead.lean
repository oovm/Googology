import GoogologyProofs.Y.One.Ribbon

namespace Googology.Y.One.Ribbon
open BM4 Ladder

structure Shape (m : Layer) (j w : ℕ) : Prop where
  width : 0 < w
  base : (m.col j).height = 1
  cap : m.roof j = 1
  tip : Twin (m.col (j+w)) j
  top : m.roof (j+w) = 1
  inside : ∀ i, j < i → i < j+w → 0 < (m.col i).height ∧ j ≤ (m.col i).parent 0

variable {m : Layer} {j w : ℕ} (h : Shape m j w)
def tape (m : Layer) (j w d : ℕ) := BM4.expand (m.diagram (j+w)) d
def roof (m : Layer) (j w i : ℕ) := m.roof (origin (j+w) j i)

include h

theorem refs (d b) (le : b ≤ d) :
    let z := j+b*w
    let u := tape m j w d
    (cell u z).height = 1 ∧ (0 < b → (cell u z).parent 0 = z-w) ∧
    ∀ i, j < i → i < j+w → cell u (i+b*w) = shift j (b*w) (m.col i) := by
  have atCol (i) (l : i ≤ j+w) : cell (m.diagram (j+w)) i = m.col i := read_tab (by omega)
  obtain ⟨ht,par,g⟩ := copied (s := m.diagram (j+w)) (tab_length _ _) h.width
    (by rw [atCol _ (by omega)];exact h.base) (by rw [atCol _ le_rfl];exact h.tip) d b le
  refine ⟨ht,par,fun i l u => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [tape,show j+i+b*w = j+b*w+i by omega,g i (by omega) (by omega),atCol _ u.le]

omit h in
theorem roof_at (b i) (l : j ≤ i) (u : i < j+w) :
    roof m j w (i+b*w) = m.roof i := by
  cases b with
  | zero => simp only [roof,origin,Nat.zero_mul,Nat.add_zero,ite_eq_left u]
  | succ b =>
    unfold roof origin
    rw [Nat.succ_mul,ite_eq_right (by omega),Nat.add_sub_cancel_left,
      show i+(b*w+w)-(j+w) = (i-j)+b*w by omega,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega),Nat.add_sub_of_le l]

theorem head (d b) (le : b ≤ d) :
    integrate (tape m j w d) (roof m j w) (j+b*w) 0 = m.value j+b := by
  have p := h.width
  induction b with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero,Nat.add_zero]
    exact prefix_value (m := m) (n := j+w) (fun _ l => Panel.old l d)
      (fun _ l => by simp only [roof,origin,ite_eq_left l]) j (by omega) 0 (Nat.zero_le _)
  | succ b ih =>
    obtain ⟨ht,par,_⟩ := refs h d _ le
    have e := par (Nat.succ_pos _)
    rw [integrate,dite_eq_left ⟨by omega,by rw [e,Nat.succ_mul];omega⟩,e,
      show j+(b+1)*w-w = j+b*w by rw [Nat.succ_mul];omega,ih (by omega),
      integrate,dite_eq_right (by omega),roof_at _ j le_rfl (by omega),h.cap]
    omega

theorem read (d b) (le : b ≤ d) (i) (hi : i < j+w) (r) (hr : r ≤ (m.col i).height) :
    integrate (tape m j w d) (roof m j w) (bump j (b*w) i) r =
      (m.atRow r).value i + (if j ≤ i ∧ r = 0 then b else 0) := by
  have p := h.width
  induction i using Nat.strongRecOn generalizing r with
  | ind i ih =>
    rcases lt_trichotomy i j with l | rfl | l
    · rw [bump,ite_eq_left l,ite_eq_right (by omega),Nat.add_zero]
      exact prefix_value (m := m) (n := j+w) (fun _ a => Panel.old a d)
        (fun _ a => by simp only [roof,origin,ite_eq_left a]) i hi r hr
    · rw [bump,ite_eq_right (lt_irrefl _)]
      cases r with
      | zero => rw [ite_eq_left ⟨le_rfl,rfl⟩];exact head h d b le
      | succ r =>
        have ht := (refs h d _ le).1
        have t := h.base
        have e : r+1 = (m.col i).height := by omega
        rw [integrate,dite_eq_right (by omega),roof_at _ i le_rfl hi,ite_eq_right (by omega),
          Nat.add_zero,e,m.cap]
    · have c := (refs h d b le).2.2 i l hi
      have s := h.inside i l hi
      rw [bump,ite_eq_right (by omega)]
      induction hr using Nat.decreasingInduction with
      | self =>
        rw [integrate,dite_eq_right (by rw [c];simp [shift]),roof_at _ i l.le hi,
          m.cap,ite_eq_right (by omega),Nat.add_zero]
      | of_succ r lt next =>
        have back := m.backward i r lt
        have e : (cell (tape m j w d) (i+b*w)).parent r = bump j (b*w) ((m.col i).parent r) := by
          rw [c];rfl
        have hgt : (cell (tape m j w d) (i+b*w)).height = (m.col i).height := by rw [c];rfl
        rw [integrate,dite_eq_left ⟨by omega,by rw [e];unfold bump;split <;> omega⟩,e,next,
          ih _ back (back.trans hi) r (m.parent_height i r lt),m.split_value i r lt]
        by_cases z : r = 0
        · subst r;simp [l.le,s.2,Nat.add_assoc]
        · simp [z]

end Googology.Y.One.Ribbon
