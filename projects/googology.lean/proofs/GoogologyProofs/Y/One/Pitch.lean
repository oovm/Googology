import GoogologyProofs.Y.One.Even

namespace Googology.Y.One.Pitch
open BM4 Ribbon

/-- The two return addresses determine the copied interval and the change in value separately. -/
structure Frame (m : Layer) (j w q δ : ℕ) : Prop where
  last : q < w
  base : 0 < (m.col j).height
  ht : (m.col (j+w)).height = 2
  lo : (m.col (j+w)).parent 0 = j+q
  hi : (m.col (j+w)).parent 1 = j
  top : m.roof (j+w) = 1
  delta : m.value (j+q)+m.next.value j = m.value j+δ
  inside : ∀ i, j < i → i < j+w → 0 < (m.col i).height ∧ j ≤ (m.col i).parent 0

variable {m : Layer} {j w q δ : ℕ} (h : Frame m j w q δ)
include h

theorem width : 0 < w := Nat.zero_lt_of_lt h.last

theorem refs (d b) (le : b ≤ d) :
    let z := j+b*w
    let u := tape m j w d
    (cell u z).height = (m.col j).height ∧
    (∀ r, 0 < r → (cell u z).parent r = (m.col j).parent r) ∧
    (0 < b → (cell u z).parent 0 = z-w+q) ∧
    ∀ i, j < i → i < j+w → cell u (i+b*w) = shift j (b*w) (m.col i) := by
  have atCol (i) (l : i ≤ j+w) : cell (m.diagram (j+w)) i = m.col i := read_tab (by omega)
  obtain ⟨ht,hi,par,g⟩ := copied_rows (q := q) (s := m.diagram (j+w)) (tab_length _ _) (width h)
    (by rw [atCol _ (by omega)];exact h.base) (by rw [atCol _ le_rfl];exact h.ht)
    (by rw [atCol _ le_rfl];exact h.lo) (by rw [atCol _ le_rfl];exact h.hi) d b le
  rw [atCol j (by omega)] at ht hi
  refine ⟨ht,hi,par,fun i l u => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [tape,show j+i+b*w = j+b*w+i by omega,g i (by omega) (by omega),atCol _ u.le]

theorem upper (d b) (le : b ≤ d) (r) (l : 0 < r) (hr : r ≤ (m.col j).height) :
    integrate (tape m j w d) (roof m j w) (j+b*w) r = (m.atRow r).value j := by
  have p := width h
  obtain ⟨ht,par,_⟩ := refs h d b le
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [integrate,dite_eq_right (by omega),roof_at _ j le_rfl (by omega),m.cap]
  | of_succ r lt ih =>
    have back := m.backward j r lt
    have old := prefix_value (m := m) (n := j+w) (s := tape m j w d) (cap := roof m j w)
      (fun _ a => Panel.old a d) (fun _ a => by simp only [roof,origin,ite_eq_left a])
      ((m.col j).parent r) (by omega) r (m.parent_height j r lt)
    rw [integrate,dite_eq_left ⟨by omega,by rw [par _ l];omega⟩,par _ l,ih (by omega),old,m.split_value j r lt]

theorem read (d b) (le : b ≤ d) (root : integrate (tape m j w d) (roof m j w) (j+b*w) 0 = m.value j + b*δ)
    (i) (hi : i < j+w) (r) (hr : r ≤ (m.col i).height) :
    integrate (tape m j w d) (roof m j w) (bump j (b*w) i) r =
      (m.atRow r).value i + (if j ≤ i ∧ r = 0 then b*δ else 0) := by
  have p := width h
  induction i using Nat.strongRecOn generalizing r with
  | ind i ih =>
    rcases lt_trichotomy i j with l | rfl | l
    · rw [bump,ite_eq_left l,ite_eq_right (by omega),Nat.add_zero]
      exact prefix_value (m := m) (n := j+w) (fun _ a => Panel.old a d)
        (fun _ a => by simp only [roof,origin,ite_eq_left a]) i hi r hr
    · rw [bump,ite_eq_right (lt_irrefl _)]
      cases r with
      | zero => rw [ite_eq_left ⟨le_rfl,rfl⟩];exact root
      | succ r =>
        rw [ite_eq_right (by omega),Nat.add_zero]
        exact upper h d b le _ (by omega) hr
    · have c := (refs h d b le).2.2.2 i l hi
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

theorem head (d b) (le : b ≤ d) :
    integrate (tape m j w d) (roof m j w) (j+b*w) 0 = m.value j + b*δ := by
  have p := width h
  have g := h.last
  induction b with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
    exact prefix_value (m := m) (n := j+w) (fun _ l => Panel.old l d)
      (fun _ l => by simp only [roof,origin,ite_eq_left l]) j (by omega) 0 (Nat.zero_le _)
  | succ b ih =>
    obtain ⟨ht,_,par,_⟩ := refs h d _ le
    have pos := h.base
    have e := par (Nat.succ_pos _)
    have endVal := read h d b (by omega) (ih (by omega)) (j+q) (by omega) 0 (Nat.zero_le _)
    rw [bump,ite_eq_right (by omega),ite_eq_left (by omega)] at endVal
    change integrate _ _ _ 0 = m.value (j+q) + b*δ at endVal
    rw [integrate,dite_eq_left ⟨by omega,by rw [e,Nat.succ_mul];omega⟩,e,
      show j+(b+1)*w-w+q = j+q+b*w by rw [Nat.succ_mul];omega,endVal,
      upper h d _ le 1 (by decide) h.base,Nat.succ_mul]
    change m.next.value j + (m.value (j+q) + b*δ) = _
    have := h.delta
    omega

theorem value (d b) (le : b ≤ d) (i) (l : j ≤ i) (u : i < j+w) :
    integrate (tape m j w d) (roof m j w) (i+b*w) 0 = m.value i + b*δ := by
  have g := read h d b le (head h d b le) i u 0 (Nat.zero_le _)
  rw [bump,ite_eq_right (by omega),ite_eq_left ⟨l,rfl⟩] at g
  exact g

end Googology.Y.One.Pitch
