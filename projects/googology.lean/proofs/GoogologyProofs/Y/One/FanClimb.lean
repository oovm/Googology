import GoogologyProofs.Y.One.FanFixed

namespace Googology.Y.One.Fan
open Nest

def Agree (m u : Layer) (l : ℕ) :=
  ∀ i, i < l → m.value i = u.value i ∧ m.prior i = u.prior i

variable {m u : Layer} {l j h : ℕ}

theorem agree_seek (a : Agree m u l) (i) (hi : i < l) (x) : m.seek i x = u.seek i x := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    conv => lhs;rw [Layer.seek]
    conv => rhs;rw [Layer.seek]
    rw [(a i hi).2]
    by_cases b : u.prior i < i
    · rw [dite_eq_left b,dite_eq_left b,(a _ (b.trans hi)).1,ih _ b (b.trans hi)]
    · rw [dite_eq_right b,dite_eq_right b]

theorem agree_next (a : Agree m u l) : Agree m.next u.next l := by
  intro i hi
  have e : m.parent i = u.parent i := by rw [Layer.parent,Layer.parent,(a _ hi).1,agree_seek a i hi]
  simp only [Layer.next,e,(a _ hi).1]
  cases b : u.parent i with
  | none => simp
  | some p => simp [(a _ ((Layer.hit b).1.trans hi)).1]

theorem prefix_row {w : Word} (v : Word) (r) (i) (hi : i < w.length) :
    ((initial (w ++ v)).atRow r).value i = ((initial w).atRow r).value i := by
  suffices a : Agree ((initial (w ++ v)).atRow r) ((initial w).atRow r) w.length from (a i hi).1
  induction r with
  | zero =>
    change Agree (initial (w ++ v)) (initial w) _
    intro k l
    exact ⟨by simp only [initial,List.getElem?_append_left l],rfl⟩
  | succ r ih =>
    rw [Layer.atRow,Layer.atRow,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact agree_next ih

theorem positive (h d) : 0 < Cascade.entry h d := by
  induction d with
  | zero => rw [Cascade.start];exact Nat.pow_pos (by decide)
  | succ d ih =>
    cases h with
    | zero => rw [Cascade.entry];decide
    | succ h => rw [Cascade.entry];omega

/-- Every non-top row grows strictly along the tail. -/
theorem entry_rise (h d) : Cascade.entry (h+1) d < Cascade.entry (h+1) (d+1) := by
  conv => rhs;rw [Cascade.entry]
  exact Nat.lt_add_of_pos_left (positive _ _)

theorem climb {d : ℕ} (p : m.prior (j+1) = j)
    (a : ∀ r, r ≤ h → (m.atRow r).value j = Cascade.entry (h-r) d)
    (b : m.value (j+1) = Cascade.entry h (d+1)) :
    Full (m.col (j+1)) j h ∧ m.roof (j+1) = 1 ∧
    ∀ r, r ≤ h → (m.atRow r).value (j+1) = Cascade.entry (h-r) (d+1) := by
  have data (r) (l : r ≤ h) : (m.atRow r).value (j+1) = Cascade.entry (h-r) (d+1) ∧
      (m.atRow r).prior (j+1) = j := by
    induction r with
    | zero => exact ⟨b,p⟩
    | succ r ih =>
      obtain ⟨v,q⟩ := ih (by omega)
      have prev := a r (by omega)
      have e : h-r = h-(r+1)+1 := by omega
      have g : (m.atRow r).parent (j+1) = some j := by
        rw [Layer.parent,Layer.seek,q,dite_eq_left (by omega),v,prev,e,
          ite_eq_left ⟨positive _ _,entry_rise _ _⟩]
      rw [show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]
      simp only [Layer.next,g,v,prev,e,Option.getD_some,and_true]
      rw [Cascade.entry,Nat.add_sub_cancel]
  have links (r) (l : r < h) : (m.atRow r).parent (j+1) = some j := by
    obtain ⟨v,q⟩ := data r l.le
    rw [Layer.parent,Layer.seek,q,dite_eq_left (by omega),v,a r l.le,
      show h-r = h-(r+1)+1 by omega,ite_eq_left ⟨positive _ _,entry_rise _ _⟩]
  have endVal := (data h le_rfl).1
  rw [Nat.sub_self,Cascade.entry] at endVal
  obtain ⟨ht,par⟩ := Ray.column links (Layer.stop endVal.le)
  refine ⟨⟨ht,par⟩,?_,fun r l => (data r l).1⟩
  rw [← m.cap,ht];exact endVal

end Googology.Y.One.Fan
