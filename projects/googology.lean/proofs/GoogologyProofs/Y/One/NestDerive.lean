import GoogologyProofs.Y.One.NestIndex

noncomputable section
namespace Googology.Y.One.Nest
open Prime Graft Triangle Tower Batch Ordinal Double

variable {w : Word} {β : Ordinal.{0}} {x : State}

theorem extend_tail (r : Rooted w 1) (x : State) : Rooted (w ++ (word x).tail) 1 := by
  apply extend r
  intro i h
  rw [List.length_tail] at h
  have b : i+1 < (word x).length := by omega
  have a : 1 < (src x).value (i+1) := x.property.2 _ (by omega) b
  simp [src,Panel.src,initial,List.getElem?_eq_getElem b] at a
  rw [List.getElem?_eq_getElem (by rw [List.length_tail];omega),List.getElem_tail,Option.getD_some]
  exact a

theorem pack_tail (w : Word) (s) (x : State) :
    up (s+1) (w ++ (word x).tail) = pack s (up (s+1) w) (word x) := List.map_append

variable (B : Base)

theorem mult_word (r : Rooted w 1) (f : Add B w β)
    (l : word x < [1,3]) (a : Acc program.Step x.val) :
    Add B (w ++ (word x).tail) (β * before a) := by
  have wf := (acc_iff x).mpr a
  intro v α c
  induction wf generalizing v α with
  | intro x _ ih =>
    let n := gap x
    have len : (word x).length = n+1 := Graft.size x
    by_cases z : n = 0
    · have h : (word x).tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_tail,len,z])
      rw [power x a,Graft.base (by omega) a,opow_zero,h,List.append_nil,mul_one]
      exact f c
    have pos := Nat.pos_of_ne_zero z
    have last : 1 < (src x).value n := x.property.2 n pos (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) len.symm)
    by_cases b : (src x).value n = 2
    · obtain ⟨u,s,_⟩ := chopped len pos
      have e : (word x).tail = (word u).tail ++ [2] := by
        have hi : n < (word x).length := by omega
        have f : (word x)[n] = 2 := by
          simp only [src,Panel.src,initial,List.getElem?_eq_getElem hi,Option.getD_some] at b
          exact b
        rw [end_two s len pos b]
        apply List.ext_getElem
        · simp [len];omega
        intro i l _
        rw [List.getElem_tail]
        rw [List.length_tail,len] at l
        by_cases b : i+1 < n
        · rw [List.getElem_append_left (by simp [len];omega),List.getElem_tail,List.getElem_dropLast]
        · rw [List.getElem_append_right (by simp [len];omega)]
          have e : i+1 = n := by omega
          simp [e,f]
      rw [power x a,Panel.end_index a len pos b s,Order.succ_eq_add_one,opow_add_one,
        ← power u (a.inv s),e,← List.append_assoc w,← mul_assoc]
      exact repeat_add B (extend_tail r u)
        (fun {_ _} g => ih u s (lt_trans (One.sound s) l) (a.inv s) g) c
    have big : 2 < (src x).value n := by omega
    choose y run using big_step len big
    have branches : before a = ⨆ d, before (a.inv (show program.Step (y d).val x.val from ⟨d,run d⟩)) := by
      rw [power x a,Panel.branch_index a len big y run]
      simp only [power]
      exact (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
    rw [branches,Ordinal.mul_iSup]
    refine add_limit B (extend_tail r x) (f := fun d => w ++ (word (y d)).tail) ?_ ?_ c
    · intro t p hw d
      rw [pack_tail] at hw ⊢
      have a' : Rooted (up (t+1) w) (t+2) := by
        rw [show t+2 = 1+(t+1) by omega];exact root_up r _
      have h := Tower.commute (x := x) ⟨t,p,_,a'⟩ hw l len big d
      rw [show instruction (word x) d = some (word (y d)) from (run d).2] at h
      rw [pack_tail];exact h
    · intro d u γ g
      have s : Prime.machine.Step (y d) x := ⟨d,run d⟩
      exact ih _ s (lt_trans (One.sound s) l) (a.inv s) g

theorem times_pair : Times B [2,5] H := by
  intro w β r f v α c
  have u : Rooted (w ++ [2,5]) 1 := by
    apply extend r
    intro i h
    change i < 2 at h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  rw [show H = ⨆ d, BM4.rowType d from Zero.Native.orderType,Ordinal.mul_iSup]
  refine add_limit B u (f := fun d => w ++ (word (peak d)).tail) ?_ ?_ c
  · intro s p hw d
    have g : up (s+1) (w ++ [2,5]) = up (s+1) w ++ [s+3,s+6] := by
      simp [up];omega
    rw [g] at hw ⊢
    rw [pack_tail]
    exact double_step (k := s) (by rw [show s+2 = 1+(s+1) by omega];exact root_up r _) p hw d
  · intro d
    rw [← First.power_type d]
    exact mult_word B r f (Return.below d) (First.power_acc (d+1))

/-- A multiplier at the next depth acts on index increments at this depth. -/
def derived : Base where
  act := Times B
  lim := times_closed B
  finite := fun f _ r d => times_finite B f r d
  pair := times_pair B

end Googology.Y.One.Nest
