import GoogologyProofs.Y.One.PanelStep

noncomputable section
namespace Googology.Y.One.Panel
open Prime Graft Triangle Ordinal Batch Double

variable {x u : State} {n : ℕ}

theorem end_index (a : Acc program.Step x.val) (len : (word x).length = n+1) (pos : 0 < n)
    (last : (src x).value n = 2) (s : machine.Step u x) :
    index x a = Order.succ (index u (a.inv s)) := by
  refine le_antisymm ((index_le a _).mpr ?_) (Order.succ_le_iff.mpr (index_lt _ a (sound s)))
  intro v t
  have eq : v = u := Subtype.ext (Subtype.ext ((end_two t len pos last).trans (end_two s len pos last).symm))
  subst v
  exact Order.lt_succ _

theorem end_pack (len : (word x).length = n+1) (pos : 0 < n)
    (last : (src x).value n = 2) (s : machine.Step u x) :
    pack (word x) = pack (word u) ++ [3] := by
  have t : (word x).tail = (word u).tail ++ [2] := by
    have hi : n < (word x).length := by omega
    have f : (word x)[n] = 2 := by
      simp only [src,initial,List.getElem?_eq_getElem hi,Option.getD_some] at last
      exact last
    rw [end_two s len pos last]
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
  simp [pack,t]

theorem branch_index (a : Acc program.Step x.val) (len : (word x).length = n+1)
    (big : 2 < (src x).value n) (y : ℕ → State) (run : ∀ d, program.exec x.val d (y d).val) :
    index x a = ⨆ d, index (y d) (a.inv ⟨d,run d⟩) := by
  let f (d) := index (y d) (a.inv ⟨d,run d⟩)
  apply le_antisymm
  · apply (index_le a _).mpr
    rintro u ⟨d,e⟩
    obtain rfl : u = y d := Subtype.ext (Offset.unique e (run d))
    have g := branching len big (run d) (run (d+1))
    exact (index_lt _ (a.inv ⟨d+1,run (d+1)⟩) g).trans_le (Ordinal.le_iSup f (d+1))
  · exact Ordinal.iSup_le fun d => (index_lt _ a (sound ⟨d,run d⟩)).le

theorem factor (l : word x < [1,3]) (a : Acc program.Step x.val) :
    Factor (pack (word x)) (weight (index x a)) := by
  have wf := (acc_iff x).mpr a
  induction wf with
  | intro x _ ih =>
    intro pre dest ac eq
    let n := gap x
    have len : (word x).length = n+1 := size x
    by_cases z : n = 0
    · have h : (word x).tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_tail,len,z])
      rw [Graft.base (by omega) a,weight,opow_zero,opow_one]
      rw [pack,h] at eq
      exact initial_factor ac eq
    have pos := Nat.pos_of_ne_zero z
    have high : 1 < (src x).value n := x.property.2 n pos (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) len.symm)
    by_cases b : (src x).value n = 2
    · obtain ⟨u,s,_⟩ := chopped len pos
      rw [end_pack len pos b s] at eq
      rw [end_index a len pos b s,weight_next]
      refine Factor.iterate ?_ (opow_pos _ Double.positive) (rooted u) (by decide) ac eq
      intro p y c e
      exact ih u s (lt_trans (sound s) l) (a.inv s) c e
    have big : 2 < (src x).value n := by omega
    choose y run using big_step len big
    rw [branch_index a len big y run]
    have sz : (pack (word x)).length = n+1+1 := by simp [pack,len]
    have endAt : 2 < (initial (pack (word x))).value (n+1) := by
      have t := value (x := x) [] (by omega : n < (word x).length)
      rw [(layout _).pos _ pos,show off [] + n = n+1 by simp [off,Nat.add_comm]] at t
      change (initial (pack (word x))).value (n+1) = _ at t
      omega
    refine Batch.limit sz endAt (fun d => pack (word (y d))) _ ?_ ?_ ac eq
    · intro w hw d
      have g : instruction (word x) d = some (word (y d)) := (run d).2
      rw [commute hw l len big,g];rfl
    · intro d p z c e
      have s : machine.Step (y d) x := ⟨d,run d⟩
      exact ih _ s (lt_trans (sound s) l) (a.inv s) c e

theorem full (l : word x < [1,3]) (a : Acc program.Step x.val) :
    Factor (pack (word x)) (H ^ before a) := by
  rw [power x a]
  exact factor l a

end Googology.Y.One.Panel
