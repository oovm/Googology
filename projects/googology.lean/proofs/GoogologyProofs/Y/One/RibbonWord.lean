import GoogologyProofs.Y.One.RibbonAdd

noncomputable section
namespace Googology.Y.One.Ribbon
open Prime Graft Triangle Tower Ordinal

variable {x : State}

theorem add_word (l : word x < [1,3]) (a : Acc program.Step x.val) :
    Adds (word x) (before a) := by
  have wf := (acc_iff x).mpr a
  intro v α c
  induction wf generalizing v α with
  | intro x _ ih =>
    let n := gap x
    have len : (word x).length = n+1 := Graft.size x
    by_cases z : n = 0
    · have h : word x = [1] := by
        have g := first x
        have sz : (word x).length = 1 := by omega
        generalize word x = w at g sz ⊢
        match w with
        | [] => contradiction
        | _::w => simp at sz;rw [sz];exact congrArg (fun i => [i]) g
      rw [power x a,Graft.base (by omega) a,opow_zero,h]
      rw [← Order.succ_eq_add_one]
      exact ⟨append_positive c.1 (h ▸ word_positive x),successor c.1 α c.2⟩
    have pos := Nat.pos_of_ne_zero z
    have last : 1 < (src x).value n := x.property.2 n pos (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n) len.symm)
    by_cases b : (src x).value n = 2
    · obtain ⟨u,s,_⟩ := chopped len pos
      have e : word x = word u ++ [2] := by
        have hi : n < (word x).length := by omega
        have f : (word x)[n] = 2 := by
          simp only [src,Panel.src,initial,List.getElem?_eq_getElem hi,Option.getD_some] at b
          exact b
        rw [end_two s len pos b,← f]
        apply List.ext_getElem
        · simp [len]
        intro i hi _
        rcases (show i < n ∨ i = n by omega) with g | rfl
        · rw [List.getElem_append_left (by simp [len];omega),List.getElem_dropLast]
        · rw [List.getElem_append_right (by simp [len])]
          simp [len]
      rw [power x a,Panel.end_index a len pos b s,Order.succ_eq_add_one,opow_add_one,
        ← power u (a.inv s),e]
      refine repeat_index (w := word u) ?_ (fun {_ _} g => ih u s (lt_trans (One.sound s) l) (a.inv s) g) c
      intro k
      rw [move_eq];exact Tower.rooted (root k) u
    have big : 2 < (src x).value n := by omega
    choose y run using big_step len big
    have branches : before a = ⨆ d, before (a.inv (show program.Step (y d).val x.val from ⟨d,run d⟩)) := by
      rw [power x a,Panel.branch_index a len big y run]
      simp only [power]
      exact (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
    have pv := append_positive c.1 (word_positive x)
    refine ⟨pv,fun k => ?_⟩
    let j := v.length+n+2
    have sz : (block k (v ++ word x)).length = j+1 := by rw [size,List.length_append,len];unfold j;omega
    have high : 2 < (initial (block k (v ++ word x))).value j :=
      lt_of_lt_of_le (by omega : 2 < k+4) (tall k pv _ (by unfold j;omega) (by omega))
    rw [branches,Ordinal.add_iSup,continuous]
    refine Acts.limit sz high (fun d => block k (v ++ word (y d))) _ ?_ ?_
    · exact fun p _ hw d => transport v k p hw l len big (run d)
    · intro d
      have s : Prime.machine.Step (y d) x := ⟨d,run d⟩
      exact (ih _ s (lt_trans (One.sound s) l) (a.inv s) c).2 k

theorem full (l : word x < [1,3]) (a : Acc program.Step x.val) (k : ℕ) :
    Acts k (block k (word x)) (weight (before a)) := by
  simpa only [List.nil_append,zero_add] using (add_word l a empty).2 k

end Googology.Y.One.Ribbon
