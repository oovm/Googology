import GoogologyProofs.Y.One.RibbonAdd

noncomputable section
namespace Googology.Y.One.Ribbon
open Prime Graft Triangle Tower Ordinal

variable {w : List ℕ} {β : Ordinal.{0}} {x : State}

def Root (w : List ℕ) := ∀ k, Batch.Rooted (moved k w) (k+4)

theorem moved_tail (k w) (x : State) :
    moved k (w ++ (word x).tail) = pack (k+2) (moved k w) (word x) := by
  simp only [moved,pack,List.map_append]

theorem extend_root (r : Root w) (x : State) : Root (w ++ (word x).tail) := by
  intro k
  rw [moved_tail]
  exact Tower.rooted (r k) x

theorem mult_word (r : Root w) (f : Adds w β)
    (l : word x < [1,3]) (a : Acc program.Step x.val) :
    Adds (w ++ (word x).tail) (β * before a) := by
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
      have e : (word x).tail= (word u).tail ++ [2] := by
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
      exact repeat_index (extend_root r u)
        (fun {_ _} g => ih u s (lt_trans (One.sound s) l) (a.inv s) g) c
    have big : 2 < (src x).value n := by omega
    choose y run using big_step len big
    have branches : before a = ⨆ d, before (a.inv (show program.Step (y d).val x.val from ⟨d,run d⟩)) := by
      rw [power x a,Panel.branch_index a len big y run]
      simp only [power]
      exact (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
    have tail : Positive (word x).tail := by
      intro i h
      rw [List.length_tail] at h
      have g := word_positive x (i+1) (by omega)
      simpa [initial] using g
    have pv := append_positive c.1 (append_positive (by simpa using (f empty).1) tail)
    refine ⟨pv,fun k => ?_⟩
    let j := v.length+w.length+n+1
    have sz : (block k (v ++ (w ++ (word x).tail))).length = j+1 := by
      rw [size,List.length_append,List.length_append,List.length_tail,len];unfold j;omega
    have high : 2 < (initial (block k (v ++ (w ++ (word x).tail)))).value j :=
      lt_of_lt_of_le (by omega : 2 < k+4) (tall k pv _ (by unfold j;omega) (by omega))
    rw [branches,Ordinal.mul_iSup,Ordinal.add_iSup,continuous]
    refine Acts.limit sz high (fun d => block k (v ++ (w ++ (word (y d)).tail))) _ ?_ ?_
    · intro p _ hw d
      rw [join,moved_tail,← List.append_assoc] at hw ⊢
      have h := Tower.commute (x := x) ⟨k+2,p ++ block k v,moved k w,r k⟩ hw l len big d
      rw [show instruction (word x) d = some (word (y d)) from (run d).2] at h
      rw [join,moved_tail,← List.append_assoc]
      exact h
    · intro d
      have s : Prime.machine.Step (y d) x := ⟨d,run d⟩
      exact (ih _ s (lt_trans (One.sound s) l) (a.inv s) c).2 k

theorem unit_root : Root [1] := by
  intro k
  rw [show moved k [1] = [k+4] by simp [moved];omega]
  exact root k

theorem unit_add : Adds [1] 1 := by
  intro v α c
  rw [← Order.succ_eq_add_one]
  refine ⟨append_positive c.1 ?_,successor c.1 α c.2⟩
  intro i h;change i < 1 at h;rw [show i = 0 by omega];decide

theorem add_word (l : word x < [1,3]) (a : Acc program.Step x.val) :
    Adds (word x) (before a) := by
  have e : [1] ++ (word x).tail = word x := by
    have h := first x
    have g : word x ≠ [] := x.property.1
    generalize word x = u at h g ⊢
    cases u with
    | nil => contradiction
    | cons i u => change i = 1 at h;rw [h];rfl
  intro v α c
  simpa only [e,one_mul] using mult_word unit_root unit_add l a c

theorem full (l : word x < [1,3]) (a : Acc program.Step x.val) (k : ℕ) :
    Acts k (block k (word x)) (weight (before a)) := by
  simpa only [List.nil_append,zero_add] using (add_word l a empty).2 k

end Googology.Y.One.Ribbon
