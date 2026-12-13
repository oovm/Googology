import GoogologyProofs.Y.One.SpineLiftTest

namespace Googology.Y.One.Spine

variable {w p s : Word} {i c b : ℕ}

/-- Every digit of the native continuation is at least the lowered tip,
including when the instruction only repeats the old suffix. -/
theorem Node.digit_floor (g : Node w) (i : ℕ) : tip w - 1 ≤ digit w i := by
  by_cases pl : Plain w
  · obtain ⟨q,a,t,pos,high,rfl⟩ := pl
    let u := a :: t
    have out := plain_output pos high q (i+1)
    have low (d : ℕ) : ∀ y ∈ Prime.copies u d, a ≤ y := by
      have base : ∀ y ∈ u, a ≤ y :=
        List.forall_mem_cons.mpr ⟨le_rfl,fun _ hy => (high _ hy).le⟩
      induction d with
      | zero => exact base
      | succ d ih =>
        rw [Prime.copies]
        exact List.forall_mem_append.mpr ⟨base,ih⟩
    have len := enough g.std g.active out
    rw [tip_end,Nat.add_sub_cancel,digit,agree g.std g.active out len,
      List.getElem?_take_of_lt (by omega),List.getElem?_append_right (by simp;omega),
      List.getElem?_eq_getElem (by simp only [List.length_append,List.length_singleton] at len ⊢;omega),
      Option.getD_some]
    exact low _ _ (List.getElem_mem _)
  have len : w.length = w.length-1+1 := by have := List.length_pos_iff.mpr g.single.1;omega
  obtain ⟨j,hit,_⟩ := RowScan.active (legal g.std) len g.active
  simpa using g.copy_lower (h := 0) (i := i) pl hit (by simp)

theorem Node.one_choice (g : Node (p ++ [c+1])) (hi : 2 < b) (le : b ≤ c) :
    machine.exec (p ++ [c+1]) (1,b) (p ++ [c,b]) := by
  have low := g.digit_floor 1
  rw [tip_end,Nat.add_sub_cancel] at low
  refine ⟨Nat.zero_lt_one,hi,le.trans low,?_⟩
  change _ = read _ 1 ++ [b]
  rw [one g.std (by omega),List.append_assoc]
  rfl

namespace Batch

/-- A final five looks through the whole stack of old blocks. -/
theorem five (g : Node ([1] ++ p ++ 3 :: (s ++ [5])))
    (left : ∀ y ∈ p, 3 ≤ y) (right : ∀ y ∈ s, 5 ≤ y) :
    Profile ([1] ++ p ++ 3 :: (s ++ [5])) 0 1 0 := by
  have base : Profile ([1] ++ 3 :: [5]) 0 1 0 := by
    refine ⟨.push (initial [1,3,5]) (.base (Diagonal.sparse (initial [1,3,5]))),?_,?_,rfl,?_⟩
    · rw [RootSearch.search,dite_eq_left (by decide +kernel),ite_eq_right (by decide +kernel),
        RootSearch.search,dite_eq_left (by decide +kernel),ite_eq_left (by decide +kernel)]
      rfl
    · decide +kernel
    · decide +kernel
  have leg : Sequence.Legal ([1] ++ p ++ 3 :: [5]) := by
    refine ⟨?_,.inr rfl⟩
    simp only [List.forall_mem_append,List.forall_mem_cons]
    exact ⟨⟨⟨by decide,by simp⟩,fun _ h => by have := left _ h;omega⟩,by simp⟩
  have core := base.insert_before (by decide) (by decide) left (by simp) leg
    (by simp [Active,initial])
  have form : [1] ++ p ++ 3 :: (s ++ [5]) = ([1] ++ p) ++ [3] ++ s ++ [5] := by simp
  rw [form] at g ⊢
  have old : Profile (([1] ++ p) ++ [3] ++ 5 :: []) 0 1 0 := by simpa using core
  exact old.insert_before (by simp) (by decide) right (by simp) (legal g.std) g.active

end Batch
end Googology.Y.One.Spine
