import GoogologyProofs.Y.One.SpineSharp

namespace Googology.Y.One.Spine.Batch

variable {p s z : Word} {y : ℕ}

/-- Seven also searches through a marked block, with a lowered digit
strictly above both four and five. -/
theorem seven (g : Node ([1] ++ p ++ 3 :: (s ++ [7])))
    (left : ∀ y ∈ p, 3 ≤ y) (right : ∀ y ∈ s, 7 ≤ y) :
    Profile ([1] ++ p ++ 3 :: (s ++ [7])) 0 1 0 := by
  have base : Profile ([1] ++ 3 :: [7]) 0 1 0 := by
    refine ⟨.push (initial [1,3,7]) (.base (Diagonal.sparse (initial [1,3,7]))),?_,?_,rfl,?_⟩
    · rw [RootSearch.search,dite_eq_left (by decide +kernel),ite_eq_right (by decide +kernel),
        RootSearch.search,dite_eq_left (by decide +kernel),ite_eq_left (by decide +kernel)]
      rfl
    · decide +kernel
    · decide +kernel
  have leg : Sequence.Legal ([1] ++ p ++ 3 :: [7]) := by
    refine ⟨?_,.inr rfl⟩
    simp only [List.forall_mem_append,List.forall_mem_cons]
    exact ⟨⟨⟨by decide,by simp⟩,fun _ h => by have := left _ h;omega⟩,by simp⟩
  have core := base.insert_before (by decide) (by decide) left (by simp) leg
    (by simp [Active,initial])
  have form : [1] ++ p ++ 3 :: (s ++ [7]) = ([1] ++ p) ++ [3] ++ s ++ [7] := by simp
  rw [form] at g ⊢
  have old : Profile (([1] ++ p) ++ [3] ++ 7 :: []) 0 1 0 := by simpa using core
  exact old.insert_before (by simp) (by decide) right (by simp) (legal g.std) g.active

theorem seven_first (g : Node ([1] ++ block z 7)) (hi : ∀ a ∈ z, 9 ≤ a) :
    digit ([1] ++ block z 7) 1 = 12 := by
  have base : Node ([1] ++ 3 :: [7]) := by
    have step : machine.Step [1,3,7] [1,4] :=
      (seed_children 1 _).mpr ⟨1,7,by decide,by decide,by decide,rfl⟩
    exact (seed_node 1).child step
  have long : Node ([1,3] ++ z ++ [7]) := by simpa [block] using g
  have hit : RowScan.root ([1,3] ++ 7 :: []) = some 0 :=
    (seven (p := []) (s := []) base (by simp) (by simp)).hit (legal base.std)
  have eq := early_digit (p := [1,3]) (a := 7) (s := []) (u := z) (j := 1) base long
    (by decide) (fun _ h => by have := hi _ h;omega) (by simp) hit (by decide)
  have val : digit ([1,3] ++ [7]) 1 = 12 := by
    let w : Word := [1,3,7]
    let m := initial w
    have g' : Node w := base
    have plan : Profile w 0 1 0 := seven (p := []) (s := []) base (by simp) (by simp)
    have len : w.length = 2+1 := rfl
    have bot := g'.root_bottom len (plan.hit (legal g'.std))
    have h : ZeroLift m 2 := plan.zero_lift g'
    have anc := anchored (legal g'.std) len
    have ht : (m.col 2).height = 2 := by unfold m w;decide +kernel
    have edge : m.parent 1 = some 0 := g'.three_parent plan (by decide) (by decide) rfl
    have atZero := h.head_rows anc (r := 0) (by omega)
    have atOne := h.head_rows anc (r := 1) (by omega)
    change liftValue m 2 0 0 + 1 = 7 at atZero
    have row : (m.atRow 1).value 2 = 4 := by unfold m w;decide +kernel
    rw [row] at atOne
    have old := h.original bot (i := 1) (by decide)
    rw [ht] at old
    change liftValue m 2 1 2 = 3 at old
    change digit w 1 = 12
    rw [g'.lift_digit len h (by decide)]
    change liftValue m 2 1 0 = 12
    rw [h.sum bot (by decide) (by omega) edge,h.sum bot (by decide) (by omega) edge]
    change liftValue m 2 1 2 + liftValue m 2 0 1 + liftValue m 2 0 0 = 12
    rw [old]
    omega
  rw [show [1] ++ block z 7 = [1,3] ++ z ++ [7] by simp [block]]
  exact eq.symm.trans val

theorem seven_high (g : Node ([1] ++ block z 7)) (hi : ∀ a ∈ z, 9 ≤ a)
    (plan : Profile ([1] ++ block z 7) 0 1 0) :
    ∃ t : Word, read ([1] ++ block z 7) (1+(z.length+1)) = [1] ++ 3 :: (z ++ 6 :: t) ∧
      t.length = z.length+1 ∧ (∀ a ∈ t, 12 ≤ a) := by
  let w := [1] ++ block z 7
  have high (j : ℕ) (lo : 1 ≤ j) (lt : j < 1+(z.length+1)) : 11 < digit w j := by
    have size : w.length = z.length+3 := by simp [w,block]
    have cmp := (g.three_compare plan (i := 1) (j := j) (by decide)
      (by change 1 < w.length-1;omega) rfl lo (by change j < w.length-1;omega)).1
    have ge := g.profile_bound plan (k := j) lo (by change j < w.length;omega)
    change 1 + 1 + 0 + 1 ≤ (initial w).value j at ge
    rw [seven_first g hi] at cmp
    change 12 + (initial w).value j ≤ digit w j + 3 at cmp
    omega
  obtain ⟨t,out,len,above⟩ := Node.read_segment (w := w) g (n := z.length+1) high
  have oneRead : read w 1 = [1] ++ 3 :: (z ++ [6]) := by
    rw [show w = ([1] ++ 3 :: z) ++ [6+1] by simp [w,block],one (by simpa [w,block] using g.std)
      (by decide)]
    simp
  refine ⟨t,?_,len,above⟩
  rw [out,oneRead]
  simp

end Googology.Y.One.Spine.Batch
