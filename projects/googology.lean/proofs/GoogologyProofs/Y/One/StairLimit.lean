import GoogologyProofs.Y.One.StairCopy

noncomputable section
namespace Googology.Y.One.Period
open Prime Triangle Ordinal

def diagonal (d : ℕ) : BM4.Rows 1 :=
  ⟨BM4.diagonal 1 d,.single ⟨d,by simp [BM4.seedAt,BM4.seed],rfl⟩⟩

section
variable {p z : Prime.State} (a : Acc program.Step p.val)
  (e : z.val.val = p.val.val ++ [2,4])

include e
theorem branch (d : ℕ) :
    ∃ y : Prime.State, program.exec z.val d y.val ∧
      y.val.val = push p.val.val (Zero.word (diagonal d).val.val) := by
  have b : raw.exec z.val.val d (push p.val.val (Flat.stair d)) := by
    refine ⟨z.property.1,?_⟩
    have h := legal z.val.property
    rw [e] at h ⊢
    exact stair_instruction h d
  exact ⟨⟨⟨_,.next z.val.property ⟨d,b⟩⟩,push_single p _ (.start ⟨d,rfl⟩)⟩,b,
    by simp [diagonal,Flat.stair_word]⟩

include a
theorem boundary_acc : Acc program.Step z.val := by
  constructor
  rintro y ⟨d,h⟩
  obtain ⟨v,r,b⟩ := branch e d
  rw [Offset.unique h r]
  exact accessible a _ b

theorem boundary_index : index z (boundary_acc a e) = index p a + ε₀ := by
  have b := boundary_acc a e
  have calcIndex (d : ℕ) (y : Prime.State) (h : program.exec z.val d y.val) :
      index y (b.inv ⟨d,h⟩) = index p a + BM4.Cuts.boundary 1 d := by
    obtain ⟨v,r,g⟩ := branch e d
    obtain rfl : y = v := Subtype.ext (Offset.unique h r)
    exact rank a (diagonal d) g _
  apply le_antisymm
  · apply (index_le b _).mpr
    rintro y ⟨d,h⟩
    rw [calcIndex d y h,← BM4.OneRow.rowType_one]
    exact (add_lt_add_iff_left _).mpr (BM4.Cuts.upper 1 d)
  · have l (d : ℕ) : index p a + BM4.Cuts.boundary 1 d < index z b := by
      obtain ⟨y,h,_⟩ := branch e d
      rw [← calcIndex d y h]
      exact index_lt _ _ (sound ⟨d,h⟩)
    have le := (le_add_right (le_refl (index p a))).trans (l 0).le
    suffices g : ε₀ ≤ index z b - index p a from
      ((add_le_add_iff_left (index p a)).mpr g).trans_eq (Ordinal.add_sub_cancel_of_le le)
    rw [← BM4.OneRow.rowType_one,← BM4.Cuts.limit]
    apply Ordinal.iSup_le
    intro d
    apply (add_le_add_iff_left (index p a)).mp
    rw [Ordinal.add_sub_cancel_of_le le]
    exact (l d).le

theorem boundary_rank : before (boundary_acc a e) = before a * ε₀ := by
  rw [power z _,boundary_index a e,power p a,opow_add,omega0_opow_epsilon]

end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem example_step : instruction [1,3,3] 1 = some [1,3,2,5] := by
  let m := initial [1,3,3]
  let t := m.extract
  have h : (m.col 2).height = 1 := by decide +kernel
  have v : m.roof 2 = 2 := by decide +kernel
  have k : (t.col 2).height = 1 := by decide +kernel
  have r : (t.col 2).parent 0 = 0 := by decide +kernel
  have z : t.roof 2 = 1 := by decide +kernel
  let up := terminal t 2 1
  have rt : up.root = 0 := by simp [up,terminal,k,r]
  have run : resolve m 2 1 = some (rebuild m 2 1 up) := by
    rw [resolve,dite_eq_left (by omega),ite_eq_right (by omega)]
    change (resolve t 2 1).map _ = _
    rw [resolve,dite_eq_left (by omega),ite_eq_left z];rfl
  let o := rebuild m 2 1 up
  have f : Correct m 2 1 o :=
    correct (anchored (w := [1,3,3]) (by simp [Sequence.Legal]) rfl) (by decide) run
  have l : up.value 3 = 2 := by
    let s := BM4.expand (t.diagram 2) 1
    have a : (BM4.cell s 3).height = 1 := by decide +kernel
    have b : (BM4.cell s 3).parent 0 = 2 := by decide +kernel
    have c : (BM4.cell s 2).height = 0 := by decide +kernel
    change integrate s (fun i => t.roof (origin 2 up.root i)) 3 0 = 2
    rw [integrate,dite_eq_left (by omega),b,integrate,dite_eq_right (by omega),
      integrate,dite_eq_right (by omega),rt]
    decide +kernel
  have g : o.value 3 = 5 := by
    let s := BM4.tab (2+1*(2-up.root)) (lifted m 2 up.root)
    have a : (BM4.cell s 3).height = 2 := by decide +kernel
    have b : (BM4.cell s 3).parent 0 = 2 := by decide +kernel
    have c : (BM4.cell s 3).parent 1 = 2 := by decide +kernel
    have d : (BM4.cell s 2).height = 1 := by decide +kernel
    have e : integrate s up.value 2 0 = 2 := by
      have w : o.value 2 + 1 = 3 := f.down (by decide)
      change o.value 2 = 2
      omega
    have u : up.value 2 = 1 := by
      have j : (BM4.cell (BM4.expand (t.diagram 2) 1) 2).height = 0 := by decide +kernel
      change integrate (BM4.expand (t.diagram 2) 1)
        (fun i => t.roof (origin 2 up.root i)) 2 0 = 1
      rw [integrate,dite_eq_right (by omega),rt]
      decide +kernel
    change integrate s up.value 3 0 = 5
    rw [integrate,dite_eq_left (by omega),b,e,show 0+1 = (1 : ℕ) from rfl,integrate,dite_eq_left (by omega),c,
      integrate,dite_eq_right (by omega),integrate,dite_eq_right (by omega),l,u]
  change (resolve m 2 1).map (emit 2 1) = _
  rw [run,Option.map_some]
  change some (emit 2 1 o) = _
  rw [emit,show o.root = 0 from rt]
  have a : o.value 0 = 1 := f.before 0 (by decide)
  have b : o.value 1 = 3 := f.before 1 (by decide)
  have d : o.value 2 + 1 = 3 := f.down (by decide)
  change some [o.value 0,o.value 1,o.value 2,o.value 3] = _
  rw [a,b,show o.value 2 = 2 by omega,g]

theorem five_standard : Standard [1,3,2,5] := by
  have h : Standard [1,3,9] := .next (One.seed 2).property ⟨2,by decide,seed_instruction 2 2⟩
  have step (k) (g : Standard [1,3,k+2]) : Standard [1,3,k+1] :=
    lower_last (w := [1,3]) g
  have three := step 2 (step 3 (step 4 (step 5 (step 6 (step 7 h)))))
  exact .next three ⟨1,by decide,example_step⟩

theorem start : Standard [1,3,2,4] :=
  lower_last (w := [1,3,2]) five_standard

def top : Prime.State := ⟨⟨_,start⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 4 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl <;> decide⟩

theorem top_acc : Acc program.Step top.val :=
  boundary_acc (p := Prime.seed 1) three_accessible rfl

theorem top_index : index top top_acc = type Zero.Native.Earlier + ε₀ := by
  rw [boundary_index (p := Prime.seed 1) (z := top) three_accessible rfl,three_index]

theorem top_rank : before top_acc = type Zero.Native.Earlier * ε₀ := by
  rw [boundary_rank (p := Prime.seed 1) (z := top) three_accessible rfl]
  exact congrArg (· * ε₀) First.initial_type

theorem through {x : Term} (h : x.val ≤ [1,3,2,4]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) top_acc
  · rw [show x = top.val from Subtype.ext e];exact top_acc

end Googology.Y.One.Period
