import GoogologyProofs.Y.One.BatchStair

noncomputable section
namespace Googology.Y.One.Batch
open Ordinal Prime Graft Triangle Double

theorem boundary_factor : Factor [2,5,3,5] (H ^ ε₀) := by
  have eq : (⨆ d, BM4.rank (Period.diagonal d).val) = ε₀ :=
    (BM4.Cuts.limit 1).trans BM4.OneRow.rowType_one
  have w : weight (⨆ d, BM4.rank (Period.diagonal d).val) = H ^ ε₀ := by
    rw [weight,eq,omega0_opow_epsilon]
  rw [← w]
  apply limit (n := 3) rfl (by decide) (fun d => tile (Flat.stair d)) _ (fun _ h d => stairs h d)
  intro d
  have e : Zero.word (Period.diagonal d).val.val = Flat.stair d := Flat.stair_word d
  rw [← e]
  intro p z a q
  exact flat (Period.diagonal d) a q

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem example_step : instruction [1,3,2,5,4] 1 = some [1,3,2,5,3,6] := by
  let m := initial [1,3,2,5,4]
  have ht : (m.col 4).height = 2 := by decide +kernel
  have par : (m.col 4).parent 1 = 2 := by decide +kernel
  have roof : m.roof 4 = 1 := by decide +kernel
  let o := terminal m 4 1
  have rt : o.root = 2 := by simp [o,terminal,ht,par]
  have a : Correct m 4 1 o := terminal_correct
    (anchored (w := [1,3,2,5,4]) (by simp [Sequence.Legal]) rfl) (by omega) roof
  have four : o.value 4 = 3 := by
    have h : o.value 4 + 1 = 4 := a.down (by decide)
    omega
  have five : o.value 5 = 6 := by
    let t := BM4.expand (m.diagram 4) 1
    have h : (BM4.cell t 5).height = 2 := by decide +kernel
    have p : (BM4.cell t 5).parent 0 = 4 := by decide +kernel
    have q : (BM4.cell t 5).parent 1 = 4 := by decide +kernel
    have f : (BM4.cell t 4).height = 1 := by decide +kernel
    let g := fun i => m.roof (origin 4 o.root i)
    have top : g 5 = 2 := by unfold g;rw [rt];decide +kernel
    have base : g 4 = 1 := by unfold g;rw [rt];decide +kernel
    have low : integrate t g 4 0 = 3 := four
    change integrate t g 5 0 = 6
    rw [integrate,dite_eq_left (by omega),p,low,show 0+1 = (1 : ℕ) from rfl,integrate,dite_eq_left (by omega),
      q,integrate,dite_eq_right (by omega),integrate,
      dite_eq_right (by omega),top,base]
  change (resolve m 4 1).map (emit 4 1) = _
  rw [resolve,dite_eq_left (by omega),ite_eq_left roof,Option.map_some]
  change some (emit 4 1 o) = _
  rw [emit,rt]
  change some [o.value 0,o.value 1,o.value 2,o.value 3,o.value 4,o.value 5] = _
  rw [a.before 0 (by decide),a.before 1 (by decide),a.before 2 (by decide),
    a.before 3 (by decide),four,five]
  rfl

theorem standard : Standard [1,3,2,5,3,5] := by
  have h : Standard [1,3,2,5,4,9] := Cross.child_standard 2
  have g : Standard [1,3,2,5,4] := prefix_standard h ⟨[9],rfl⟩
  have u : Standard [1,3,2,5,3,6] := .next g ⟨1,by decide,example_step⟩
  exact lower_last (w := [1,3,2,5,3]) u

def endpoint : State := ⟨⟨_,standard⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 6 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem accessible : Acc program.Step endpoint.val :=
  (boundary_factor (p := Prime.seed 1) (z := endpoint) three_accessible rfl).choose

theorem exact_rank : before accessible = H ^ ε₀ := by
  have b := (boundary_factor (p := Prime.seed 1) (z := endpoint) three_accessible rfl).choose_spec
  have a : before three_accessible = H := First.initial_type
  have c : before accessible = H * H ^ ε₀ := b.trans (congrArg (· * H ^ ε₀) a)
  have h : (1 : Ordinal) + ε₀ = ε₀ := by
    simpa only [omega0_opow_epsilon] using
      (Ordinal.add_omega0_opow (a := 1) (b := ε₀) (by rw [omega0_opow_epsilon];exact one_lt_omega0.trans (omega0_lt_epsilon 0)))
  have g := opow_add H 1 ε₀
  rw [h,opow_one] at g
  exact c.trans g.symm

theorem exact_index : index endpoint accessible = H * ε₀ := by
  have f : ω ^ (H * ε₀) = before accessible := by
    rw [opow_mul,show ω ^ H = H from zero_fixed,exact_rank]
  exact (isNormal_opow one_lt_omega0).strictMono.injective ((power endpoint accessible).symm.trans f.symm)

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,3,5]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = endpoint.val from Subtype.ext e];exact accessible

end Googology.Y.One.Batch
