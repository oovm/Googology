import GoogologyProofs.Y.One.PanelRank

noncomputable section
namespace Googology.Y.One.Panel
open Prime Graft Triangle Ordinal Double Batch

theorem instruction_eq {p : List ℕ} (a : Sequence.Legal (p ++ [2,5,3,6])) (d : ℕ) :
    instruction (p ++ [2,5,3,6]) d = some (p ++ pack (word (peak d))) := by
  let w := p ++ [2,5]
  let j := w.length
  let m := initial (w ++ [3,6])
  have hw : Sequence.Legal (w ++ [3,6]) := by simpa [w] using a
  have three : m.value j = 3 := by simp [m,initial,j]
  have six : m.value (j+1) = 6 := by simp [m,initial,j]
  let q := p.length
  have two : m.value q = 2 := by simp [m,w,initial,q]
  have mid : m.value (q+1) = 5 := by simp [m,w,initial,q]
  have h : m.parent j = some q := by
    have f : m.prior j = q+1 := by change j-1 = q+1;simp [j,w,q]
    have v : m.prior (q+1) = q := rfl
    have eq : j = q+2 := by simp [j,w,q]
    rw [Layer.parent,Layer.seek,f,dite_eq_left (by omega),mid,three,ite_eq_right (by decide),
      Layer.seek,v,dite_eq_left (by omega),two,ite_eq_left (by decide)]
  have b : Double.Shape m j 1 := Double.from_link three six rfl h two
  have e : instruction (w ++ [3,6]) d = some (w ++ (Double.powers d).map (· + 1)) :=
    Double.instruction_at (w := w) (δ := 1) hw b d
  rw [show p ++ [2,5,3,6] = w ++ [3,6] by simp [w],e]
  change some (w ++ (Double.powers d).map (· + 1)) = some (p ++ pack (Lift.branch (d+1)))
  rw [pack,Lift.branch,List.range_succ_eq_map (n := d+1),List.map_cons,List.tail_cons,List.map_map]
  simp [Function.comp_def,Lift.double_eq,w,Double.powers]

theorem child_factor (d : ℕ) : Factor (pack (word (peak d))) (H ^ BM4.rowType d) := by
  rw [← First.power_type d]
  intro p z a e
  exact full (Return.below d) (First.power_acc (d+1)) a e

theorem boundary_factor : Factor [2,5,3,6] (H ^ H) := by
  intro p z a e
  have len : (word z).length = (word p).length+3+1 := by simp [e]
  have big : 2 < (initial (word z)).value ((word p).length+3) := by simp [e,initial]
  have eq : H ^ H = ⨆ d, H ^ BM4.rowType d := by
    conv => lhs; rhs; rw [show H = ⨆ d, BM4.rowType d from Zero.Native.orderType]
    exact (isNormal_opow Batch.one_lt).leftOrdContinuous.map_ciSup bddAbove_of_small
  rw [eq,Ordinal.mul_iSup]
  apply Double.evaluate len big
  intro d
  have hw : Sequence.Legal (word p ++ [2,5,3,6]) := e ▸ legal z.val.property
  have b : raw.exec (word z) d (word p ++ pack (word (peak d))) :=
    ⟨z.property.1,by rw [e];exact instruction_eq hw d⟩
  let y : State := ⟨⟨_,.next z.val.property ⟨d,b⟩⟩,large (legal z.val.property) z.property len big b⟩
  exact ⟨y,b,child_factor d a (z := y) rfl⟩

theorem standard : Standard [1,3,2,5,3,6] := by
  have h : Standard [1,3,2,5,4,9] := Cross.child_standard 2
  have g : Standard [1,3,2,5,4] := prefix_standard h ⟨[9],rfl⟩
  exact .next g ⟨1,by decide,Batch.example_step⟩

def endpoint : State := ⟨⟨_,standard⟩,by
  refine ⟨by decide,fun i h l => ?_⟩
  change i < 6 at l
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem accessible : Acc program.Step endpoint.val :=
  (boundary_factor (p := Prime.seed 1) (z := endpoint) three_accessible rfl).choose

theorem exact_rank : before accessible = H ^ H := by
  have b := (boundary_factor (p := Prime.seed 1) (z := endpoint) three_accessible rfl).choose_spec
  have a : before three_accessible = H := First.initial_type
  have c : before accessible = H * H ^ H := b.trans (congrArg (· * H ^ H) a)
  have h : (1 : Ordinal) + H = H := by
    simpa only [show ω ^ H = H from zero_fixed] using
      (Ordinal.add_omega0_opow (a := 1) (b := H) (by rw [show ω ^ H = H from zero_fixed];exact Batch.one_lt))
  have g := opow_add H 1 H
  rw [h,opow_one] at g
  exact c.trans g.symm

theorem exact_index : index endpoint accessible = H * H := by
  have f : ω ^ (H * H) = before accessible := by
    rw [opow_mul,show ω ^ H = H from zero_fixed,exact_rank]
  exact (isNormal_opow one_lt_omega0).strictMono.injective ((power endpoint accessible).symm.trans f.symm)

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,3,6]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = endpoint.val from Subtype.ext e];exact accessible

end Googology.Y.One.Panel
