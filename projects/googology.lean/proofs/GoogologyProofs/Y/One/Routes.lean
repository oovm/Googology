import GoogologyProofs.Y.One.Flat
import GoogologyProofs.Y.Lift

namespace Googology.Y.One
open BM4

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private def small := initial [1,3]
private def middle := initial [1,2,4]

private theorem staircase_diagram : Zero.Same (middle.diagram 2) (grow (seed 2)) := by
  refine ⟨by rfl,?_⟩
  intro i hi
  change i < 3 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact ⟨by decide +kernel,fun r u => (Nat.not_lt_zero _ u).elim⟩
  · refine ⟨by decide +kernel,?_⟩
    intro r u
    change r < 1 at u
    rw [show r = 0 by omega];decide +kernel
  · refine ⟨by decide +kernel,?_⟩
    intro r u
    change r < 2 at u
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide +kernel

theorem stairs (d : ℕ) : instruction [1,2,4] d = some (Flat.stair (d+1)) := by
  have cap : ∀ i, i ≤ 2 → middle.roof i = 1 := by
    intro i l
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨_,mk⟩ := seed_marked 2
  obtain ⟨_,mu,live,_⟩ := grow_marked mk (by simp [seed])
  change (resolve middle 2 d).map (emit 2 d) = _
  rw [finish (j := 1) (k := 1) (by decide +kernel) (by decide +kernel) (by decide) cap,
    (staircase_diagram.expand mu live d).words]
  exact congrArg some (Flat.stair_word (d+1))

private theorem upper_diagram : Zero.Same (small.extract.diagram 1) (seed 1) := by
  refine ⟨by simp [Layer.diagram,seed],?_⟩
  intro i hi
  change i < 2 at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨by decide +kernel,fun r u => (Nat.not_lt_zero _ u).elim⟩
  · refine ⟨by decide +kernel,?_⟩
    intro r u
    change r < 1 at u
    rw [show r = 0 by omega];decide +kernel

private theorem upper (d : ℕ) :
    resolve small.extract 1 d = some (terminal small.extract 1 d) ∧
    (terminal small.extract 1 d).root = 0 ∧
    ∀ i, i ≤ d → (terminal small.extract 1 d).value i = 1 := by
  have top : small.extract.roof 1 = 1 := by decide +kernel
  have ht : (small.extract.col 1).height = 1 := by decide +kernel
  have p : (small.extract.col 1).parent 0 = 0 := by decide +kernel
  have rt : (terminal small.extract 1 d).root = 0 := by simp [terminal,ht,p]
  refine ⟨?_,rt,?_⟩
  · rw [resolve,dite_eq_left (by omega),ite_eq_left top]
  intro i hi
  obtain ⟨_,m⟩ := seed_marked 1
  have eq := upper_diagram.expand m (by simp [seed]) d
  have len : (BM4.expand (seed 1) d).length = d+1 := (diagonal_shape 0 d).1
  have z : (cell (BM4.expand (seed 1) d) i).height = 0 := by
    obtain ⟨_,a,b⟩ := diagonal_shape 0 d
    cases i with
    | zero => exact a
    | succ i => exact (b i hi).1
  have h : (cell (BM4.expand (small.extract.diagram 1) d) i).height = 0 :=
    (eq.cols i (by omega)).height.trans z
  change integrate _ _ i 0 = 1
  rw [integrate,dite_eq_right (by omega)]
  have origin0 : origin 1 (terminal small.extract 1 d).root i = 0 := by
    have := origin_lt (rt.trans_lt Nat.zero_lt_one) i
    omega
  change small.extract.roof (origin 1 (terminal small.extract 1 d).root i) = 1
  rw [origin0]
  decide +kernel

private def liftedTape (d : ℕ) := tab (1+d) (lifted small 1 0)

private theorem column (d i : ℕ) (hi : i ≤ d) :
    (cell (liftedTape d) i).height = i ∧
    ∀ r, r < i → (cell (liftedTape d) i).parent r = i-1 := by
  unfold liftedTape
  rw [read_tab (by omega)]
  cases i with
  | zero => exact ⟨by decide +kernel,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ i =>
    have base : (small.col 0).height = 0 := by decide +kernel
    have height : (small.col 1).height = 1 := by decide +kernel
    have par : (small.col 1).parent 0 = 0 := by decide +kernel
    simp only [lifted,origin,show ¬ i+1 < 1 by omega,ite_false,Nat.add_sub_cancel,
      Nat.sub_zero,Nat.mod_one,Nat.zero_add,base,height,Nat.div_one,mul_one,ite_true,stretch]
    refine ⟨by omega,?_⟩
    intro r hr
    simp [show r-i = 0 by omega,par,bump]

private theorem power (d : ℕ) (cap : ℕ → ℕ) (h : ∀ i, i ≤ d → cap i = 1)
    (i r : ℕ) (hi : i ≤ d) (hr : r ≤ i) :
    integrate (liftedTape d) cap i r = 2^(i-r) := by
  induction i generalizing r with
  | zero =>
    rw [integrate,dite_eq_right (by omega),h _ hi]
    simp
  | succ i ih =>
    obtain ⟨height,p⟩ := column d (i+1) hi
    induction hr using Nat.decreasingInduction with
    | self =>
      rw [integrate,dite_eq_right (by omega),h _ hi]
      simp
    | of_succ r lt up =>
      have e : (cell (liftedTape d) (i+1)).parent r = i := p r lt
      rw [integrate,dite_eq_left ⟨by omega,by omega⟩,e,up,ih _ (by omega) (by omega),
        show i+1-r = i-r+1 by omega,show i+1-(r+1) = i-r by omega,Nat.pow_succ,Nat.mul_two]

theorem lifted_branch (d : ℕ) : instruction [1,3] d = some (Lift.branch d) := by
  obtain ⟨e,root,top⟩ := upper d
  have ht : 0 < (small.col 1).height := by decide +kernel
  have z : small.roof 1 ≠ 1 := by decide +kernel
  change (resolve small 1 d).map (emit 1 d) = _
  rw [resolve,dite_eq_left ht,ite_eq_right z,e]
  change some (emit 1 d (rebuild small 1 d (terminal small.extract 1 d))) = _
  apply congrArg some
  simp only [emit,rebuild,root,Nat.sub_zero,mul_one,Nat.add_comm 1 d,Lift.branch]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [Lift.double_eq]
  have h := power d _ top i 0 (by omega) (Nat.zero_le _)
  unfold liftedTape at h
  rw [Nat.add_comm 1 d,Nat.sub_zero] at h
  exact h

theorem routes : Lift.Routes raw where
  lift d := ⟨by decide,lifted_branch d⟩
  stairs d := ⟨by decide,stairs d⟩
  flat := flat_step

/-- The embedding into the generated words does not require assuming
well-foundedness of the whole target order. -/
def fromSeed (x : Lift.Index) : Lift.State raw := ⟨Lift.display x,Lift.reachable routes x⟩

theorem fromSeed_lt (x : Lift.Index) : (fromSeed x).val < [1,3] := by
  cases x with
  | inl a => exact lt_trans (Lift.flat_lt a 0) (Lift.below 0)
  | inr n => exact Lift.below n

def suborder : Lift.OrderRel ↪r Lift.Before raw where
  toFun := fromSeed
  inj' := by
    intro a b eq
    have no : ¬ Lift.OrderRel a b := fun r =>
      (Lift.reflects.mpr r).ne (congrArg Subtype.val eq)
    have rev : ¬ Lift.OrderRel b a := fun r =>
      (Lift.reflects.mpr r).ne (congrArg Subtype.val eq.symm)
    exact (inferInstance : IsWellOrder _ Lift.OrderRel).trichotomous a b no rev
  map_rel_iff' := Lift.reflects

abbrev Selected := Set.range fromSeed
abbrev Earlier (x y : Selected) := Lift.Before raw x.val y.val

noncomputable def selectedIso : Lift.OrderRel ≃r Earlier where
  toEquiv := Equiv.ofInjective fromSeed suborder.injective
  map_rel_iff' := Lift.reflects

instance : IsWellOrder Selected Earlier where
  wf := by
    apply Subrelation.wf (r := InvImage Lift.OrderRel selectedIso.symm) _
      (InvImage.wf _ (inferInstance : IsWellOrder _ Lift.OrderRel).wf)
    intro x y h
    exact selectedIso.symm.map_rel_iff.mpr h
  trichotomous x y h k := Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt k) (le_of_not_gt h)))

theorem segment : Ordinal.type Earlier = Ordinal.epsilon 0 + Ordinal.omega0 :=
  (Ordinal.type_eq.mpr ⟨selectedIso.symm⟩).trans Lift.segment_type

end Googology.Y.One
