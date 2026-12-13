import GoogologyProofs.Z2.RadixCases

namespace Googology.Z2.Radix
open Formula Extend Induct Fragment
variable {n : Nat}
variable {p : Formula} (a : arithmetic 2 p)
theorem keys_at : Proof n (least keys.code) :=
  Product.product_at Natural.presentation.arith Natural.presentation.arith
    NatOrder.least_nat NatOrder.least_nat

include a

theorem safe_body {i x : Term} (hi : Term.scopedAt 3 i) (hx : Term.scopedAt 3 x) :
    firstOrder (safe p i x) := by
  have h := Formula.open_arithmetic (far_arith a (y := v 0) (scoped_shift hi) (by decide : 0 < 4)
    (scoped_shift hx))
  exact ⟨⟨h,⟨trivial,trivial⟩⟩,⟨trivial,trivial⟩⟩

theorem cell_body : firstOrder (cell p (v 1) (v 0)) := by
  exact ⟨Formula.open_arithmetic (key_arith (n := 3) (i := v 2) (x := v 0) (d := v 1) (by decide : 2 < 3)
    (by decide : 0 < 3) (by decide : 1 < 3)),
    safe_body a (i := v 2) (x := v 0) (by decide : 2 < 3) (by decide : 0 < 3)⟩

theorem level_body : firstOrder (level p (v 0)) :=
  safe_body a (i := v 1) (x := v 0) (by decide : 1 < 3) (by decide : 0 < 3)

theorem cells :
    Ctx n [lower p (v 0),guardF p,progressive (code p)] (all (cell p (v 1) (v 0))) := by
  apply Ctx.mp (.known (along keys.arith keys_at _ (cell_body a)))
  apply Ctx.gen
  apply Ctx.discharge
  have eq : prevF keys.code (cell p (v 1) (v 0)) = smallerKeys p (v 1) (v 0) := by
    unfold prevF smallerKeys
    rw [show (v 0).shift = v 1 from rfl,pair_id keys.arith,cell_sub a];rfl
  rw [eq]
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  simp only [List.map_cons,List.map_nil,Formula.shift,smallerKeys_sub a,lower_sub a,
    guardF_sub a,prog_sub a,Term.sub,v]
  exact step a (i := v 2) (d := v 1) (x := v 0) (.hyp (by simp))
    (.hyp (by simp)) (.hyp (by simp)) (.hyp (by simp))
    (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self)

theorem level_step_at :
    Ctx n [guardF p,progressive (code p)] (stepF p (level p (v 0))) := by
  apply Ctx.gen
  apply Ctx.discharge
  have eq : prevF p (level p (v 0)) = lower p (v 0) := by
    unfold prevF lower
    rw [show (v 0).shift = v 1 from rfl,pair_id a,level_sub a];rfl
  simp only [List.map_cons,List.map_nil,Formula.shift,guardF_sub a,prog_sub a,eq]
  apply Ctx.mp (Ctx.discharge (p := all (cell p (v 1) (v 0))) ?_) (cells a)
  apply Ctx.gen
  let B := all (cell p (v 1) (v 0))
  let Δ := [B.shift,(lower p (v 0)).shift,guardF p,progressive (code p)]
  simp only [List.map_cons,List.map_nil,show (guardF p).shift = guardF p from guardF_sub a _,
    show (progressive (code p)).shift = progressive (code p) from prog_sub a _]
  have g : Ctx n Δ (guardF p) := .hyp (by simp [Δ])
  have k : Ctx n Δ (someN (key (v 2) (v 1) (v 0))) :=
    ((Ctx.left (Ctx.right g)).specialize (v 1)).specialize (v 0)
  apply Ctx.useN k
  let Γ := key (v 2) (v 1) (v 0) :: Δ.map Formula.shift
  have f : Ctx n Γ B.shift.shift := .hyp (by simp [Γ,Δ])
  have u : Ctx n Γ (cell p (v 2) (v 0)) := by
    have r := f.specialize (v 0)
    simp only [inst,cell_sub a] at r
    exact r
  rw [Formula.shift,safe_sub a]
  exact use_cell a u (.hyp List.mem_cons_self)

theorem levels (d : Proof n (least p)) :
    Ctx n [guardF p,progressive (code p)] (all (level p (v 0))) :=
  .mp (.known (along a d _ (level_body a))) (level_step_at a)

theorem guarded (d : Proof n (least p)) :
    Ctx n [guardF p,progressive (code p)] (all excluded) := by
  let B := all (level p (v 0))
  apply Ctx.mp (Ctx.discharge (p := B) ?_) (levels a d)
  apply Ctx.gen
  let Δ := [B.shift,(guardF p).shift,(progressive (code p)).shift]
  have g : Ctx n Δ (guardF p).shift := .hyp (by simp [Δ])
  rw [Formula.shift,guardF_sub a] at g
  have u : Ctx n Δ (someN (ceilingF p (v 0) (v 1))) := by
    have t := (Ctx.left g).specialize (v 0)
    simp only [inst,someN,neg,sub,ceilingF_sub a] at t
    exact t
  apply Ctx.useN u
  let Γ := ceilingF p (v 0) (v 1) :: Δ.map Formula.shift
  have h : Ctx n Γ B.shift.shift := .hyp (by simp [Γ,Δ])
  have l : Ctx n Γ (level p (v 0)) := by
    have t := h.specialize (v 0)
    simp only [inst,level_sub a] at t
    exact t
  apply Ctx.mp (use_level_at a l (v 1))
  apply Ctx.gen
  apply Ctx.discharge
  let ctx := far p (v 1) (v 0) (v 2) :: Γ.map Formula.shift
  have c : Ctx n ctx (ceilingF p (v 0) (v 1)).shift := .hyp (by simp [ctx,Γ])
  exact Ctx.absurd (.mp (Ctx.openAll c) (.hyp List.mem_cons_self))

theorem power_at (d : Proof n (least p)) : Proof n (least (code p)) := by
  apply Proof.setGen
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.byCases (f := guardF p)
  · exact guarded a d
  · apply Ctx.gen
    have g : Ctx n [(neg (guardF p)).shift,(progressive (code p)).shift]
        (progressive (code p)).shift := .hyp (by simp)
    conv at g => rhs; rw [Formula.shift,prog_sub a]
    apply Ctx.mp (prog_at a g (v 0))
    apply Ctx.gen
    apply Ctx.discharge
    let E := both (guardF p) (raw p (v 0) (v 1))
    have e : Ctx n [E,(neg (guardF p)).shift.shift,(progressive (code p)).shift.shift] E :=
      .hyp List.mem_cons_self
    have n : Ctx n [E,(neg (guardF p)).shift.shift,(progressive (code p)).shift.shift]
        (neg (guardF p)).shift.shift := .hyp (by simp)
    conv at n => rhs; simp only [Formula.shift,neg,sub,guardF_sub a]
    exact Ctx.absurd (.mp n (Ctx.left e))

omit a in
theorem forget_ctx {Γ : List Formula} {f : Formula} (h : Ctx n Γ f) : From Γ f := by
  induction h with
  | known d => exact .known d.forget
  | hyp m => exact .hyp m
  | mp _ _ l r => exact .mp l r

theorem level_step : From [guardF p,progressive (code p)] (stepF p (level p (v 0))) :=
  forget_ctx (level_step_at (n := 0) a)

theorem least_power (d : Proves (least p)) : Proves (least (code p)) := by
  obtain ⟨i,h⟩ := exhaust d
  exact (power_at a h).forget

end Googology.Z2.Radix
