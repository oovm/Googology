import GoogologyProofs.Z2.RadixCases

namespace Googology.Z2.Radix
open Formula Extend Induct
variable {p : Formula} (a : arithmetic 2 p)
include a

theorem cells :
    From [lower p (v 0),guardF p,progressive (code p)] (all (cell p (v 1) (v 0))) := by
  apply From.mp (.known (derive keys.arith keys.proof _))
  apply From.gen
  apply From.discharge
  have eq : prevF keys.code (cell p (v 1) (v 0)) = smallerKeys p (v 1) (v 0) := by
    unfold prevF smallerKeys
    rw [show (v 0).shift = v 1 from rfl,pair_id keys.arith,cell_sub a];rfl
  rw [eq]
  apply From.gen
  apply From.discharge
  apply From.discharge
  simp only [List.map_cons,List.map_nil,Formula.shift,smallerKeys_sub a,lower_sub a,
    guardF_sub a,prog_sub a,Term.sub,v]
  exact step a (i := v 2) (d := v 1) (x := v 0) (.hyp (by simp))
    (.hyp (by simp)) (.hyp (by simp)) (.hyp (by simp))
    (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self)

theorem level_step :
    From [guardF p,progressive (code p)] (stepF p (level p (v 0))) := by
  apply From.gen
  apply From.discharge
  have eq : prevF p (level p (v 0)) = lower p (v 0) := by
    unfold prevF lower
    rw [show (v 0).shift = v 1 from rfl,pair_id a,level_sub a];rfl
  simp only [List.map_cons,List.map_nil,Formula.shift,guardF_sub a,prog_sub a,eq]
  apply From.mp (From.discharge (p := all (cell p (v 1) (v 0))) ?_) (cells a)
  apply From.gen
  let B := all (cell p (v 1) (v 0))
  let Δ := [B.shift,(lower p (v 0)).shift,guardF p,progressive (code p)]
  simp only [List.map_cons,List.map_nil,show (guardF p).shift = guardF p from guardF_sub a _,
    show (progressive (code p)).shift = progressive (code p) from prog_sub a _]
  have g : From Δ (guardF p) := .hyp (by simp [Δ])
  have k : From Δ (someN (key (v 2) (v 1) (v 0))) :=
    ((From.left (From.right g)).specialize (v 1)).specialize (v 0)
  apply From.useN k
  let Γ := key (v 2) (v 1) (v 0) :: Δ.map Formula.shift
  have f : From Γ B.shift.shift := .hyp (by simp [Γ,Δ])
  have u : From Γ (cell p (v 2) (v 0)) := by
    have r := f.specialize (v 0)
    simp only [inst,cell_sub a] at r
    exact r
  rw [Formula.shift,safe_sub a]
  exact use_cell a u (.hyp List.mem_cons_self)

theorem levels (d : Proves (least p)) :
    From [guardF p,progressive (code p)] (all (level p (v 0))) :=
  .mp (.known (derive a d _)) (level_step a)

theorem guarded (d : Proves (least p)) :
    From [guardF p,progressive (code p)] (all excluded) := by
  let B := all (level p (v 0))
  apply From.mp (From.discharge (p := B) ?_) (levels a d)
  apply From.gen
  let Δ := [B.shift,(guardF p).shift,(progressive (code p)).shift]
  have g : From Δ (guardF p).shift := .hyp (by simp [Δ])
  rw [Formula.shift,guardF_sub a] at g
  have u : From Δ (someN (ceilingF p (v 0) (v 1))) := by
    have t := (From.left g).specialize (v 0)
    simp only [inst,someN,neg,sub,ceilingF_sub a] at t
    exact t
  apply From.useN u
  let Γ := ceilingF p (v 0) (v 1) :: Δ.map Formula.shift
  have h : From Γ B.shift.shift := .hyp (by simp [Γ,Δ])
  have l : From Γ (level p (v 0)) := by
    have t := h.specialize (v 0)
    simp only [inst,level_sub a] at t
    exact t
  apply From.mp (use_level a l (v 1))
  apply From.gen
  apply From.discharge
  let ctx := far p (v 1) (v 0) (v 2) :: Γ.map Formula.shift
  have c : From ctx (ceilingF p (v 0) (v 1)).shift := .hyp (by simp [ctx,Γ])
  exact From.absurd (.mp (From.openAll c) (.hyp List.mem_cons_self))

theorem least_power (d : Proves (least p)) : Proves (least (code p)) := by
  apply Proves.setGen
  apply From.close
  apply From.discharge
  apply From.byCases (f := guardF p)
  · exact guarded a d
  · apply From.gen
    have g : From [(neg (guardF p)).shift,(progressive (code p)).shift]
        (progressive (code p)).shift := .hyp (by simp)
    conv at g => rhs; rw [Formula.shift,prog_sub a]
    apply From.mp (prog_at a g (v 0))
    apply From.gen
    apply From.discharge
    let E := both (guardF p) (raw p (v 0) (v 1))
    have e : From [E,(neg (guardF p)).shift.shift,(progressive (code p)).shift.shift] E :=
      .hyp List.mem_cons_self
    have n : From [E,(neg (guardF p)).shift.shift,(progressive (code p)).shift.shift]
        (neg (guardF p)).shift.shift := .hyp (by simp)
    conv at n => rhs; simp only [Formula.shift,neg,sub,guardF_sub a]
    exact From.absurd (.mp n (From.left e))

end Googology.Z2.Radix
