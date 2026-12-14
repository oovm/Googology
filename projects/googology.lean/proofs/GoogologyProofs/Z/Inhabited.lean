import GoogologyProofs.Z.Prefixes

namespace Googology.Z.Table
open Z2 Formula Extend Induct First

def projection (u w : Formula) (z : Term) :=
  someN (someN (both (low u (.succ (v 1)) (v 0)) (readF w (v 1) (v 0) z.shift.shift)))

variable {u d w p q : Formula} (a : arithmetic 2 u) (b : arithmetic 2 d) (c : arithmetic 2 w)
  {Γ : List Formula} {k x y : Term}

include a c in
theorem projection_iff (e : rel u = Beats p) (g : rel w = Reads) (env S z) :
    holds env S (projection u w z) ↔ Image p (S 0) (z.eval env) := by
  simp only [projection,holds_someN,holds_both,low_iff a e,readF_iff c g,
    Radix.eval_shift,Term.eval,push,Image]

include a c in
theorem projection_sub (z : Term) (σ : Nat → Term) :
    (projection u w z).sub σ = projection u w (z.sub σ) := by
  simp only [projection,someN,both,neg,sub,low_sub a,read_sub c,Term.shift_sub];rfl

include a c in
theorem project (l : Ctx Γ (low u (.succ k) x)) (h : Ctx Γ (readF w k x y)) :
    Ctx Γ (projection u w y) := by
  apply Ctx.giveN k
  simp only [inst,someN,both,neg,sub,low_sub a,read_sub c,Term.shift_sub,Term.cancel]
  apply Ctx.giveN x
  change Ctx Γ ((both (low u (.succ k.shift) (v 0)) (readF w k.shift (v 0) y.shift)).inst x)
  simp only [inst,both,neg,sub,low_sub a,read_sub c,Term.cancel,Term.sub]
  exact Ctx.join l h

include a b c in
theorem has_image (g : Ctx Γ (laws u d w)) (m : Ctx Γ (mem x 0)) :
    Ctx Γ (someN (projection u w (v 0))) := by
  have h := (all_lengths a b c g m).specialize (.succ .zero)
  rw [inst,found_sub a] at h
  apply Ctx.mp (Ctx.discharge (p := laws u d w) ?_) g
  apply Ctx.useN h.add
  let Δ := low u (.succ .zero) (v 0) :: (laws u d w).shift :: Γ.map Formula.shift
  have law : Ctx Δ (laws u d w).shift := .hyp (by simp [Δ])
  conv at law => rhs; rw [Formula.shift,stable_laws a b c]
  apply Ctx.useN (use_total c (Ctx.left (Ctx.right law)) .zero (v 0))
  let E := readF w .zero (v 1) (v 0) :: Δ.map Formula.shift
  have j : Ctx E (low u (.succ .zero) (v 0)).shift := .hyp (by simp [E,Δ])
  rw [Formula.shift,low_sub a] at j
  simp only [Formula.shift,someN,neg,sub,projection_sub a c]
  apply Ctx.giveN (v 0)
  rw [inst,projection_sub a c]
  exact project a c (k := .zero) j (.hyp List.mem_cons_self)

include a b c in
theorem inhabited :
    Proof (inhabitedF (both (laws u d w) q) (projection u w (v 0))) := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.discharge
  apply Ctx.byCases (f := laws u d w)
  · apply Ctx.gen
    apply Ctx.discharge
    let E := both (laws u d w) q
    let N := all (neg (projection u w (v 0)))
    let Δ := [mem (v 0) 0,(laws u d w).shift,N.shift,(progressive E).shift]
    have law : Ctx Δ (laws u d w).shift := .hyp (by simp [Δ])
    conv at law => rhs; rw [Formula.shift,stable_laws a b c]
    have n : Ctx Δ N.shift := .hyp (by simp [Δ])
    conv at n => rhs; simp only [N,Formula.shift,sub,neg,projection_sub a c]
    exact .mp (has_image a b c law (x := v 0) (.hyp List.mem_cons_self)) n
  · apply Ctx.gen
    let E := both (laws u d w) q
    let N := all (neg (projection u w (v 0)))
    let Δ := [(neg (laws u d w)).shift,N.shift,(progressive E).shift]
    have h : Ctx Δ (progressive E).shift := .hyp (by simp [Δ])
    apply Ctx.mp (Ctx.openAll h)
    apply Ctx.gen
    apply Ctx.discharge
    have f : Ctx (E :: Δ.map Formula.shift) (neg (laws u d w)).shift.shift :=
      .hyp (by simp [Δ])
    conv at f => rhs; simp only [Formula.shift,neg,sub,stable_laws a b c]
    exact Ctx.absurd (.mp f (Ctx.left (.hyp (p := E) List.mem_cons_self)))

end Googology.Z.Table
