import GoogologyProofs.Z.PrefixStep

namespace Googology.Z.Table
open Z2 Formula Extend Induct First

variable {u d w : Formula} (a : arithmetic 2 u) (b : arithmetic 2 d) (c : arithmetic 2 w)
  {Γ : List Formula} {k x : Term}

include a b c in
theorem stable_laws (σ : Nat → Term) : (laws u d w).sub σ = laws u d w :=
  Formula.fixed (laws_arith (n := 0) a b c) (fun _ l => (Nat.not_lt_zero _ l).elim)

include b in
theorem use_total (g : Ctx Γ (totalF d)) (k x : Term) :
    Ctx Γ (someN (readF d k.shift x.shift (v 0))) := by
  have h := (g.specialize k).specialize x
  simp only [inst,someN,neg,sub,read_sub b] at h
  change Ctx Γ (someN (readF d
    (k.shift.shift.sub (Term.up (push x Term.var))) x.shift (v 0))) at h
  rwa [Term.shift_sub,Term.cancel] at h

include a b in
theorem has_digit (g : Ctx Γ (totalF d)) (l : Ctx Γ (found u k)) :
    Ctx Γ (someN (candidate u d k.shift (v 0))) := by
  apply Ctx.mp (Ctx.discharge (p := totalF d) ?_) g
  apply Ctx.useN l.add
  let Δ := low u k.shift (v 0) :: (totalF d).shift :: Γ.map Formula.shift
  have f : Ctx Δ (totalF d).shift := .hyp (by simp [Δ])
  have ar : arithmetic 0 (totalF d) := by
    simp only [totalF,someN,neg,arithmetic,and_true]
    apply read_arith b <;> simp [Term.scopedAt]
  rw [Formula.shift,Formula.fixed ar (fun _ h => (Nat.not_lt_zero _ h).elim)] at f
  apply Ctx.useN (use_total b f k.shift (v 0))
  let E := readF d k.shift.shift (v 1) (v 0) :: Δ.map Formula.shift
  have e : Ctx E (low u k.shift (v 0)).shift := .hyp (by simp [E,Δ])
  rw [Formula.shift,low_sub a] at e
  simp only [Formula.shift,someN,neg,sub,candidate_sub a b,Term.shift_sub]
  apply Ctx.giveN (v 0)
  simp only [inst,candidate_sub a b,Term.cancel]
  exact make_candidate a b e (.hyp List.mem_cons_self)

include a b c in
theorem advance (g : Ctx Γ (laws u d w)) (l : Ctx Γ (found u k)) :
    Ctx Γ (found u (.succ k)) := by
  have ex := has_digit a b (Ctx.left g) l
  have min := Ctx.minimum digits.arith (First.with_top Natural.presentation.arith First.Number.natural_ti) _ ex
  have eq : prevF digits.code (neg (candidate u d k.shift (v 0))) =
      smallest u d k.shift (v 0) := by
    unfold prevF smallest
    rw [show (v 0).shift = v 1 from rfl,pair_id digits.arith]
    simp only [neg,sub,candidate_sub a b,Term.shift_sub];rfl
  rw [eq] at min
  apply Ctx.mp (Ctx.discharge (p := laws u d w) ?_) g
  apply Ctx.useN min.add
  let W := both (candidate u d k.shift (v 0)) (smallest u d k.shift (v 0))
  let Δ := W :: (laws u d w).shift :: Γ.map Formula.shift
  have f : Ctx Δ W := .hyp List.mem_cons_self
  apply Ctx.useN (Ctx.left f)
  let E := both (low u k.shift.shift (v 0)) (readF d k.shift.shift (v 0) (v 1)) ::
    Δ.map Formula.shift
  have h : Ctx E (both (low u k.shift.shift (v 0)) (readF d k.shift.shift (v 0) (v 1))) :=
    .hyp List.mem_cons_self
  have j : Ctx E W.shift := .hyp (by simp [E,Δ])
  have m : Ctx E (smallest u d k.shift (v 0)).shift := Ctx.right j
  have r : Ctx E (laws u d w).shift.shift := .hyp (by simp [E,Δ])
  simp only [Formula.shift,stable_laws a b c] at r
  rw [Formula.shift,smallest_sub a b] at m
  have z := extend_low a b c r (Ctx.left h) (Ctx.right h) m
  simp only [Formula.shift,found_sub a,Term.sub]
  apply Ctx.giveN (v 0)
  simp only [inst,low_sub a,Term.cancel]
  exact z

include a in
theorem start (g : Ctx Γ (laws u d w)) (m : Ctx Γ (mem x 0)) :
    Ctx Γ (found u .zero) := by
  apply Ctx.giveN x
  simp only [inst,low_sub a,Term.cancel]
  apply Ctx.join m
  have h := (Ctx.left (Ctx.right (Ctx.right g))).specialize x
  simp only [inst,sub,neg,wins,read_sub a] at h
  apply Ctx.mp (Ctx.discharge (p := all (neg (readF u .zero x.shift (v 0)))) ?_) h
  apply Ctx.gen
  apply Ctx.discharge
  exact Ctx.openAll (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))

include a b c in
theorem all_lengths (g : Ctx Γ (laws u d w)) (m : Ctx Γ (mem x 0)) :
    Ctx Γ (all (found u (v 0))) := by
  apply Ctx.mp (Ctx.mp (.known (.induction (found u (v 0)))) ?_)
  · apply Ctx.mp (Ctx.discharge (p := laws u d w) ?_) g
    apply Ctx.gen
    apply Ctx.discharge
    have f : Ctx (found u (v 0) :: (laws u d w).shift :: Γ.map Formula.shift)
        (laws u d w).shift := .hyp (by simp)
    conv at f => rhs; rw [Formula.shift,stable_laws a b c]
    rw [found_sub a]
    exact advance a b c f (.hyp List.mem_cons_self)
  · rw [inst,found_sub a]
    exact start a g m

end Googology.Z.Table
