import GoogologyProofs.Z.PrefixLaw
import GoogologyProofs.Z.Top

namespace Googology.Z.Table
open Z2 Formula Extend Induct First

def candidate (u d : Formula) (k t : Term) :=
  someN (both (low u k.shift (v 0)) (readF d k.shift (v 0) t.shift))

def smallest (u d : Formula) (k t : Term) :=
  all (imp (pair digits.code (v 0) t.shift) (neg (candidate u d k.shift (v 0))))

def found (u : Formula) (k : Term) := someN (low u k.shift (v 0))

variable {u d w : Formula} (a : arithmetic 2 u) (b : arithmetic 2 d) (c : arithmetic 2 w)
  {Γ : List Formula} {k t x y : Term}

include a b in
theorem candidate_sub (k t : Term) (σ : Nat → Term) :
    (candidate u d k t).sub σ = candidate u d (k.sub σ) (t.sub σ) := by
  simp only [candidate,someN,both,neg,sub,low_sub a,read_sub b,Term.shift_sub];rfl

include a b in
theorem smallest_sub (k t : Term) (σ : Nat → Term) :
    (smallest u d k t).sub σ = smallest u d (k.sub σ) (t.sub σ) := by
  simp only [smallest,neg,sub,candidate_sub a b,pair_sub digits.arith,Term.shift_sub];rfl

include a in
theorem found_sub (k : Term) (σ : Nat → Term) :
    (found u k).sub σ = found u (k.sub σ) := by
  simp only [found,someN,neg,sub,low_sub a,Term.shift_sub];rfl

include a b in
theorem make_candidate (l : Ctx Γ (low u k x)) (r : Ctx Γ (readF d k x t)) :
    Ctx Γ (candidate u d k t) := by
  apply Ctx.giveN x
  simp only [inst,both,neg,sub,low_sub a,read_sub b,Term.cancel]
  exact Ctx.join l r

include a in
theorem no_win (l : Ctx Γ (low u k x)) (m : Ctx Γ (mem y 0)) :
    Ctx Γ (neg (wins u k y x)) := by
  have h := (Ctx.right l).specialize y
  simp only [inst,neg,sub,read_sub a,Term.cancel] at h
  exact .mp h m

theorem inherit_low (l : Ctx Γ (low u k x)) (m : Ctx Γ (mem y 0))
    (e : Ctx Γ (inheritF u k y x)) : Ctx Γ (low u k y) := by
  apply Ctx.join m
  apply Ctx.mp (Ctx.discharge (p := low u k x) ?_) l
  apply Ctx.mp (Ctx.discharge (p := inheritF u k y x) ?_) e.add
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  let Δ := wins u k.shift (v 0) y.shift :: mem (v 0) 0 :: (inheritF u k y x).shift ::
    (low u k x).shift :: Γ.map Formula.shift
  have g : Ctx Δ (inheritF u k y x).shift := .hyp (by simp [Δ])
  have j : Ctx Δ (low u k x).shift := .hyp (by simp [Δ])
  exact .mp (.mp (Ctx.openAll (Ctx.right j)) (.hyp (by simp)))
    (.mp (Ctx.openAll g) (.hyp List.mem_cons_self))

include a b in
theorem no_drop (l : Ctx Γ (low u k y)) (s : Ctx Γ (smallest u d k t))
    (h : Ctx Γ (dropF d k y t)) : Ctx Γ bot := by
  apply Ctx.mp (Ctx.discharge (p := low u k y) ?_) l
  apply Ctx.mp (Ctx.discharge (p := smallest u d k t) ?_) s.add
  apply Ctx.useN h.add.add
  let W := both (readF d k.shift y.shift (v 0)) (pair digits.code (v 0) t.shift)
  let Δ := W :: (smallest u d k t).shift :: (low u k y).shift :: Γ.map Formula.shift
  have e : Ctx Δ W := .hyp List.mem_cons_self
  have g : Ctx Δ (smallest u d k t).shift := .hyp (by simp [Δ])
  have j : Ctx Δ (low u k y).shift := .hyp (by simp [Δ])
  rw [Formula.shift,low_sub a] at j
  exact .mp (.mp (Ctx.openAll g) (Ctx.right e)) (make_candidate a b j (Ctx.left e))

include a b in
theorem use_split (g : Ctx Γ (laws u d w)) (k x t y : Term) :
    Ctx Γ (splitF u d k x t y) := by
  have l := Ctx.right (Ctx.right (Ctx.right g))
  have j := (((l.specialize k).specialize x).specialize t).specialize y
  simp only [inst,split_sub a b] at j
  change Ctx Γ (splitF u d
    (((k.shift.shift.shift.sub (Term.up (Term.up (push x Term.var)))).sub
      (Term.up (push t Term.var))).sub (push y Term.var))
    ((x.shift.shift.sub (Term.up (push t Term.var))).sub (push y Term.var))
    (t.shift.sub (push y Term.var)) y) at j
  simp only [Term.shift_sub,Term.cancel] at j
  exact j

include a b c in
theorem extend_low (g : Ctx Γ (laws u d w)) (l : Ctx Γ (low u k x))
    (r : Ctx Γ (readF d k x t)) (s : Ctx Γ (smallest u d k t)) :
    Ctx Γ (low u (.succ k) x) := by
  apply Ctx.join (Ctx.left l)
  apply Ctx.mp (Ctx.discharge (p := laws u d w) ?_) g
  apply Ctx.mp (Ctx.discharge (p := low u k x) ?_) l.add
  apply Ctx.mp (Ctx.discharge (p := readF d k x t) ?_) r.add.add
  apply Ctx.mp (Ctx.discharge (p := smallest u d k t) ?_) s.add.add.add
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  let Δ := wins u (.succ k.shift) (v 0) x.shift :: mem (v 0) 0 ::
    (smallest u d k t).shift :: (readF d k x t).shift :: (low u k x).shift ::
    (laws u d w).shift :: Γ.map Formula.shift
  have law : Ctx Δ (laws u d w).shift := .hyp (by simp [Δ])
  have cut : Ctx Δ (low u k x).shift := .hyp (by simp [Δ])
  have val : Ctx Δ (readF d k x t).shift := .hyp (by simp [Δ])
  have mn : Ctx Δ (smallest u d k t).shift := .hyp (by simp [Δ])
  have m : Ctx Δ (mem (v 0) 0) := .hyp (by simp [Δ])
  rw [Formula.shift,Formula.fixed (laws_arith (n := 0) a b c)
    (fun _ l => (Nat.not_lt_zero _ l).elim)] at law
  rw [Formula.shift,low_sub a] at cut
  rw [Formula.shift,read_sub b] at val
  rw [Formula.shift,smallest_sub a b] at mn
  have h := Ctx.mp (Ctx.mp (Ctx.mp (use_split a b law k.shift x.shift t.shift (v 0)) val)
    (.hyp List.mem_cons_self)) (no_win a cut m)
  exact no_drop a b (inherit_low cut m (Ctx.right h)) mn (Ctx.left h)

end Googology.Z.Table
