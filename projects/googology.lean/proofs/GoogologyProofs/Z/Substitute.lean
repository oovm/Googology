import GoogologyProofs.Z.First

namespace Googology.Z.First
open Z2 Formula Extend Induct

/-- Slot zero of b is the argument; τ supplies the external parameters.
    A number binder shifts the parameters separately from the bound term. -/
abbrev liftArgs (τ : Nat → Term) := fun i => (τ i).shift

def fill (b : Formula) (τ : Nat → Term) : Formula → Formula
  | .bot => .bot
  | .eq x y => .eq x y
  | .lt x y => .lt x y
  | .mem x 0 => b.sub (push x τ)
  | .mem x (i+1) => .mem x (i+1)
  | .imp p q => .imp (fill b τ p) (fill b τ q)
  | .all p => .all (fill b (liftArgs τ) p)
  | .sets _ => .bot

theorem fill_sub (b : Formula) (τ σ : Nat → Term) (p : Formula) :
    (fill b τ p).sub σ = fill b (fun i => (τ i).sub σ) (p.sub σ) := by
  induction p generalizing σ τ with
  | mem x i =>
    cases i with
    | zero =>
      simp only [fill,sub,sub_sub]
      congr 1
      funext j; cases j <;> rfl
    | succ => rfl
  | all p ih => simp only [fill,sub,ih,liftArgs,Term.shift_sub]
  | _ => simp_all [fill,sub]

theorem fill_arith {n p} (a : arithmetic n p) (b τ) : fill b τ p = p := by
  induction p generalizing n τ with
  | sets | mem => cases a
  | imp _ _ ih jh => rw [fill,ih a.1,jh a.2]
  | all _ ih => rw [fill,ih (n := n+1) a]
  | _ => rfl

theorem fill_inst (b τ p t) :
    fill b τ (Formula.inst p t) = (fill b (liftArgs τ) p).inst t := by
  simp only [inst,fill_sub,liftArgs,Term.cancel]

theorem fill_shift (b τ p) :
    fill b (liftArgs τ) (Formula.shift p) = (fill b τ p).shift := by
  simp only [Formula.shift,fill_sub]; rfl

theorem fill_succ (b τ p) :
    let σ := push (.succ (v 0)) (fun i => v (i+1))
    fill b (liftArgs τ) (Formula.sub σ p) = (fill b (liftArgs τ) p).sub σ := by
  intro σ
  rw [fill_sub]
  have e (i) : (liftArgs τ i).sub σ = liftArgs τ i := by
    change (τ i).shift.sub σ = (τ i).shift
    rw [Term.shift,Term.sub_sub]
    rfl
  simp only [e]

/-- The Hilbert rules are closed under substituting a definable class.
    In particular neither generalization nor induction binds a parameter. -/
theorem Proof.fill_pred {p} (d : Proof p) (b : Formula) (τ : Nat → Term) :
    Proof (fill b τ p) := by
  induction d generalizing τ with
  | k => exact .k _ _
  | s => exact .s _ _ _
  | dne => exact .dne _
  | mp _ _ l r => exact .mp (l τ) (r τ)
  | gen _ ih => exact .gen (ih (liftArgs τ))
  | spec p t =>
    rw [fill,fill,fill_inst]
    exact .spec _ _
  | dist p q =>
    simp only [fill]
    rw [fill_shift b τ p]
    exact .dist _ _
  | refl => exact .refl _
  | replace p x y =>
    simp only [fill,fill_inst]
    exact .replace (fill b (liftArgs τ) p) x y
  | nonzero => exact .nonzero _
  | injective => exact .injective _ _
  | addZero => exact .addZero _
  | addSucc => exact .addSucc _ _
  | mulZero => exact .mulZero _
  | mulSucc => exact .mulSucc _ _
  | ltZero => exact .ltZero _
  | ltSucc => exact .ltSucc _ _
  | induction p =>
    simp only [inductionF,fill,fill_inst]
    rw [fill_succ b τ p]
    exact .induction (fill b (liftArgs τ) p)

theorem instantiate {p} (a : arithmetic 2 p) (h : TI p) (b : Formula) :
    Proof (imp (stepF p (neg b)) (all (neg b))) := by
  have d := h.fill_pred b Term.var
  have e : push (v 0) (liftArgs Term.var) = Term.var := by funext i; cases i <;> rfl
  have f : push (v 0) (liftArgs (liftArgs Term.var)) = Term.up (fun i => v (i+1)) := by
    funext i; cases i <;> rfl
  simp only [Arithmetic.inductionOn,progressive,smaller,excluded,neg,fill,fill_arith a] at d
  change Proof (imp (all (imp (all (imp p (neg (b.sub (push (v 0)
    (liftArgs (liftArgs Term.var))))))) (neg (b.sub (push (v 0) (liftArgs Term.var))))))
    (all (neg (b.sub (push (v 0) (liftArgs Term.var)))))) at d
  rw [e,f,sub_id] at d
  exact d

theorem along {p} (a : arithmetic 2 p) (h : TI p) (b : Formula) :
    Proof (imp (stepF p b) (all b)) := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.mp (Ctx.discharge (p := all (neg (neg b))) ?_)
  swap
  ·
    apply Ctx.gen
    exact .mp (.known (.dne b)) (Ctx.openAll (.hyp List.mem_cons_self))
  apply Ctx.mp (.known (instantiate a h (neg b)))
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := [prevF p (neg (neg b)),(stepF p b).shift]
  have u : Ctx Δ (stepF p b).shift := .hyp (by simp [Δ])
  have step : Ctx Δ (imp (prevF p b) b) := Ctx.openAll u
  have prev : Ctx Δ (prevF p b) := by
    apply Ctx.gen
    apply Ctx.discharge
    have v : Ctx (p :: Δ.map Formula.shift) (prevF p (neg (neg b))).shift :=
      .hyp (by simp [Δ])
    apply Ctx.mp (.known (.dne _))
    exact .mp (Ctx.openAll v) (.hyp List.mem_cons_self)
  apply Ctx.discharge
  exact .mp (.hyp List.mem_cons_self) (Ctx.mp step prev).add

theorem Ctx.giveN {Γ : List Formula} {p : Formula} (x : Term)
    (h : Ctx Γ (p.inst x)) : Ctx Γ (someN p) := by
  apply Ctx.discharge
  have u : Ctx (all (neg p) :: Γ) (all (neg p)) := .hyp List.mem_cons_self
  exact .mp (u.specialize x) h.add

/-- Extract an actual minimum for a definable class of numbers.
    Free number and set parameters are retained in the derivation. -/
theorem Ctx.minimum {Γ : List Formula} {p : Formula} (a : arithmetic 2 p)
    (w : TI p) (b : Formula) (h : Ctx Γ (someN b)) :
    Ctx Γ (someN (both b (prevF p (neg b)))) := by
  apply Ctx.discharge
  let g := all (neg (both b (prevF p (neg b))))
  apply Ctx.mp h.add
  apply Ctx.mp (.known (instantiate a w b))
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  let Δ := b :: prevF p (neg b) :: g.shift :: Γ.map Formula.shift
  have no : Ctx Δ g.shift := .hyp (by simp [Δ])
  exact .mp (Ctx.openAll no) (.join (.hyp List.mem_cons_self) (.hyp (by simp)))

end Googology.Z.First
