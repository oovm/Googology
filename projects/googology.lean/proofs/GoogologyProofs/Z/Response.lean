import GoogologyProofs.Z.Reply

namespace Googology.Z.Table.Chart
open Z2 Formula Extend Induct First
variable {p : Formula} (C : Chart p) {Γ : List Formula} {k x : Term}

def first (k x : Term) :=
  all (imp (lt (v 0) x.shift) (neg (low C.u k.shift (v 0))))

theorem first_sub (k x : Term) (σ : Nat → Term) :
    (C.first k x).sub σ = C.first (k.sub σ) (x.sub σ) := by
  simp only [first,neg,sub,low_sub C.a,Term.shift_sub];rfl

theorem min_table (g : Ctx Γ (progressive C.code)) (m : Ctx Γ (mem x 0)) (k : Term) :
    Ctx Γ (someN (both (low C.u k.shift (v 0)) (C.first k.shift (v 0)))) := by
  have f := (all_lengths C.a C.b C.c (C.law_of_member g m) m).specialize k
  rw [inst,found_sub C.a] at f
  have t := Ctx.minimum Natural.presentation.arith First.Number.natural_ti
    (low C.u k.shift (v 0)) f
  have eq : prevF Natural.presentation.code (neg (low C.u k.shift (v 0))) = C.first k.shift (v 0) := by
    simp only [prevF,first,neg,sub,low_sub C.a,Term.shift_sub];rfl
  rwa [eq] at t

theorem not_short (g : Ctx Γ (progressive C.code)) (l : Ctx Γ (low C.u k x))
    (f : Ctx Γ (C.first k x)) : Ctx Γ (neg (C.shortF k x)) := by
  have t := g.specialize x
  rw [← prev_zero C.arith] at t
  simp only [inst,sub,prev_sub C.arith] at t
  apply Ctx.discharge
  apply Ctx.mp (Ctx.mp t.add ?_) (Ctx.left l).add
  apply Ctx.mp (Ctx.discharge (p := low C.u k x) ?_) l.add
  apply Ctx.mp (Ctx.discharge (p := C.first k x) ?_) f.add.add
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  let Δ := mem (v 0) 0 :: pair C.code (v 0) x.shift :: (C.first k x).shift ::
    (low C.u k x).shift :: (C.shortF k x).shift :: Γ.map Formula.shift
  have e : Ctx Δ (pair C.code (v 0) x.shift) := .hyp (by simp [Δ])
  have r : Ctx Δ (pair C.raw (v 0) x.shift) := Ctx.right e
  have h : Ctx Δ (low C.u k x).shift := .hyp (by simp [Δ])
  have s : Ctx Δ (C.shortF k x).shift := .hyp (by simp [Δ])
  have v0 : Ctx Δ (C.first k x).shift := .hyp (by simp [Δ])
  have u : Ctx Δ (mem (v 0) 0) := .hyp List.mem_cons_self
  conv at h => rhs; rw [Formula.shift,low_sub C.a]
  have a := Ctx.mp (Ctx.mp (Ctx.openAll s) r) (no_win C.a h u)
  exact .mp (.mp (Ctx.openAll v0) (Ctx.right a)) (inherit_low h u (Ctx.left a))

theorem play (r : Nat) (g : Ctx Γ (progressive C.code)) (l : Ctx Γ (low C.u k x)) :
    Ctx Γ (C.game r k x) := by
  induction r generalizing Γ k x with
  | zero => exact .known (Ctx.ident _)
  | succ r ih =>
    rw [game]
    apply Ctx.mp (Ctx.discharge (p := progressive C.code) ?_) g
    apply Ctx.mp (Ctx.discharge (p := low C.u k x) ?_) l.add
    apply Ctx.gen
    let Δ := (low C.u k x).shift :: (progressive C.code).shift :: Γ.map Formula.shift
    have q : Ctx Δ (progressive C.code).shift := .hyp (by simp [Δ])
    have a : Ctx Δ (low C.u k x).shift := .hyp List.mem_cons_self
    conv at q => rhs; rw [Formula.shift,Access.prog_sub C.arith]
    conv at a => rhs; rw [Formula.shift,low_sub C.a]
    let j := Term.succ (.add k.shift (v 0))
    apply Ctx.useN (C.min_table q (Ctx.left a) j)
    let W := both (low C.u j.shift (v 0)) (C.first j.shift (v 0))
    let E := W :: Δ.map Formula.shift
    have w : Ctx E W := .hyp List.mem_cons_self
    have b : Ctx E (low C.u k x).shift.shift := .hyp (by simp [E,Δ])
    have u : Ctx E (progressive C.code).shift.shift := .hyp (by simp [E,Δ])
    conv at u => rhs; simp only [Formula.shift,Access.prog_sub C.arith]
    conv at b => rhs; simp only [Formula.shift,low_sub C.a]
    have ll := Ctx.left w
    have now := Ctx.join (no_win C.a b (Ctx.left ll))
      (Ctx.join (no_win C.a ll (Ctx.left b)) (C.not_short u ll (Ctx.right w)))
    have next := ih u ll
    change Ctx E (someN (both (C.reply k.shift.shift x.shift.shift j.shift (v 0))
      (C.game r j.shift (v 0)))).shift
    rw [Formula.shift]
    simp only [someN,both,neg,sub,C.reply_sub,C.game_sub,Term.shift_sub]
    apply Ctx.giveN (v 0)
    simp only [inst,sub,C.reply_sub,C.game_sub,Term.cancel]
    exact Ctx.join now next

end Googology.Z.Table.Chart
