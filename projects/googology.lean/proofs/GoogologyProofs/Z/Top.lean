import GoogologyProofs.Z.Substitute

namespace Googology.Z.First
open Z2 Formula Extend Induct

variable {p : Formula} (a : arithmetic 2 p)
include a

theorem relation_from_test {Γ : List Formula} {y x b : Term}
    (h : Ctx Γ (test p y (.succ x))) (e : Ctx Γ (eq y (.succ b))) :
    Ctx Γ (pair p b x) := by
  have one := h.specialize x
  change Ctx Γ (imp (eq ((Term.succ x).shift.sub (push x Term.var)) (.succ x))
    (all (imp (eq (y.shift.shift.sub (Term.up (push x Term.var))) (.succ (v 0)))
      (p.sub (Term.up (push x Term.var)))))) at one
  rw [Term.cancel,Term.shift_sub,Term.cancel] at one
  have two := (Ctx.mp one (.known (.refl _))).specialize b
  simp only [inst,sub,Term.cancel,Formula.sub_sub] at two
  have comp : p.sub (fun i => (Term.up (push x Term.var) i).sub (push b Term.var)) = pair p b x := by
    apply Formula.sub_agree a
    intro i l
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rfl
    · exact Term.cancel x b
  rw [comp] at two
  exact .mp two e


theorem with_top (d : TI p) : TI (Extend.code p) := by
  let G := progressive (Extend.code p)
  let F := neg (mem (.succ (v 0)) 0)
  have fixed : G.shift = G := by
    simp only [G,progressive,smaller,Formula.shift,excluded,neg,sub,Extend.code,edge_sub a]
    rfl
  have at_x {Γ : List Formula} (h : Ctx Γ G) (x : Term) :
      Ctx Γ (imp (all (imp (edge p (v 0) x.shift) excluded)) (neg (mem x 0))) := by
    have t := h.specialize x
    simp only [inst,smaller,sub,Extend.code,edge_sub a] at t
    exact t
  have copies : Ctx [G] (all F) := by
    apply Ctx.mp (.known (instantiate a d (mem (.succ (v 0)) 0)))
    apply Ctx.gen
    apply Ctx.discharge
    change Ctx [prevF p F,G.shift] F
    rw [fixed]
    apply Ctx.mp (at_x (.hyp (by simp)) (.succ (v 0)))
    apply Ctx.gen
    apply Ctx.discharge
    let E := edge p (v 0) (.succ (v 1))
    let Δ := [E,(prevF p F).shift,G.shift]
    have e : Ctx Δ E := .hyp List.mem_cons_self
    apply Ctx.discharge
    apply Ctx.mp (Ctx.left e).add
    apply Ctx.gen
    apply Ctx.discharge
    let Γ := eq (v 1) (.succ (v 0)) :: mem (v 1) 0 :: Δ.map Formula.shift
    have t : Ctx Γ E.shift := .hyp (by simp [Γ,Δ])
    rw [show E.shift = edge p (v 1) (.succ (v 2)) from edge_sub a _ _ _] at t
    have u : Ctx Γ (eq (v 1) (.succ (v 0))) := .hyp List.mem_cons_self
    have l := relation_from_test a (Ctx.right t) u
    have r : Ctx Γ (prevF p F).shift.shift := .hyp (by simp [Γ,Δ])
    have eqn : prevF p F = all (imp (pair p (v 0) (v 1)) F) := by rw [pair_id a];rfl
    rw [eqn] at r
    have q := r.specialize (v 0)
    simp only [inst,sub,pair_sub a] at q
    exact .mp (.mp q l) (Ctx.move u (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.mp (Ctx.discharge (p := all F) ?_) copies
  apply Ctx.gen
  change Ctx [all F,G.shift] excluded
  rw [fixed]
  apply Ctx.mp (at_x (.hyp (by simp)) (v 0))
  apply Ctx.gen
  apply Ctx.discharge
  let E := edge p (v 0) (v 1)
  have e : Ctx [E,all F,G.shift] E := .hyp List.mem_cons_self
  apply Ctx.discharge
  apply Ctx.mp (Ctx.left e).add
  apply Ctx.gen
  apply Ctx.discharge
  let Γ := [eq (v 1) (.succ (v 0)),mem (v 1) 0,E.shift,all F,G.shift.shift]
  have no : Ctx Γ (all F) := .hyp (by simp [Γ])
  exact .mp (no.specialize (v 0)) (Ctx.move (.hyp List.mem_cons_self) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))

end Googology.Z.First
