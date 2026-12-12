import GoogologyProofs.Z2.Extend

namespace Googology.Z2
open Formula

theorem Term.sub_sub (a : Term) (σ τ : Nat → Term) :
    (a.sub σ).sub τ = a.sub (fun i => (σ i).sub τ) := by
  induction a <;> simp_all [Term.sub]

theorem Formula.sub_sub (p : Formula) (σ τ : Nat → Term) :
    (p.sub σ).sub τ = p.sub (fun i => (σ i).sub τ) := by
  induction p generalizing σ τ with
  | all p ih =>
    have eq : (fun i => (Term.up σ i).sub (Term.up τ)) =
        Term.up (fun i => (σ i).sub τ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact Term.shift_sub _ _
    simp only [sub,ih,eq]
  | _ => simp_all [sub,Term.sub_sub]

theorem Term.sub_agree {t : Term} {k} (h : t.scopedAt k) {σ τ : Nat → Term}
    (e : ∀ i, i < k → σ i = τ i) : t.sub σ = t.sub τ := by
  induction t with
  | var i => exact e i h
  | zero => rfl
  | succ t ih => exact congrArg Term.succ (ih h)
  | add _ _ ih jh => exact congrArg₂ Term.add (ih h.1) (jh h.2)
  | mul _ _ ih jh => exact congrArg₂ Term.mul (ih h.1) (jh h.2)

theorem Formula.sub_agree {p : Formula} {k} (a : arithmetic k p) {σ τ : Nat → Term}
    (e : ∀ i, i < k → σ i = τ i) : p.sub σ = p.sub τ := by
  induction p generalizing k σ τ with
  | bot => rfl
  | eq _ _ | lt _ _ => simp only [sub,Term.sub_agree a.1 e,Term.sub_agree a.2 e]
  | mem _ _ | sets _ _ => exact False.elim a
  | imp _ _ ih jh => exact congrArg₂ imp (ih a.1 e) (jh a.2 e)
  | all _ ih =>
    apply congrArg Formula.all
    apply ih (k := k+1) a
    intro i l
    cases i with
    | zero => rfl
    | succ i => exact congrArg Term.shift (e i (by omega))

theorem Term.cancel (t u : Term) : t.shift.sub (push u Term.var) = t := by
  unfold Term.shift
  rw [Term.sub_sub]
  induction t with
  | var | zero => rfl
  | succ _ ih => exact congrArg Term.succ ih
  | add _ _ ih jh => exact congrArg₂ Term.add ih jh
  | mul _ _ ih jh => exact congrArg₂ Term.mul ih jh

namespace Extend
def pair (p : Formula) (y x : Term) := p.sub (push y (push x Term.var))
def no (i : Nat) (t : Term) := neg (mem t i)
def prev (p : Formula) (x : Term) := all (imp (pair p (v 0) x.shift) (no 0 (v 0)))
def rule (p : Formula) :=
  all (imp (all (imp (edge p (v 0) (v 1)) (no 1 (v 0)))) (no 1 (v 0)))
def link := all (iffF (mem (v 0) 0) (mem (.succ (v 0)) 1))
def linkBody := mem (.succ (v 0)) 0

variable {p : Formula} (a : arithmetic 2 p)
include a

theorem pair_sub (y x : Term) (σ : Nat → Term) :
    (pair p y x).sub σ = pair p (y.sub σ) (x.sub σ) := by
  unfold pair
  rw [Formula.sub_sub]
  apply Formula.sub_agree a
  intro i l
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

theorem pair_id : pair p (v 0) (v 1) = p := by
  apply Formula.fixed a
  intro i l
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

theorem prev_sub (x : Term) (σ : Nat → Term) :
    (prev p x).sub σ = prev p (x.sub σ) := by
  simp only [prev,sub,pair_sub a,Term.shift_sub]
  rfl

theorem prev_zero : prev p (v 0) = smaller p := by
  change all (imp (pair p (v 0) (v 1)) excluded) = _
  rw [pair_id a];rfl

theorem rule_shift : (rule p).shift = rule p := by
  simp only [rule,Formula.shift,sub,edge_sub a]
  rfl

theorem rule_set : (progressive (code p)).shiftSet = rule p := by
  simp only [Formula.shiftSet,progressive,smaller,rename,Formula.rename_arith (arith a)]
  rfl

theorem read_prev {Γ : List Formula} {x y : Term}
    (h : From Γ (prev p x)) (e : From Γ (pair p y x)) : From Γ (no 0 y) := by
  have use := h.specialize y
  simp only [inst,sub,pair_sub a,Term.cancel] at use
  exact .mp use e

theorem relation_from_test {Γ : List Formula} {y x b : Term}
    (h : From Γ (test p y (.succ x))) (e : From Γ (eq y (.succ b))) :
    From Γ (pair p b x) := by
  have one := h.specialize x
  change From Γ (imp (eq ((Term.succ x).shift.sub (push x Term.var)) (.succ x))
    (all (imp (eq (y.shift.shift.sub (Term.up (push x Term.var))) (.succ (v 0)))
      (p.sub (Term.up (push x Term.var)))))) at one
  rw [Term.cancel,Term.shift_sub,Term.cancel] at one
  have two := (From.mp one (.known (.refl _))).specialize b
  simp only [inst,sub,Term.cancel,Formula.sub_sub] at two
  have comp : p.sub (fun i => (Term.up (push x Term.var) i).sub (push b Term.var)) = pair p b x := by
    apply Formula.sub_agree a
    intro i l
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rfl
    · exact Term.cancel x b
  rw [comp] at two
  exact .mp two e

theorem predecessors :
    From [prev p (v 0),link,rule p]
      (all (imp (edge p (v 0) (.succ (v 1))) (no 1 (v 0)))) := by
  apply From.gen
  change From [(prev p (v 0)).shift,link,(rule p).shift] _
  rw [rule_shift a,show (prev p (v 0)).shift = prev p (v 1) from prev_sub a _ _]
  apply From.discharge
  let Γ := [edge p (v 0) (.succ (v 1)),prev p (v 1),link,rule p]
  have e : From Γ (edge p (v 0) (.succ (v 1))) := .hyp (by simp [Γ])
  apply From.discharge
  apply From.mp (From.left e).add
  apply From.gen
  change From [mem (v 1) 1,(edge p (v 0) (.succ (v 1))).shift,
    (prev p (v 1)).shift,link,(rule p).shift] (neg (eq (v 1) (.succ (v 0))))
  rw [rule_shift a,show (prev p (v 1)).shift = prev p (v 2) from prev_sub a _ _,
    show (edge p (v 0) (.succ (v 1))).shift = edge p (v 1) (.succ (v 2)) from edge_sub a _ _ _]
  apply From.discharge
  let Δ := [eq (v 1) (.succ (v 0)),mem (v 1) 1,edge p (v 1) (.succ (v 2)),prev p (v 2),link,rule p]
  have eqn : From Δ (eq (v 1) (.succ (v 0))) := .hyp (by simp [Δ])
  have m : From Δ (mem (v 1) 1) := .hyp (by simp [Δ])
  have ed : From Δ (edge p (v 1) (.succ (v 2))) := .hyp (by simp [Δ])
  have old : From Δ (prev p (v 2)) := .hyp (by simp [Δ])
  have link' : From Δ link := .hyp (by simp [Δ])
  have back : From Δ (imp (mem (.succ (v 0)) 1) (mem (v 0) 0)) :=
    From.right (link'.specialize (v 0))
  have l := relation_from_test a (From.right ed) eqn
  exact .mp (read_prev a old l) (.mp back (From.move eqn m))

theorem apply_rule {Γ : List Formula} (h : From Γ (rule p)) (x : Term) :
    From Γ (imp (all (imp (edge p (v 0) x.shift) (no 1 (v 0)))) (no 1 x)) := by
  have k := h.specialize x
  simp only [inst,sub,edge_sub a] at k
  exact k

theorem advance : From [link,rule p] (progressive p) := by
  apply From.gen
  change From [link,(rule p).shift] (imp (smaller p) excluded)
  rw [rule_shift a,← prev_zero a]
  apply From.discharge
  let Γ := [prev p (v 0),link,rule p]
  have rule' : From Γ (rule p) := .hyp (by simp [Γ])
  have link' : From Γ link := .hyp (by simp [Γ])
  have forward : From Γ (imp (mem (v 0) 0) (mem (.succ (v 0)) 1)) :=
    From.left (link'.specialize (v 0))
  have gone := From.mp (apply_rule a rule' (.succ (v 0))) (predecessors a)
  apply From.discharge
  exact .mp gone.add (.mp forward.add (.hyp (by simp)))

theorem exclude_copies (d : Proves (least p)) :
    From [link,rule p] (all (no 1 (.succ (v 0)))) := by
  have old := Proves.mp (.setSpec (imp (progressive p) (all excluded)) 0) d
  simp only [instSet,progressive,smaller,rename,Formula.rename_arith a] at old
  have actual : Proves (imp (progressive p) (all excluded)) := old
  apply From.gen
  change From [link,(rule p).shift] _
  rw [rule_shift a]
  have none : From [link,rule p] (all excluded) := .mp (.known actual) (advance a)
  have link' : From [link,rule p] link := .hyp (by simp)
  have back : From [link,rule p] (imp (mem (.succ (v 0)) 1) (mem (v 0) 0)) :=
    From.right (link'.specialize (v 0))
  have no0 : From [link,rule p] excluded := none.specialize (v 0)
  apply From.discharge
  exact .mp no0.add (.mp back.add (.hyp (by simp)))

theorem all_gone (d : Proves (least p)) : From [link,rule p] (all (no 1 (v 0))) := by
  apply From.gen
  change From [link,(rule p).shift] _
  rw [rule_shift a]
  have rule' : From [link,rule p] (rule p) := .hyp (by simp)
  apply From.mp (apply_rule a rule' (v 0))
  apply From.gen
  change From [link,(rule p).shift] _
  rw [rule_shift a]
  apply From.discharge
  have pos : From [edge p (v 0) (v 1),link,rule p] (positive (v 0)) :=
    From.left (.hyp (p := edge p (v 0) (v 1)) (by simp))
  apply From.discharge
  apply From.mp pos.add
  apply From.gen
  change From [mem (v 1) 1,(edge p (v 0) (v 1)).shift,link,(rule p).shift] _
  rw [rule_shift a]
  apply From.discharge
  have neq : From [link,rule p] (no 1 (.succ (v 0))) := (exclude_copies a d).specialize (v 0)
  apply From.mp neq.add.add.add
  exact From.move (.hyp (p := eq (v 1) (.succ (v 0))) List.mem_cons_self) (.hyp (by simp))

theorem least_extend (d : Proves (least p)) : Proves (least (code p)) := by
  apply Proves.setGen
  apply From.close
  apply From.discharge
  apply From.useSet (.known (.collect linkBody))
  change From [link,(progressive (code p)).shiftSet] (all (no 1 (v 0)))
  rw [rule_set a]
  exact all_gone a d

end Extend
end Googology.Z2
