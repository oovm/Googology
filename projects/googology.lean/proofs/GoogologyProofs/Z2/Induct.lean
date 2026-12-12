import GoogologyProofs.Z2.Simulation

namespace Googology.Z2
open Formula Extend

theorem Formula.rename_sub (b : Formula) (f : Nat → Nat) (σ : Nat → Term) :
    (b.sub σ).rename f = (b.rename f).sub σ := by
  induction b generalizing f σ <;> simp_all [rename, sub]

theorem Formula.sub_id (b : Formula) : b.sub Term.var = b := by
  have t (u : Term) : u.sub Term.var = u := by induction u <;> simp_all [Term.sub]
  have e : Term.up Term.var = Term.var := by funext i;cases i <;> rfl
  induction b <;> simp_all [sub]

theorem Formula.cancel (b : Formula) (t : Term) : b.shift.inst t = b := by
  rw [inst,Formula.shift,sub_sub]
  exact sub_id b

theorem Formula.sub_first (b : Formula) (σ : Nat → Term) (t : Term) :
    (b.sub (Term.up σ)).inst t = b.sub (push t σ) := by
  rw [inst,sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact Term.cancel _ _

theorem Formula.sub_shift (b : Formula) (σ : Nat → Term) :
    b.shift.sub (Term.up σ) = (b.sub σ).shift := by
  simp only [Formula.shift,sub_sub]
  rfl

theorem From.join {Γ : List Formula} {p q} (h : From Γ p) (k : From Γ q) :
    From Γ (both p q) := by
  apply From.discharge
  exact .mp (.mp (.hyp List.mem_cons_self) h.add) k.add

theorem From.openAll {Γ : List Formula} {f : Formula} (h : From Γ (all f).shift) :
    From Γ f := by
  have d : From Γ ((f.sub (Term.up (fun i => v (i+1)))).inst (v 0)) := h.specialize (v 0)
  rw [sub_first,show push (v 0) (fun i => v (i+1)) = Term.var by funext i;cases i <;> rfl,sub_id] at d
  exact d

namespace Induct

/-- The body has the current number in slot zero. The other free
variables, including set variables, remain parameters of induction. -/
def prevF (p b : Formula) := all (imp p (b.sub (Term.up (fun i => v (i+1)))))
def stepF (p b : Formula) := all (imp (prevF p b) b)
def linkF (b : Formula) := all (iffF (mem (v 0) 0) (neg b.shiftSet))

variable {p b : Formula} (a : arithmetic 2 p)
include a

theorem transfer :
    From [linkF b,(stepF p b).shiftSet] (progressive p) := by
  let c := b.shiftSet
  have es : (stepF p b).shiftSet = stepF p c := by
    simp only [stepF,prevF,Formula.shiftSet,rename,rename_sub,Formula.rename_arith a,c]
  rw [es]
  apply From.gen
  apply From.discharge
  let σ := fun i => v (i+1)
  let Γ := [smaller p,(linkF b).shift,(stepF p c).shift]
  have rule : From Γ (stepF p c).shift := .hyp (by simp [Γ])
  have use : From Γ (imp (prevF p c) c) := From.openAll rule
  have conn : From Γ (linkF b).shift := .hyp (by simp [Γ])
  have cur : From Γ (iffF (mem (v 0) 0) (neg c)) := From.openAll conn
  have small : From Γ (prevF p c) := by
    apply From.gen
    apply From.discharge
    let Δ := p :: Γ.map Formula.shift
    have e : From Δ (smaller p).shift := .hyp (by simp [Δ,Γ])
    have no : From Δ (imp p excluded) := From.openAll e
    have gone : From Δ excluded := .mp no (.hyp List.mem_cons_self)
    have hyp : From Δ (linkF b).shift.shift := .hyp (by simp [Δ,Γ])
    have ct : From Δ ((iffF (mem (v 0) 0) (neg c)).sub (Term.up σ)) := From.openAll hyp
    have m : From Δ (imp (neg (c.sub (Term.up σ))) (mem (v 0) 0)) := From.right ct
    apply From.mp (.known (.dne _))
    apply From.discharge
    exact .mp gone.add (.mp m.add (.hyp List.mem_cons_self))
  have result := From.mp use small
  apply From.discharge
  exact .mp (.mp (From.left cur).add (.hyp List.mem_cons_self)) result.add

theorem derive (d : Proves (least p)) (b : Formula) :
    Proves (imp (stepF p b) (all b)) := by
  apply From.close
  apply From.discharge
  apply From.useSet (.known (.collect (neg b)))
  let Γ := [linkF b,(stepF p b).shiftSet]
  have old := Proves.mp (.setSpec (imp (progressive p) (all excluded)) 0) d
  simp only [instSet,progressive,smaller,rename,Formula.rename_arith a] at old
  have actual : Proves (imp (progressive p) (all excluded)) := old
  have gone : From Γ (all excluded) := .mp (.known actual) (transfer a)
  suffices From Γ (all b.shiftSet) from this
  have h : From ((all excluded) :: Γ) (all b.shiftSet) := by
      apply From.gen
      have conn : From (((all excluded) :: Γ).map Formula.shift) (linkF b).shift :=
        .hyp (List.mem_map_of_mem (by simp [Γ]))
      have h : From (((all excluded) :: Γ).map Formula.shift) (iffF (mem (v 0) 0) (neg b.shiftSet)) := From.openAll conn
      have e : From (((all excluded) :: Γ).map Formula.shift) (all excluded) :=
        .hyp List.mem_cons_self
      apply From.mp (.known (.dne _))
      apply From.discharge
      exact .mp (e.specialize (v 0)).add (.mp (From.right h).add (.hyp List.mem_cons_self))
  exact .mp (From.discharge h) gone

end Induct
end Googology.Z2
