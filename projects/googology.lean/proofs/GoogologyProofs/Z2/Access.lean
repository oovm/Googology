import GoogologyProofs.Z2.Tower

namespace Googology.Z2
open Formula Extend Induct

/-- Accessibility of one number in the object language. -/
def accessibleF (p : Formula) (x : Term) :=
  sets (imp (progressive p) (neg (mem x 0)))

namespace Access
variable {p : Formula} (a : arithmetic 2 p) {Γ : List Formula} {x : Term}
include a

theorem prog_sub (σ : Nat → Term) : (progressive p).sub σ = progressive p := by
  have e : p.sub (Term.up (Term.up σ)) = p := by
    apply Formula.fixed a
    intro i l
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  simp only [progressive,smaller,excluded,neg,sub,e];rfl

theorem acc_sub (t : Term) (σ : Nat → Term) :
    (accessibleF p t).sub σ = accessibleF p (t.sub σ) := by
  simp only [accessibleF,sub,prog_sub a,neg]

theorem acc_rename (t : Term) (σ : Nat → Nat) :
    (accessibleF p t).rename σ = accessibleF p t := by
  simp only [accessibleF,progressive,smaller,excluded,neg,rename,rename_arith a];rfl

theorem use_at (h : From Γ (accessibleF p x)) (g : From Γ (progressive p)) :
    From Γ (neg (mem x 0)) := by
  have t := From.mp (.known (.setSpec (imp (progressive p) (neg (mem x 0))) 0)) h
  simp only [instSet,progressive,smaller,rename,rename_arith a] at t
  exact .mp t g

/-- A pointwise version of induction, using comprehension for the
complement of the body rather than assuming a proof of the entire order. -/
theorem instantiate (b : Formula) (h : From Γ (accessibleF p x)) (s : From Γ (stepF p b)) :
    From Γ (b.inst x) := by
  apply From.mp (From.discharge (p := accessibleF p x) ?_) h
  apply From.mp (From.discharge (p := stepF p b) ?_) s.add
  apply From.useSet (.known (.collect (neg b)))
  let Δ := linkF b :: (stepF p b).shiftSet :: (accessibleF p x).shiftSet ::
    Γ.map Formula.shiftSet
  have l : From Δ (linkF b) := .hyp List.mem_cons_self
  have g : From Δ (progressive p) := by
    have d := From.close (From.discharge (From.discharge (transfer (b := b) a)))
    exact .mp (.mp (.known d) (.hyp (by simp [Δ]))) l
  have u : From Δ (accessibleF p x).shiftSet := .hyp (by simp [Δ])
  conv at u => rhs; rw [Formula.shiftSet,acc_rename a]
  have no := use_at a u g
  have m := l.specialize x
  simp only [inst,iffF,both,neg,sub] at m
  have r : From Δ (imp (neg (b.shiftSet.inst x)) (mem x 0)) := From.right
    (show From Δ (iffF (mem x 0) (neg (b.shiftSet.inst x))) from m)
  rw [Formula.shiftSet,inst,rename_sub]
  apply From.mp (.known (.dne _))
  apply From.discharge
  exact .mp no.add (.mp r.add (.hyp List.mem_cons_self))

end Access
end Googology.Z2
