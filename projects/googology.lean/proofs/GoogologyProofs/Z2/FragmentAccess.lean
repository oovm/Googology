import GoogologyProofs.Z2.Complement
import GoogologyProofs.Z2.Access

namespace Googology.Z2.Fragment
open Formula Extend Induct Access Radix

variable {n : Nat} {p : Formula} (a : arithmetic 2 p) {Γ : List Formula} {x : Term}
include a

theorem access_blocks (x : Term) : blocks true (accessibleF p x) = 1 := by
  have b : firstOrder (progressive p) :=
    ⟨⟨open_arithmetic a,⟨trivial,trivial⟩⟩,⟨trivial,trivial⟩⟩
  simp [accessibleF,neg,blocks,(blocks_zero _ false).mpr b]

theorem use_access (h : Ctx n Γ (accessibleF p x)) (g : Ctx n Γ (progressive p)) :
    Ctx n Γ (neg (mem x 0)) := by
  have t := Ctx.mp (.known (.setSpec (imp (progressive p) (neg (mem x 0))) 0)) h
  simp only [instSet,progressive,smaller,rename,rename_arith a] at t
  exact .mp t g

/-- A pointwise version of induction, using comprehension for the
complement of the body rather than assuming a proof of the entire order. -/
theorem point (b : Formula) (budget : blocks true b ≤ n) (h : Ctx n Γ (accessibleF p x)) (s : Ctx n Γ (stepF p b)) :
    Ctx n Γ (b.inst x) := by
  apply Ctx.mp (Ctx.discharge (p := accessibleF p x) ?_) h
  apply Ctx.mp (Ctx.discharge (p := stepF p b) ?_) s.add
  apply Ctx.useSet (.known (complement b budget))
  let Δ := linkF b :: (stepF p b).shiftSet :: (accessibleF p x).shiftSet ::
    Γ.map Formula.shiftSet
  have l : Ctx n Δ (linkF b) := .hyp List.mem_cons_self
  have g : Ctx n Δ (progressive p) := by
    have d := Ctx.close (Ctx.discharge (Ctx.discharge (Fragment.transfer (n := n) (b := b) a)))
    exact .mp (.mp (.known d) (.hyp (by simp [Δ]))) l
  have u : Ctx n Δ (accessibleF p x).shiftSet := .hyp (by simp [Δ])
  conv at u => rhs; rw [Formula.shiftSet,acc_rename a]
  have no := use_access a u g
  have m := l.specialize x
  simp only [inst,iffF,both,neg,sub] at m
  have r : Ctx n Δ (imp (neg (b.shiftSet.inst x)) (mem x 0)) := Ctx.right
    (show Ctx n Δ (iffF (mem x 0) (neg (b.shiftSet.inst x))) from m)
  rw [Formula.shiftSet,inst,rename_sub]
  apply Ctx.mp (.known (.dne _))
  apply Ctx.discharge
  exact .mp no.add (.mp r.add (.hyp List.mem_cons_self))


theorem access_of_least (d : Proof n (least p)) (x : Term) : Proof n (accessibleF p x) := by
  apply Proof.setGen
  apply Ctx.close
  apply Ctx.discharge
  have t := Proof.mp (.setSpec (imp (progressive p) (all excluded)) 0) d
  simp only [instSet,progressive,smaller,rename,rename_arith a] at t
  have h : Ctx n [progressive p] (all excluded) := .mp (.known t) (.hyp List.mem_cons_self)
  exact h.specialize x

theorem along_budget (d : Proof n (least p)) (b : Formula) (budget : blocks true b ≤ n) :
    Proof n (imp (stepF p b) (all b)) := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.gen
  have step : Ctx n [(stepF p b).shift] (stepF p b).shift := .hyp List.mem_cons_self
  have e : (stepF p b).shift = stepF p (b.sub (Term.up (fun i => v (i+1)))) := by
    simp only [Formula.shift,stepF,prevF,sub,sub_sub]
    rw [Formula.fixed a (σ := Term.up (Term.up (fun i => v (i+1)))) (by
      intro i l;rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl)]
    have f : (fun i => (Term.up (fun i => v (i+1)) i).sub
        (Term.up (Term.up (fun i => v (i+1))))) =
        (fun i => (Term.up (fun i => v (i+1)) i).sub (Term.up (fun i => v (i+1)))) := by
      funext i;cases i <;> rfl
    rw [f]
  conv at step => rhs; rw [e]
  have u := point a (b.sub (Term.up (fun i => v (i+1)))) (by rw [blocks_sub];exact budget)
    (.known (access_of_least a d (v 0))) step
  rw [sub_first,show push (v 0) (fun i => v (i+1)) = Term.var by funext i;cases i <;> rfl,sub_id] at u
  exact u

theorem level_from_access (g : Ctx n Γ (progressive (Radix.code p))) (b : Ctx n Γ (guardF p))
    (h : Ctx n Γ (accessibleF p x)) : Ctx n Γ (level p x) := by
  have d := Ctx.close (Ctx.discharge (Ctx.discharge (level_step_at (n := n) a)))
  have s := Ctx.mp (Ctx.mp (.known d) g) b
  have u := point a (level p (v 0)) (by rw [(blocks_zero _ true).mpr (level_body a)];exact Nat.zero_le n) h s
  rw [inst,level_sub a] at u
  exact u


end Googology.Z2.Fragment
