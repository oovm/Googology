import GoogologyProofs.Z2.FragmentRules

namespace Googology.Z2
open Formula Extend

theorem Formula.rename_twice (p : Formula) (σ τ : Nat → Nat) :
    (p.rename σ).rename τ = p.rename (fun i => τ (σ i)) := by
  induction p generalizing σ τ with
  | sets p ih =>
    have e : (fun i => upSet τ (upSet σ i)) = upSet (fun i => τ (σ i)) := by
      funext i; cases i <;> rfl
    simp only [rename,ih,e]
  | _ => simp_all [rename]

theorem Formula.rename_id (p : Formula) : p.rename id = p := by
  have e : upSet id = id := by funext i; cases i <;> rfl
  induction p <;> simp_all [rename]

theorem Formula.inst_shiftSet (p : Formula) (i : Nat) : p.shiftSet.instSet i = p := by
  rw [instSet,shiftSet,rename_twice]
  exact p.rename_id

theorem rename_comprehension (p : Formula) (σ : Nat → Nat) :
    (comprehension p).rename σ = comprehension (p.rename σ) := by
  simp only [comprehension,someS,neg,iffF,both,shiftSet,rename,rename_twice]
  rfl

namespace Fragment
variable {n : Nat} {Γ : List Formula} {p q : Formula}

theorem Ctx.contra (h : Ctx n Γ (imp p q)) : Ctx n Γ (imp (neg q) (neg p)) := by
  apply Ctx.discharge
  apply Ctx.discharge
  exact .mp (.hyp (p := neg q) (by simp)) (.mp h.add.add (.hyp List.mem_cons_self))

theorem Ctx.giveSet (i : Nat) (h : Ctx n Γ (p.instSet i)) : Ctx n Γ (someS p) := by
  apply Ctx.discharge
  have k : Ctx n (sets (neg p) :: Γ) (neg (p.instSet i)) :=
    .mp (.known (.setSpec (neg p) i)) (.hyp List.mem_cons_self)
  exact .mp k h.add

theorem Ctx.present (i : Nat) (h : Ctx n Γ (all (iffF (mem (v 0) i) p))) :
    Ctx n Γ (comprehension p) := by
  apply Ctx.giveSet i
  change Ctx n Γ (all (iffF (mem (v 0) i) (p.shiftSet.instSet i)))
  rwa [inst_shiftSet]

/-- With Y the complement of X and X representing p, Y represents ¬p. -/
theorem Ctx.flip (h : Ctx n Γ (iffF p (neg q))) {r : Formula} (k : Ctx n Γ (iffF q r)) :
    Ctx n Γ (iffF p (neg r)) := by
  apply Ctx.join
  · apply Ctx.discharge
    exact .mp k.right.contra.add (.mp h.left.add (.hyp List.mem_cons_self))
  · apply Ctx.discharge
    exact .mp h.right.add (.mp k.left.contra.add (.hyp List.mem_cons_self))

/-- First form the positive set, then complement its membership by
arithmetical comprehension. Both witnesses are eliminated internally. -/
theorem complement (p : Formula) (budget : blocks true p ≤ n) :
    Proof n (comprehension (neg p)) := by
  apply Ctx.close
  apply Ctx.useSet (.known (.collect p budget))
  apply Ctx.useSet (.known (.collect excluded (Nat.zero_le n)))
  let X := all (iffF (mem (v 0) 0) p.shiftSet)
  let Y := all (iffF (mem (v 0) 0) (neg (mem (v 0) 1)))
  let Δ := [Y,X.shiftSet]
  change Ctx n Δ (comprehension (neg p)).shiftSet.shiftSet
  simp only [Formula.shiftSet,rename_comprehension]
  apply Ctx.present 0
  apply Ctx.gen
  have y : Ctx n (Δ.map Formula.shift) Y.shift := .hyp List.mem_cons_self
  have x : Ctx n (Δ.map Formula.shift) X.shiftSet.shift :=
    .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  exact Ctx.flip (Ctx.openAll (f := iffF (mem (v 0) 0) (neg (mem (v 0) 1))) y)
    (Ctx.openAll (f := iffF (mem (v 0) 1) p.shiftSet.shiftSet) x)

end Fragment
end Googology.Z2
