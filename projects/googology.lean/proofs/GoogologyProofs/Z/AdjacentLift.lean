import GoogologyProofs.Z.Adjacent
import GoogologyProofs.Z2.Access

namespace Googology.Z.Table.Chart
open Z2 Formula Extend Induct First Arithmetic

variable {p : Formula} (C : Chart p) (a : arithmetic 2 p)

def below (x : Term) :=
  all (imp (pair p (v 0) x.shift) (neg (projection C.u C.w (v 0))))

include a in
theorem below_sub (x : Term) (σ : Nat → Term) :
    (C.below x).sub σ = C.below (x.sub σ) := by
  simp only [below,neg,sub,pair_sub a,projection_sub C.a C.c,Term.shift_sub];rfl

include a in
theorem previous : prevF p (neg C.image) = C.below (v 0) := by
  unfold below prevF image
  rw [show (v 0).shift = v 1 from rfl,pair_id a]
  simp only [neg,sub,projection_sub C.a C.c];rfl

def assumptions := [C.entry (v 1) (v 0) (v 2),C.below (v 2),progressive C.code]

include a in
theorem contradiction (s : Proof C.adjacentF) : Ctx C.assumptions bot := by
  have g : Ctx C.assumptions (progressive C.code) := .hyp (by simp [assumptions])
  have h : Ctx C.assumptions (C.entry (v 1) (v 0) (v 2)) := .hyp List.mem_cons_self
  have lawsC := C.law_of_member g (x := v 0) (Ctx.left (Ctx.left h))
  have next := advance C.a C.b C.c lawsC (k := .succ (v 1)) (by
    apply Ctx.giveN (v 0)
    rw [inst,low_sub C.a,Term.cancel]
    exact Ctx.left h)
  apply Ctx.useN next
  let Δ := low C.u (.succ (.succ (v 2))) (v 0) :: C.assumptions.map Formula.shift
  have prog : Ctx Δ (progressive C.code).shift := .hyp (by simp [Δ,assumptions])
  conv at prog => rhs; rw [Formula.shift,Access.prog_sub C.arith]
  have l : Ctx Δ (low C.u (.succ (.succ (v 2))) (v 0)) := .hyp List.mem_cons_self
  have f := C.law_of_member prog (x := v 0) (Ctx.left l)
  apply Ctx.useN (use_total C.c (Ctx.left (Ctx.right f)) (.succ (v 2)) (v 0))
  let E := readF C.w (.succ (v 3)) (v 1) (v 0) :: Δ.map Formula.shift
  have m : Ctx E (low C.u (.succ (.succ (v 2))) (v 0)).shift := .hyp (by simp [E,Δ])
  have i : Ctx E (C.entry (v 1) (v 0) (v 2)).shift.shift :=
    .hyp (by simp [E,Δ,assumptions])
  have j : Ctx E (C.below (v 2)).shift.shift := .hyp (by simp [E,Δ,assumptions])
  have g' : Ctx E (progressive C.code).shift.shift := .hyp (by simp [E,Δ,assumptions])
  conv at g' => rhs; simp only [Formula.shift,Access.prog_sub C.arith]
  conv at m => rhs; rw [Formula.shift,low_sub C.a]
  conv at i => rhs; simp only [Formula.shift,C.entry_sub]
  conv at j => rhs; simp only [Formula.shift,C.below_sub a]
  have r : Ctx E (readF C.w (.succ (v 3)) (v 1) (v 0)) := .hyp List.mem_cons_self
  have edge : Ctx E (pair p (v 0) (v 4)) := .mp (.mp (.mp (.known s) g') i) (.join m r)
  have no := j.specialize (v 0)
  simp only [inst,neg,sub,pair_sub a,projection_sub C.a C.c] at no
  exact .mp (.mp no edge) (project C.a C.c m r)

include a in
theorem descent (s : Proof C.adjacentF) : Proof (descentF p C.code C.image) := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.discharge
  rw [C.previous a]
  let Δ := [C.image,C.below (v 0),(progressive C.code).shift]
  have m : Ctx Δ C.image := .hyp List.mem_cons_self
  apply Ctx.useN m
  apply Ctx.useN (.hyp List.mem_cons_self)
  have k := Ctx.close (Ctx.discharge (Ctx.discharge (Ctx.discharge (C.contradiction a s))))
  simp only [Δ,List.map_cons,List.map_nil,Formula.shift,C.below_sub a,Access.prog_sub C.arith,Term.sub,v]
  exact .mp (.mp (.mp (.known k) (.hyp (by simp))) (.hyp (by simp))) (.hyp List.mem_cons_self)

include a in
theorem internal {n} (l : 2 ≤ n) (s : Proof C.adjacentF)
    (h : Provable n (Form.include₂ (Arithmetic.inductionOn p))) : Internal n p :=
  ⟨C.code,C.arith,C.relation,lift_proof l a (C.descent a s).forget C.nonempty_proof.forget h⟩

include a in
theorem internal_first (s : Proof C.adjacentF)
    (h : Provable 1 (Form.include₂ (Arithmetic.inductionOn p))) : Internal 1 p := by
  refine ⟨C.code,C.arith,C.relation,(First.induction_iff C.arith).mpr ?_⟩
  have old := (First.induction_iff a).mp h
  apply Ctx.close
  apply Ctx.discharge
  have g : Ctx [progressive C.code] (progressive C.code) := .hyp List.mem_cons_self
  have step := Ctx.mp (.known (C.descent a s)) g
  have gone := Ctx.mp (.known (First.instantiate a old C.image)) step
  exact .mp (.mp (.known C.nonempty_proof) g) gone

end Googology.Z.Table.Chart

namespace Googology.Z.Table
open Z2 Formula Arithmetic Uniform Ordinal First

def AdjacentProofs :=
  ∀ p : Formula, arithmetic 2 p → ∃ C : Chart p, Proof C.adjacentF

theorem higher_of_adjacent (s : AdjacentProofs) {n : Nat} (l : 2 ≤ n) :
    Trial.height (.finite (n+1)) = finitePTO n := by
  apply higher_of_internal l
  intro p a h
  obtain ⟨C,t⟩ := s p a
  exact C.internal a l t h

theorem three_of_adjacent (s : AdjacentProofs) : Trial.height (.finite 3) = Z2.pto :=
  (higher_of_adjacent s (n := 2) le_rfl).trans second_pto

theorem limit_of_adjacent (s : AdjacentProofs) : Trial.height .omega = omegaPTO := by
  refine le_antisymm ?_ Trial.omega_lower
  rw [Trial.omega_exact,exhausted]
  apply Ordinal.iSup_le
  intro n
  have m := Trial.mono (Nat.succ_le_succ (le_max_left n 2))
  rw [higher_of_adjacent s (le_max_right n 2)] at m
  exact m.trans (Ordinal.le_iSup finitePTO (max n 2))

end Googology.Z.Table
