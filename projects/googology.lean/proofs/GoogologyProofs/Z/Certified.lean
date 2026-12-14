import GoogologyProofs.Z.FiniteLaw

namespace Googology.Z.Table.Chart
open Z2 Formula Extend Induct First

variable {p : Formula} (C : Chart p) (a : arithmetic 2 p)

def checked (a : arithmetic 2 p) : Chart p where
  u := C.u
  d := C.d
  w := C.w
  raw := both C.checkF C.raw
  a := C.a
  b := C.b
  c := C.c
  h := ⟨⟨C.check_arith a,C.h,trivial⟩,trivial⟩
  beats := C.beats
  digitAt := C.digitAt
  reads := C.reads
  order := by
    funext x y
    apply propext
    unfold rel
    rw [holds_both,and_iff_right (C.check_true a _ _)]
    exact Iff.of_eq (congrFun (congrFun C.order x) y)

include a

theorem get_check {Γ : List Formula} {x : Term}
    (g : Ctx Γ (progressive (C.checked a).code)) (m : Ctx Γ (mem x 0)) :
    Ctx Γ C.checkF := by
  apply Ctx.mp (.known (.dne _))
  apply Ctx.discharge
  have h := g.specialize x
  rw [← prev_zero (C.checked a).arith] at h
  simp only [inst,sub,prev_sub (C.checked a).arith] at h
  apply Ctx.mp (Ctx.mp h.add ?_) m.add
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := pair (C.checked a).code (v 0) x.shift :: (neg C.checkF).shift :: Γ.map Formula.shift
  have n : Ctx Δ (neg C.checkF).shift := .hyp (by simp [Δ])
  have fix (σ) : C.checkF.sub σ = C.checkF :=
    Formula.fixed (C.check_arith a (n := 0)) (fun _ l => (Nat.not_lt_zero _ l).elim)
  conv at n => rhs; simp only [Formula.shift,neg,sub,fix]
  have z : Ctx Δ (pair (C.checked a).code (v 0) x.shift) := .hyp List.mem_cons_self
  have raw : Ctx Δ (pair (both C.checkF C.raw) (v 0) x.shift) := Ctx.right z
  conv at raw => rhs; simp only [pair,both,neg,sub,fix]
  exact Ctx.absurd (.mp n (Ctx.left raw))

theorem open_check {Γ : List Formula} (h : Ctx Γ C.checkF) : Ctx Γ C.forceF := by
  have f := ((((h.specialize (v 4)).specialize (v 3)).specialize (v 2)).specialize
    (v 1)).specialize (v 0)
  simp only [inst,sub_sub] at f
  have cancel (σ : Nat → Term) (u : Ctx Γ (C.forceF.sub σ))
      (l : ∀ i, i < 5 → σ i = Term.var i) : Ctx Γ C.forceF := by
    rwa [Formula.fixed (C.force_arith a) l] at u
  apply cancel _ f
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> rfl

/-- In the checked comparison the numerical law is available from any
    edge. Erase the check to apply the finite response derivation. -/
theorem erase_check {Γ : List Formula} (g : Ctx Γ (progressive (C.checked a).code)) :
    Ctx Γ (progressive C.code) := by
  apply Ctx.mp (Ctx.discharge (p := progressive (C.checked a).code) ?_) g
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := smaller C.code :: (progressive (C.checked a).code).shift :: Γ.map Formula.shift
  have h : Ctx Δ (progressive (C.checked a).code).shift := .hyp (by simp [Δ])
  apply Ctx.mp (Ctx.openAll h)
  apply Ctx.gen
  apply Ctx.discharge
  let E := (C.checked a).code :: Δ.map Formula.shift
  have t : Ctx E (smaller C.code).shift := .hyp (by simp [E,Δ])
  have m : Ctx E (C.checked a).code := .hyp List.mem_cons_self
  exact .mp (Ctx.openAll t) (.join (Ctx.left m) (Ctx.right (Ctx.right m)))

theorem prove_adjacent : Proof (C.checked a).adjacentF := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.discharge
  apply Ctx.discharge
  let Γ := [C.entry (.succ (v 3)) (v 1) (v 0), C.entry (v 3) (v 2) (v 4),
    progressive (C.checked a).code]
  have g : Ctx Γ (progressive (C.checked a).code) := .hyp (by simp [Γ])
  have l : Ctx Γ (C.entry (v 3) (v 2) (v 4)) := .hyp (by simp [Γ])
  have r : Ctx Γ (C.entry (.succ (v 3)) (v 1) (v 0)) := .hyp List.mem_cons_self
  have f := C.open_check a (C.get_check a g (x := v 2) (Ctx.left (Ctx.left l)))
  have game := C.play (Trial.depth p+1) (C.erase_check a g) (Ctx.left r)
  have y := no_win C.a (Ctx.left l) (Ctx.left (Ctx.left r))
  have x := no_win C.a (Ctx.left r) (Ctx.left (Ctx.left l))
  exact .mp (.mp (.mp (.mp (.mp f game) y) x) (Ctx.right l)) (Ctx.right r)

end Googology.Z.Table.Chart

namespace Googology.Z.Table
open Z2 Formula

theorem adjacent_proofs : AdjacentProofs := by
  intro p a
  obtain ⟨C⟩ := has_chart p
  exact ⟨C.checked a,C.prove_adjacent a⟩

end Googology.Z.Table
