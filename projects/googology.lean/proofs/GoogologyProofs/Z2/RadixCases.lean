import GoogologyProofs.Z2.RadixStep

namespace Googology.Z2.Radix
open Formula Extend Induct Fragment
variable {n : Nat}

variable {p : Formula} (a : arithmetic 2 p) {Γ : List Formula} {i d j x : Term}
include a

theorem prog_sub (σ : Nat → Term) : (progressive (code p)).sub σ = progressive (code p) := by
  simp only [progressive,smaller,excluded,code,both,neg,sub,guardF_sub a,raw_sub a];rfl

theorem prog_at (h : Ctx n Γ (progressive (code p))) (x : Term) :
    Ctx n Γ (imp (all (imp (both (guardF p) (raw p (v 0) x.shift)) excluded)) (neg (mem x 0))) := by
  have t := h.specialize x
  simp only [inst,smaller,code,both,neg,sub,guardF_sub a,raw_sub a] at t
  exact t

theorem direct_case (g : Ctx n Γ (progressive (code p))) (h : Ctx n Γ (smallerKeys p i d))
    (c : Ctx n Γ (clear p i x)) (t : Ctx n Γ (direct p i d x)) : Ctx n Γ (neg (mem x 0)) := by
  apply Ctx.mp (prog_at a g x)
  apply Ctx.mp (Ctx.discharge (p := smallerKeys p i d) ?_) h
  apply Ctx.mp (Ctx.discharge (p := clear p i x) ?_) c.add
  apply Ctx.mp (Ctx.discharge (p := direct p i d x) ?_) t.add.add
  apply Ctx.gen
  apply Ctx.discharge
  let b := both (guardF p) (raw p (v 0) x.shift)
  let Δ := b :: (direct p i d x).shift :: (clear p i x).shift ::
    (smallerKeys p i d).shift :: Γ.map Formula.shift
  have r : Ctx n Δ (direct p i d x).shift := .hyp (by simp [Δ])
  have m : Ctx n Δ (move p i.shift d.shift (v 0) x.shift) :=
    .mp (Ctx.openAll r) (Ctx.right (.hyp (p := b) List.mem_cons_self))
  have k : Ctx n Δ (smallerKeys p i d).shift := .hyp (by simp [Δ])
  have u : Ctx n Δ (clear p i x).shift := .hyp (by simp [Δ])
  rw [Formula.shift,smallerKeys_sub a] at k
  rw [Formula.shift,clear_sub a] at u
  exact exclude_move a k u m

theorem via_case (r : Ctx n Γ (lower p i)) (h : Ctx n Γ (smallerKeys p i d))
    (c : Ctx n Γ (clear p i x)) (t : Ctx n Γ (via p i d x j)) : Ctx n Γ (neg (mem x 0)) := by
  have g := r.specialize j
  simp only [inst,sub,pair_sub a,level_sub a,Term.cancel] at g
  have l : Ctx n Γ (level p j) := .mp g (Ctx.left t)
  apply Ctx.mp (use_level_at a l x)
  let B := all (imp (far p j.shift (v 0) x.shift) (move p i.shift d.shift (v 0) x.shift))
  apply Ctx.mp (Ctx.discharge (p := smallerKeys p i d) ?_) h
  apply Ctx.mp (Ctx.discharge (p := clear p i x) ?_) c.add
  apply Ctx.mp (Ctx.discharge (p := B) ?_) (Ctx.right t).add.add
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := far p j.shift (v 0) x.shift :: B.shift :: (clear p i x).shift ::
    (smallerKeys p i d).shift :: Γ.map Formula.shift
  have z : Ctx n Δ B.shift := .hyp (by simp [Δ])
  have m : Ctx n Δ (move p i.shift d.shift (v 0) x.shift) :=
    .mp (Ctx.openAll z) (.hyp List.mem_cons_self)
  have k : Ctx n Δ (smallerKeys p i d).shift := .hyp (by simp [Δ])
  have u : Ctx n Δ (clear p i x).shift := .hyp (by simp [Δ])
  rw [Formula.shift,smallerKeys_sub a] at k
  rw [Formula.shift,clear_sub a] at u
  exact exclude_move a k u m

theorem choose (g : Ctx n Γ (guardF p)) (k : Ctx n Γ (key i x d)) :
    Ctx n Γ (choiceF p i d x) := by
  have t := ((((Ctx.right (Ctx.right g)).specialize i).specialize d).specialize x)
  have up_succ (σ : ℕ → Term) (n) : Term.up σ (n+1) = (σ n).shift := rfl
  have up_zero (σ : ℕ → Term) : Term.up σ 0 = v 0 := rfl
  simp only [inst,sub,choiceF_sub a,key_sub,v,Term.sub,up_succ,up_zero,Term.shift_sub,
    Term.cancel,push] at t
  exact .mp t k

theorem step (g : Ctx n Γ (progressive (code p))) (b : Ctx n Γ (guardF p))
    (l : Ctx n Γ (lower p i)) (h : Ctx n Γ (smallerKeys p i d))
    (k : Ctx n Γ (key i x d)) (c : Ctx n Γ (clear p i x)) : Ctx n Γ (neg (mem x 0)) := by
  apply Ctx.byCases (f := direct p i d x)
  · exact direct_case a g.add h.add c.add (.hyp List.mem_cons_self)
  · have w := Ctx.mp (choose a b k).add (.hyp List.mem_cons_self)
    apply Ctx.mp (Ctx.discharge (p := lower p i) ?_) l.add
    apply Ctx.mp (Ctx.discharge (p := smallerKeys p i d) ?_) h.add.add
    apply Ctx.mp (Ctx.discharge (p := clear p i x) ?_) c.add.add.add
    apply Ctx.useN w.add.add.add
    let Δ := via p i.shift d.shift x.shift (v 0) :: (clear p i x).shift ::
      (smallerKeys p i d).shift :: (lower p i).shift :: (neg (direct p i d x)).shift ::
      Γ.map Formula.shift
    have r : Ctx n Δ (lower p i).shift := .hyp (by simp [Δ])
    have t : Ctx n Δ (smallerKeys p i d).shift := .hyp (by simp [Δ])
    have u : Ctx n Δ (clear p i x).shift := .hyp (by simp [Δ])
    rw [Formula.shift,lower_sub a] at r
    rw [Formula.shift,smallerKeys_sub a] at t
    rw [Formula.shift,clear_sub a] at u
    exact via_case a (j := v 0) r t u (.hyp List.mem_cons_self)

end Googology.Z2.Radix
