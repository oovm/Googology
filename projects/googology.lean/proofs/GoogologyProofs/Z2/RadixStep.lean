import GoogologyProofs.Z2.RadixSyntax

namespace Googology.Z2
open Formula Extend

theorem From.useN {Γ : List Formula} {f g : Formula} (h : From Γ (someN f))
    (k : From (f :: Γ.map Formula.shift) g.shift) : From Γ g := by
  apply From.mp (.known (.dne g))
  apply From.discharge
  apply From.mp h.add
  apply From.gen
  apply From.discharge
  have u : From (f :: (neg g).shift :: Γ.map Formula.shift) g.shift :=
    (From.discharge k).add.add.mp (.hyp List.mem_cons_self)
  exact .mp (.hyp (p := (neg g).shift) (by simp)) u

theorem From.byCases {Γ : List Formula} {f g : Formula}
    (h : From (f :: Γ) g) (k : From (neg f :: Γ) g) : From Γ g := by
  apply From.mp (.known (.dne g))
  apply From.discharge
  have no : From (neg g :: Γ) (neg f) := by
    apply From.discharge
    exact .mp (.hyp (p := neg g) (by simp))
      (.mp (From.discharge h).add.add (.hyp List.mem_cons_self))
  exact .mp (.hyp List.mem_cons_self) (.mp (From.discharge k).add no)

open Fragment
variable {n : Nat}

namespace Radix
open Induct

def clear (p : Formula) (i x : Term) :=
  all (imp (far p i.shift (v 0) x.shift) excluded)
def safe (p : Formula) (i x : Term) := imp (clear p i x) (neg (mem x 0))
def level (p : Formula) (i : Term) := all (safe p i.shift (v 0))
def cell (p : Formula) (i d : Term) :=
  all (imp (key i.shift (v 0) d.shift) (safe p i.shift (v 0)))
def lower (p : Formula) (i : Term) :=
  all (imp (pair p (v 0) i.shift) (level p (v 0)))
def smallerKeys (p : Formula) (i d : Term) :=
  all (imp (pair keys.code (v 0) d.shift) (cell p i.shift (v 0)))

variable {p : Formula} (a : arithmetic 2 p) {Γ : List Formula} {i d x y : Term}
include a

theorem clear_sub (i x : Term) (σ : Nat → Term) :
    (clear p i x).sub σ = clear p (i.sub σ) (x.sub σ) := by
  simp only [clear,sub,far_sub a,Term.shift_sub];rfl

theorem safe_sub (i x : Term) (σ : Nat → Term) :
    (safe p i x).sub σ = safe p (i.sub σ) (x.sub σ) := by
  simp only [safe,sub,clear_sub a,neg]

theorem level_sub (i : Term) (σ : Nat → Term) : (level p i).sub σ = level p (i.sub σ) := by
  simp only [level,sub,safe_sub a,Term.shift_sub];rfl

theorem cell_sub (i d : Term) (σ : Nat → Term) :
    (cell p i d).sub σ = cell p (i.sub σ) (d.sub σ) := by
  simp only [cell,sub,safe_sub a,key_sub,Term.shift_sub];rfl

theorem lower_sub (i : Term) (σ : Nat → Term) : (lower p i).sub σ = lower p (i.sub σ) := by
  simp only [lower,sub,pair_sub a,level_sub a,Term.shift_sub];rfl

theorem smallerKeys_sub (i d : Term) (σ : Nat → Term) :
    (smallerKeys p i d).sub σ = smallerKeys p (i.sub σ) (d.sub σ) := by
  simp only [smallerKeys,sub,pair_sub keys.arith,cell_sub a,Term.shift_sub];rfl

theorem use_cell (h : Ctx n Γ (cell p i d)) (k : Ctx n Γ (key i y d)) : Ctx n Γ (safe p i y) := by
  have u := h.specialize y
  simp only [inst,sub,key_sub,safe_sub a,Term.cancel] at u
  exact .mp u k

theorem use_level (h : From Γ (level p i)) (x : Term) : From Γ (safe p i x) := by
  have u := h.specialize x
  simp only [inst,safe_sub a,Term.cancel] at u
  exact u

theorem use_level_at (h : Ctx n Γ (level p i)) (x : Term) : Ctx n Γ (safe p i x) := by
  have u := h.specialize x
  simp only [inst,safe_sub a,Term.cancel] at u
  exact u

omit a in
theorem inherit_clear (h : Ctx n Γ (clear p i x)) (t : Ctx n Γ (inherits p i y x)) :
    Ctx n Γ (clear p i y) := by
  apply Ctx.mp (Ctx.discharge (p := clear p i x) ?_) h
  apply Ctx.mp (Ctx.discharge (p := inherits p i y x) ?_) t.add
  apply Ctx.gen
  apply Ctx.discharge
  let Δ := far p i.shift (v 0) y.shift :: (inherits p i y x).shift :: (clear p i x).shift ::
    Γ.map Formula.shift
  have g : Ctx n Δ (inherits p i y x).shift := .hyp (by simp [Δ])
  have b : Ctx n Δ (clear p i x).shift := .hyp (by simp [Δ])
  exact .mp (Ctx.openAll b) (.mp (Ctx.openAll g) (.hyp List.mem_cons_self))

theorem use_key (h : Ctx n Γ (smallerKeys p i d)) (k : Ctx n Γ (dropKey i d y)) :
    Ctx n Γ (safe p i y) := by
  apply Ctx.mp (Ctx.discharge (p := smallerKeys p i d) ?_) h
  apply Ctx.useN k.add
  let w := both (pair keys.code (v 0) d.shift) (key i.shift y.shift (v 0))
  let Δ := w :: (smallerKeys p i d).shift :: Γ.map Formula.shift
  have g : Ctx n Δ (smallerKeys p i d).shift := .hyp (by simp [Δ])
  have e : Ctx n Δ w := .hyp List.mem_cons_self
  have c : Ctx n Δ (cell p i.shift (v 0)) := .mp (Ctx.openAll g) (Ctx.left e)
  rw [Formula.shift,safe_sub a]
  exact use_cell a c (Ctx.right e)

theorem exclude_move (h : Ctx n Γ (smallerKeys p i d)) (c : Ctx n Γ (clear p i x))
    (m : Ctx n Γ (move p i d y x)) : Ctx n Γ (neg (mem y 0)) := by
  apply Ctx.byCases (f := far p i y x)
  · have t := c.specialize y
    simp only [inst,sub,far_sub a,Term.cancel] at t
    exact .mp t.add (.hyp List.mem_cons_self)
  · have t := Ctx.mp m.add (.hyp List.mem_cons_self)
    exact .mp (use_key a h.add (Ctx.left t)) (inherit_clear c.add (Ctx.right t))

end Radix
end Googology.Z2
