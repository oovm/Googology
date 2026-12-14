import GoogologyProofs.Z.TableLift
import GoogologyProofs.Z2.RadixStep

namespace Googology.Z2
open Formula Induct Extend

theorem From.giveN {Γ : List Formula} {p : Formula} (x : Term)
    (h : From Γ (p.inst x)) : From Γ (someN p) := by
  apply From.discharge
  have u : From (all (neg p) :: Γ) (all (neg p)) := .hyp List.mem_cons_self
  exact .mp (u.specialize x) h.add

/-- Extract an actual minimum for a definable class of numbers.
    Free number and set parameters are retained in the derivation. -/
theorem From.minimum {Γ : List Formula} {p : Formula} (a : arithmetic 2 p)
    (w : Proves (least p)) (b : Formula) (h : From Γ (someN b)) :
    From Γ (someN (both b (prevF p (neg b)))) := by
  apply From.discharge
  let g := all (neg (both b (prevF p (neg b))))
  apply From.mp h.add
  apply From.mp (.known (derive a w (neg b)))
  apply From.gen
  apply From.discharge
  apply From.discharge
  let Δ := b :: prevF p (neg b) :: g.shift :: Γ.map Formula.shift
  have no : From Δ g.shift := .hyp (by simp [Δ])
  exact .mp (From.openAll no) (.join (.hyp List.mem_cons_self) (.hyp (by simp)))

end Googology.Z2

namespace Googology.Z.Table
open Z2 Formula Induct Extend

abbrev digits := Natural.presentation.extend

noncomputable def digit (p : Formula) (k x : Nat) : Nat := by
  classical
  exact if Has p x k then data x k + 1 else 0

theorem digit_lt (p : Formula) (k y x : Nat) :
    digits.earlier (digit p k y) (digit p k x) ↔ near p y x k := by
  classical
  by_cases b : Has p y k
  · by_cases a : Has p x k
    · simp only [digit,near,b,a,true_and,not_true,false_or]
      exact Natural.presentation.shifted _ _
    · simp only [digit,near,b,a,not_false_eq_true,true_or,true_and]
      exact iff_true_intro (Natural.presentation.zero_last _)
  · simp only [digit,near,b,false_and,iff_false]
    exact Natural.presentation.zero_first _

theorem digit_graph (p : Formula) : Definable.Graph (fun z => digit p z.unpair.1 z.unpair.2) := by
  classical
  apply Definable.of_prim
  apply Primrec.nat_iff.mp
  let i : Nat → Nat := fun z => z.unpair.1
  let x : Nat → Nat := fun z => z.unpair.2
  have a : Primrec i := Primrec.fst.comp Primrec.unpair
  have b : Primrec x := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (prim_has p b a) (Primrec.succ.comp (prim_data b _ a)) (Primrec.const 0)

theorem read_sub {u : Formula} (a : arithmetic 2 u) (k x y : Term) (σ : Nat → Term) :
    (readF u k x y).sub σ = readF u (k.sub σ) (x.sub σ) (y.sub σ) := by
  simp only [readF,Product.addr,someN,both,neg,sub,pair_sub a,Term.shift_sub,Term.sub]
  rfl

theorem read_arith {u : Formula} (a : arithmetic 2 u) {n k x y}
    (b : Term.scopedAt n k) (c : Term.scopedAt n x) (d : Term.scopedAt n y) :
    arithmetic n (readF u k x y) := by
  simp only [readF,someN,both,neg,arithmetic,and_true]
  exact ⟨Definable.addr_arith (Nat.zero_lt_succ _) (Radix.scoped_shift b) (Radix.scoped_shift c),
    Product.pair_arith a (Nat.zero_lt_succ _) (Radix.scoped_shift d)⟩

theorem read_iff {u : Formula} (a : arithmetic 2 u) (env S k x y) :
    holds env S (readF u k x y) ↔ rel u (Nat.pair (k.eval env) (x.eval env)) (y.eval env) := by
  simp only [readF,holds_someN,holds_both,Product.addr_holds,Product.pair_holds a,
    Term.eval,push,Radix.eval_shift]
  simp

def low (u : Formula) (k x : Term) :=
  both (mem x 0) (all (imp (mem (v 0) 0) (neg (readF u k.shift x.shift (v 0)))))

theorem low_iff {p u} (a : arithmetic 2 u) (e : rel u = Beats p) (env S k x) :
    holds env S (low u k x) ↔ Best p (S 0) (k.eval env) (x.eval env) := by
  simp only [low,holds_both,holds,holds_neg,read_iff a,e,Term.eval,push,Radix.eval_shift]
  simp [Best,Beats]

theorem low_sub {u : Formula} (a : arithmetic 2 u) (k x : Term) (σ : Nat → Term) :
    (low u k x).sub σ = low u (k.sub σ) (x.sub σ) := by
  simp only [low,both,neg,sub,read_sub a,Term.shift_sub]
  rfl

end Googology.Z.Table
