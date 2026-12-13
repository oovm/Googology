import GoogologyProofs.Z2.Fragment
import GoogologyProofs.Z2.Induct

namespace Googology.Z2.Fragment
open Formula Extend Induct

variable {n : Nat}

/-- A temporary assumption list. Discharge compiles back to K, S and MP. -/
inductive Ctx (n : Nat) (Γ : List Formula) : Formula → Prop where
  | known {p} : Proof n p → Ctx n Γ p
  | hyp {p} : p ∈ Γ → Ctx n Γ p
  | mp {p q} : Ctx n Γ (imp p q) → Ctx n Γ p → Ctx n Γ q

namespace Ctx
variable {Γ : List Formula} {p q r : Formula}

theorem weaken (h : Ctx n Γ p) (q : Formula) : Ctx n Γ (imp q p) :=
  .mp (.known (.k p q)) h

theorem ident (p : Formula) : Proof n (imp p p) :=
  .mp (.mp (.s p (imp p p) p) (.k p (imp p p))) (.k p p)

theorem discharge (h : Ctx n (p :: Γ) q) : Ctx n Γ (imp p q) := by
  induction h with
  | known d => exact (known d).weaken _
  | hyp m =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact known (ident _)
    · exact (hyp tail).weaken _
  | mp _ _ ih jh => exact .mp (.mp (.known (.s _ _ _)) ih) jh

theorem close (h : Ctx n [] p) : Proof n p := by
  induction h with
  | known d => exact d
  | hyp m => simp at m
  | mp _ _ ih jh => exact .mp ih jh

theorem add {s : Formula} (g : Ctx n Γ p) : Ctx n (s :: Γ) p := by
  induction g with
  | known d => exact .known d
  | hyp m => exact .hyp (List.mem_cons_of_mem _ m)
  | mp _ _ l r => exact .mp l r

theorem gen (h : Ctx n (Γ.map Formula.shift) p) : Ctx n Γ (all p) := by
  induction Γ generalizing p with
  | nil => exact .known (.gen (close h))
  | cons a Γ ih =>
    have f := ih (p := imp a.shift p) (discharge h)
    have b : Ctx n Γ (imp a (all p)) := .mp (.known (.dist _ _)) f
    exact .mp b.add (.hyp (by simp))

theorem specialize (h : Ctx n Γ (all p)) (t : Term) : Ctx n Γ (p.inst t) :=
  .mp (.known (.spec p t)) h

theorem absurd (h : Ctx n Γ bot) : Ctx n Γ p :=
  .mp (.known (.dne p)) (h.weaken (neg p))

theorem left (h : Ctx n Γ (both p q)) : Ctx n Γ p := by
  apply Ctx.mp (.known (.dne p))
  apply discharge
  apply Ctx.mp h.add
  apply discharge
  apply discharge
  exact .mp (.hyp (p := neg p) (by simp)) (.hyp (by simp))

end Ctx

namespace Ctx
variable {Γ : List Formula} {p q : Formula}

theorem right (h : Ctx n Γ (both p q)) : Ctx n Γ q := by
  apply Ctx.mp (.known (.dne q))
  apply discharge
  apply Ctx.mp h.add
  exact (hyp (by simp : neg q ∈ neg q :: Γ)).weaken _

theorem setGen (h : Ctx n (Γ.map Formula.shiftSet) p) : Ctx n Γ (sets p) := by
  induction Γ generalizing p with
  | nil => exact .known (.setGen (close h))
  | cons a Γ ih =>
    have f := ih (p := imp a.shiftSet p) (discharge h)
    have b : Ctx n Γ (imp a (sets p)) := .mp (.known (.setDist _ _)) f
    exact .mp b.add (.hyp (by simp))

theorem useSet (h : Ctx n Γ (someS p)) (k : Ctx n (p :: Γ.map Formula.shiftSet) q.shiftSet) :
    Ctx n Γ q := by
  apply Ctx.mp (.known (.dne q))
  apply discharge
  apply Ctx.mp h.add
  apply setGen
  apply discharge
  have v : Ctx n (p :: (neg q).shiftSet :: Γ.map Formula.shiftSet) q.shiftSet :=
    (discharge k).add.add.mp (.hyp (by simp))
  exact .mp (.hyp (p := (neg q).shiftSet) (by simp)) v

theorem move {a b : Term} {i} (e : Ctx n Γ (.eq a b)) (m : Ctx n Γ (.mem a i)) :
    Ctx n Γ (.mem b i) := .mp (.mp (.known (.replace (.mem (.var 0) i) a b)) e) m

end Ctx
theorem Ctx.join {Γ : List Formula} {p q} (h : Ctx n Γ p) (k : Ctx n Γ q) :
    Ctx n Γ (both p q) := by
  apply Ctx.discharge
  exact .mp (.mp (.hyp List.mem_cons_self) h.add) k.add

theorem Ctx.openAll {Γ : List Formula} {f : Formula} (h : Ctx n Γ (all f).shift) :
    Ctx n Γ f := by
  have d : Ctx n Γ ((f.sub (Term.up (fun i => v (i+1)))).inst (v 0)) := h.specialize (v 0)
  rw [sub_first,show push (v 0) (fun i => v (i+1)) = Term.var by funext i;cases i <;> rfl,sub_id] at d
  exact d

theorem Ctx.useN {Γ : List Formula} {f g : Formula} (h : Ctx n Γ (someN f))
    (k : Ctx n (f :: Γ.map Formula.shift) g.shift) : Ctx n Γ g := by
  apply Ctx.mp (.known (.dne g))
  apply Ctx.discharge
  apply Ctx.mp h.add
  apply Ctx.gen
  apply Ctx.discharge
  have u : Ctx n (f :: (neg g).shift :: Γ.map Formula.shift) g.shift :=
    (Ctx.discharge k).add.add.mp (.hyp List.mem_cons_self)
  exact .mp (.hyp (p := (neg g).shift) (by simp)) u

theorem Ctx.byCases {Γ : List Formula} {f g : Formula}
    (h : Ctx n (f :: Γ) g) (k : Ctx n (neg f :: Γ) g) : Ctx n Γ g := by
  apply Ctx.mp (.known (.dne g))
  apply Ctx.discharge
  have no : Ctx n (neg g :: Γ) (neg f) := by
    apply Ctx.discharge
    exact .mp (.hyp (p := neg g) (by simp))
      (.mp (Ctx.discharge h).add.add (.hyp List.mem_cons_self))
  exact .mp (.hyp List.mem_cons_self) (.mp (Ctx.discharge k).add no)

namespace NatOrder
private def P := progressive natural
private def L := smaller natural

theorem base : Proof n (L.inst .zero) := by
  change Proof n (all (imp (lt (.var 0) .zero) excluded))
  apply Proof.gen
  apply Ctx.close
  apply Ctx.discharge
  exact Ctx.absurd (.mp (.known (.ltZero (.var 0))) (.hyp (by simp)))

theorem advance :
    Proof n (imp P (all (imp L (L.sub (push (.succ (.var 0)) (fun i => .var (i+1)))))) ) := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.gen
  apply Ctx.discharge
  apply Ctx.gen
  change Ctx n [L.shift,P] (imp (lt (.var 0) (.succ (.var 1))) excluded)
  apply Ctx.discharge
  let y := Term.var 0
  let x := Term.var 1
  let Γ := [lt y (.succ x),L.shift,P]
  have smallerX : Ctx n Γ L.shift := .hyp (by simp [Γ])
  have ind : Ctx n Γ P := .hyp (by simp [Γ])
  have mid : Ctx n Γ (imp L.shift (neg (mem x 0))) := ind.specialize x
  have nx := Ctx.mp mid smallerX
  have l : Ctx n Γ (lt y (.succ x)) := .hyp (by simp [Γ])
  have casesLt : Ctx n Γ (imp (neg (lt y x)) (eq y x)) :=
    .mp (Ctx.left (.known (.ltSucc y x))) l
  have no : Ctx n Γ (imp (mem y 0) (neg (lt y x))) := by
    apply Ctx.discharge
    apply Ctx.discharge
    have below : Ctx n (lt y x :: mem y 0 :: Γ) (lt y x) := .hyp (by simp)
    have use : Ctx n (lt y x :: mem y 0 :: Γ) L.shift := .hyp (by simp [Γ])
    have hy : Ctx n (lt y x :: mem y 0 :: Γ) (mem y 0) := .hyp (by simp)
    exact .mp (.mp (use.specialize y) below) hy
  have transport : Ctx n Γ (imp (eq y x) (imp (mem y 0) (mem x 0))) :=
    .known (.replace (.mem (.var 0) 0) y x)
  have result : Ctx n Γ (neg (mem y 0)) := by
    apply Ctx.discharge
    have hy : Ctx n (mem y 0 :: Γ) (mem y 0) := .hyp (by simp)
    exact .mp nx.add (.mp (.mp transport.add (.mp casesLt.add (.mp no.add hy))) hy)
  exact result

theorem least_nat : Proof n (least natural) := by
  apply Proof.setGen
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.gen
  have p : Ctx n [P] P := .hyp (by simp)
  have ind : Ctx n [P] (all L) :=
    .mp (.known (.mp (.induction L (Nat.zero_le n)) base)) (.mp (.known advance) p)
  have step : Ctx n [P] (imp L excluded) := p.specialize (.var 0)
  exact .mp step (ind.specialize (.var 0))

end NatOrder

section
variable {p b : Formula} (a : arithmetic 2 p)
include a

theorem transfer :
    Ctx n [linkF b,(stepF p b).shiftSet] (progressive p) := by
  let c := b.shiftSet
  have es : (stepF p b).shiftSet = stepF p c := by
    simp only [stepF,prevF,Formula.shiftSet,rename,rename_sub,Formula.rename_arith a,c]
  rw [es]
  apply Ctx.gen
  apply Ctx.discharge
  let σ := fun i => v (i+1)
  let Γ := [smaller p,(linkF b).shift,(stepF p c).shift]
  have rule : Ctx n Γ (stepF p c).shift := .hyp (by simp [Γ])
  have use : Ctx n Γ (imp (prevF p c) c) := Ctx.openAll rule
  have conn : Ctx n Γ (linkF b).shift := .hyp (by simp [Γ])
  have cur : Ctx n Γ (iffF (mem (v 0) 0) (neg c)) := Ctx.openAll conn
  have small : Ctx n Γ (prevF p c) := by
    apply Ctx.gen
    apply Ctx.discharge
    let Δ := p :: Γ.map Formula.shift
    have e : Ctx n Δ (smaller p).shift := .hyp (by simp [Δ,Γ])
    have no : Ctx n Δ (imp p excluded) := Ctx.openAll e
    have gone : Ctx n Δ excluded := .mp no (.hyp List.mem_cons_self)
    have hyp : Ctx n Δ (linkF b).shift.shift := .hyp (by simp [Δ,Γ])
    have ct : Ctx n Δ ((iffF (mem (v 0) 0) (neg c)).sub (Term.up σ)) := Ctx.openAll hyp
    have m : Ctx n Δ (imp (neg (c.sub (Term.up σ))) (mem (v 0) 0)) := Ctx.right ct
    apply Ctx.mp (.known (.dne _))
    apply Ctx.discharge
    exact .mp gone.add (.mp m.add (.hyp List.mem_cons_self))
  have result := Ctx.mp use small
  apply Ctx.discharge
  exact .mp (.mp (Ctx.left cur).add (.hyp List.mem_cons_self)) result.add

theorem along (d : Proof n (least p)) (b : Formula) (small : firstOrder b) :
    Proof n (imp (stepF p b) (all b)) := by
  apply Ctx.close
  apply Ctx.discharge
  apply Ctx.useSet (.known (.collect (neg b) (by rw [blocks_neg,(blocks_zero b _).mpr small];exact Nat.zero_le _)))
  let Γ := [linkF b,(stepF p b).shiftSet]
  have old := Proof.mp (.setSpec (imp (progressive p) (all excluded)) 0) d
  simp only [instSet,progressive,smaller,rename,Formula.rename_arith a] at old
  have actual : Proof n (imp (progressive p) (all excluded)) := old
  have gone : Ctx n Γ (all excluded) := .mp (.known actual) (transfer a)
  suffices Ctx n Γ (all b.shiftSet) from this
  have h : Ctx n ((all excluded) :: Γ) (all b.shiftSet) := by
      apply Ctx.gen
      have conn : Ctx n (((all excluded) :: Γ).map Formula.shift) (linkF b).shift :=
        .hyp (List.mem_map_of_mem (by simp [Γ]))
      have h : Ctx n (((all excluded) :: Γ).map Formula.shift) (iffF (mem (v 0) 0) (neg b.shiftSet)) := Ctx.openAll conn
      have e : Ctx n (((all excluded) :: Γ).map Formula.shift) (all excluded) :=
        .hyp List.mem_cons_self
      apply Ctx.mp (.known (.dne _))
      apply Ctx.discharge
      exact .mp (e.specialize (v 0)).add (.mp (Ctx.right h).add (.hyp List.mem_cons_self))
  exact .mp (Ctx.discharge h) gone

end
end Googology.Z2.Fragment
