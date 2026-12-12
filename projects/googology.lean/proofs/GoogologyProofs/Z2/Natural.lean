import GoogologyProofs.Z2.Presentation

namespace Googology.Z2
open Formula

/-- A temporary assumption list. Discharge compiles back to K, S and MP. -/
inductive From (Γ : List Formula) : Formula → Prop where
  | known {p} : Proves p → From Γ p
  | hyp {p} : p ∈ Γ → From Γ p
  | mp {p q} : From Γ (imp p q) → From Γ p → From Γ q

namespace From
variable {Γ : List Formula} {p q r : Formula}

theorem weaken (h : From Γ p) (q : Formula) : From Γ (imp q p) :=
  .mp (.known (.k p q)) h

theorem ident (p : Formula) : Proves (imp p p) :=
  .mp (.mp (.s p (imp p p) p) (.k p (imp p p))) (.k p p)

theorem discharge (h : From (p :: Γ) q) : From Γ (imp p q) := by
  induction h with
  | known d => exact (known d).weaken _
  | hyp m =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact known (ident _)
    · exact (hyp tail).weaken _
  | mp _ _ ih jh => exact .mp (.mp (.known (.s _ _ _)) ih) jh

theorem close (h : From [] p) : Proves p := by
  induction h with
  | known d => exact d
  | hyp m => simp at m
  | mp _ _ ih jh => exact .mp ih jh

theorem add {s : Formula} (g : From Γ p) : From (s :: Γ) p := by
  induction g with
  | known d => exact .known d
  | hyp m => exact .hyp (List.mem_cons_of_mem _ m)
  | mp _ _ l r => exact .mp l r

theorem gen (h : From (Γ.map Formula.shift) p) : From Γ (all p) := by
  induction Γ generalizing p with
  | nil => exact .known (.gen (close h))
  | cons a Γ ih =>
    have f := ih (p := imp a.shift p) (discharge h)
    have b : From Γ (imp a (all p)) := .mp (.known (.dist _ _)) f
    exact .mp b.add (.hyp (by simp))

theorem specialize (h : From Γ (all p)) (t : Term) : From Γ (p.inst t) :=
  .mp (.known (.spec p t)) h

theorem absurd (h : From Γ bot) : From Γ p :=
  .mp (.known (.dne p)) (h.weaken (neg p))

theorem left (h : From Γ (both p q)) : From Γ p := by
  apply From.mp (.known (.dne p))
  apply discharge
  apply From.mp h.add
  apply discharge
  apply discharge
  exact .mp (.hyp (p := neg p) (by simp)) (.hyp (by simp))

end From

def natural := Formula.lt (.var 0) (.var 1)

namespace Natural
private def P := progressive natural
private def L := smaller natural

theorem base : Proves (L.inst .zero) := by
  change Proves (all (imp (lt (.var 0) .zero) excluded))
  apply Proves.gen
  apply From.close
  apply From.discharge
  exact From.absurd (.mp (.known (.ltZero (.var 0))) (.hyp (by simp)))

theorem advance :
    Proves (imp P (all (imp L (L.sub (push (.succ (.var 0)) (fun i => .var (i+1)))))) ) := by
  apply From.close
  apply From.discharge
  apply From.gen
  apply From.discharge
  apply From.gen
  change From [L.shift,P] (imp (lt (.var 0) (.succ (.var 1))) excluded)
  apply From.discharge
  let y := Term.var 0
  let x := Term.var 1
  let Γ := [lt y (.succ x),L.shift,P]
  have smallerX : From Γ L.shift := .hyp (by simp [Γ])
  have ind : From Γ P := .hyp (by simp [Γ])
  have mid : From Γ (imp L.shift (neg (mem x 0))) := ind.specialize x
  have nx := From.mp mid smallerX
  have l : From Γ (lt y (.succ x)) := .hyp (by simp [Γ])
  have casesLt : From Γ (imp (neg (lt y x)) (eq y x)) :=
    .mp (From.left (.known (.ltSucc y x))) l
  have no : From Γ (imp (mem y 0) (neg (lt y x))) := by
    apply From.discharge
    apply From.discharge
    have below : From (lt y x :: mem y 0 :: Γ) (lt y x) := .hyp (by simp)
    have use : From (lt y x :: mem y 0 :: Γ) L.shift := .hyp (by simp [Γ])
    have hy : From (lt y x :: mem y 0 :: Γ) (mem y 0) := .hyp (by simp)
    exact .mp (.mp (use.specialize y) below) hy
  have transport : From Γ (imp (eq y x) (imp (mem y 0) (mem x 0))) :=
    .known (.replace (.mem (.var 0) 0) y x)
  have result : From Γ (neg (mem y 0)) := by
    apply From.discharge
    have hy : From (mem y 0 :: Γ) (mem y 0) := .hyp (by simp)
    exact .mp nx.add (.mp (.mp transport.add (.mp casesLt.add (.mp no.add hy))) hy)
  exact result

theorem least_nat : Proves (least natural) := by
  apply Proves.setGen
  apply From.close
  apply From.discharge
  apply From.gen
  have p : From [P] P := .hyp (by simp)
  have ind : From [P] (all L) :=
    .mp (.known (.mp (.induction L) base)) (.mp (.known advance) p)
  have step : From [P] (imp L excluded) := p.specialize (.var 0)
  exact .mp step (ind.specialize (.var 0))

def presentation : Presentation where
  code := natural
  arith := ⟨show 0 < 2 by decide,show 1 < 2 by decide⟩
  recursive := PrimrecPred.computablePred Primrec.nat_lt
  linear := fun x y => lt_trichotomy x y
  trans := fun h g => Nat.lt_trans h g
  proof := least_nat

theorem height : presentation.height = Ordinal.omega0 := Ordinal.type_nat_lt

theorem rank (n : Nat) : presentation.machine.ordinalRank presentation.terminates n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [presentation.machine.rank_eq]
    apply le_antisymm
    · apply Ordinal.iSup_le
      rintro ⟨m,e⟩
      have l : m < n := presentation.instruction.mp e
      rw [ih _ l,Order.succ_le_iff]
      exact_mod_cast l
    · cases n with
      | zero => rw [Nat.cast_zero]; exact zero_le
      | succ k =>
        have step : presentation.machine.Step k (k+1) := presentation.instruction.mpr k.lt_succ_self
        have le := Ordinal.le_iSup (fun t : {x // presentation.machine.Step x (k+1)} =>
          Order.succ (presentation.machine.ordinalRank presentation.terminates t.val)) ⟨k,step⟩
        refine le_trans ?_ le
        change ((k+1 : Nat) : Ordinal) ≤ Order.succ (presentation.machine.ordinalRank presentation.terminates k)
        rw [ih k (Nat.lt_succ_self k),Nat.cast_succ,Order.succ_eq_add_one]

theorem lower : Ordinal.omega0 ≤ pto := height.symm.trans_le (height_le presentation)

end Natural
end Googology.Z2
