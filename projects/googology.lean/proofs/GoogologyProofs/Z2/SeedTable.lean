import GoogologyProofs.Z2.SeedOrder
import GoogologyProofs.Z2.SeedProof
import GoogologyProofs.Z2.TableSearch

namespace Googology.Z2.Seeded
open Formula Extend Radix Product Hereditary Scan Digits

variable (Q : Presentation)

def Table (n t : ℕ) :=
  ∀ x, x < n → ∀ y, y < n → (bit t x y ↔ Step Q (bit t) x y)

theorem correct {n t : ℕ} (h : Table Q n t) {x y} (a : x < n) (b : y < n) :
    bit t x y ↔ Earlier Q x y := by
  suffices ∀ k, k ≤ n → ∀ i j, i < k → j < k → (bit t i j ↔ Earlier Q i j) from
    this n le_rfl _ _ a b
  intro k
  induction k with
  | zero => intros;omega
  | succ k ih =>
    intro l i j u v
    rw [h i (by omega) j (by omega),unfold_order]
    exact locality Q (n := k) (by omega) (by omega) (ih (by omega))

theorem exists_table (n : ℕ) : ∃ t, Table Q n t := by
  obtain ⟨t,eq⟩ := tabulate (Earlier Q) n
  exact ⟨t,fun i a j b => (eq i j a b).trans ((unfold_order Q i j).trans
    (locality Q a.le b.le (fun _ _ l r => (eq _ _ l r).symm)))⟩

def stepF (t x y : Term) :=
  someN (someN (both (addr x.shift.shift (v 1) (v 0))
    (someN (someN (both (addr y.shift.shift.shift.shift (v 1) (v 0))
      (imp (neg (both (eq (v 3) .zero) (imp (eq (v 1) .zero) (pair Q.code (v 2) (v 0)))))
        (both (neg (eq (v 3) .zero)) (both (neg (eq (v 1) .zero))
          (liftF t.shift.shift.shift.shift x.shift.shift.shift.shift y.shift.shift.shift.shift)))))))))

def tableF (n t : Term) :=
  all (imp (lt (v 0) n.shift) (all (imp (lt (v 0) n.shift.shift)
    (iffF (bitF t.shift.shift (v 1) (v 0)) (stepF Q t.shift.shift (v 1) (v 0))))))

def formula := someN (both (tableF Q (.succ (.add (v 1) (v 2))) (v 0)) (bitF (v 0) (v 1) (v 2)))

theorem step_eval (env S t x y) : holds env S (stepF Q t x y) ↔
    Step Q (bit (t.eval env)) (x.eval env) (y.eval env) := by
  simp only [stepF,holds_neg,holds_both,holds_someN,addr_holds,pair_holds Q.arith,
    lift_eval,holds,eval_shift,Term.eval,v,push,unpack,Step,Base,Presentation.earlier]
  tauto

theorem table_eval (env S n t) : holds env S (tableF Q n t) ↔
    Table Q (n.eval env) (t.eval env) := by
  simp only [tableF,holds_iff,holds,bit_iff,step_eval,eval_shift,Term.eval,v,push,Table]

theorem formula_iff (x y) : rel (formula Q) x y ↔ Earlier Q x y := by
  simp only [formula,rel,holds_someN,holds_both,table_eval,bit_iff,Term.eval,v,push]
  constructor
  · rintro ⟨t,h,e⟩
    exact (correct Q h (by omega) (by omega)).mp e
  · intro e
    obtain ⟨t,h⟩ := exists_table Q (x+y+1)
    exact ⟨t,h,(correct Q h (by omega) (by omega)).mpr e⟩

theorem arith : arithmetic 2 (formula Q) := by
  simp only [formula,tableF,stepF,addr,someN,both,neg,iffF,arithmetic,and_true]
  repeat' first | apply bit_arith | apply lift_arith | apply pair_arith Q.arith | refine And.intro ?_ ?_
  all_goals simp [Term.scopedAt,Term.shift,Term.sub]

theorem table_rec : ComputablePred (fun a : ℕ × ℕ => Table Q a.1 a.2) := by
  let B := ((ℕ × ℕ) × ℕ) × ℕ
  have t : Primrec (fun a : B => a.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have x : Primrec (fun a : B => a.1.2) := Primrec.snd.comp Primrec.fst
  have y : Primrec (fun a : B => a.2) := Primrec.snd
  have h := (bit_prim t x y).computablePred
  have l := lift_rec t x y (Primrec.nat_add.comp x y) (fun _ => Nat.le_add_right _ _)
    (fun _ => Nat.le_add_left _ _)
  have bx := (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp x)) (Primrec.const 0)).computablePred
  have by' := (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp y)) (Primrec.const 0)).computablePred
  have r : ComputablePred (fun a : B => Q.earlier a.1.2.unpair.2 a.2.unpair.2) := by
    obtain ⟨f,c,e⟩ := ComputablePred.computable_iff.mp Q.recursive
    have p := (Primrec.snd.comp (Primrec.unpair.comp x)).pair (Primrec.snd.comp (Primrec.unpair.comp y))
    exact ComputablePred.computable_iff.mpr
      ⟨_,c.comp p.to_comp,funext fun a => congrFun e (a.1.2.unpair.2,a.2.unpair.2)⟩
  have g : ComputablePred (fun a : B => Step Q (bit a.1.1.2) a.1.2 a.2) :=
    disj (conj bx (disj by'.not r)) (conj bx.not (conj by'.not l))
  have law : ComputablePred (fun a : B => bit a.1.1.2 a.1.2 a.2 ↔
      Step Q (bit a.1.1.2) a.1.2 a.2) :=
    equivalent (conj (disj h.not g) (disj g.not h)) (fun _ =>
      ⟨fun z => ⟨fun a => z.1.resolve_left (not_not.mpr a),
        fun a => z.2.resolve_left (not_not.mpr a)⟩,
        fun z => ⟨or_iff_not_imp_left.mpr (fun a => z.mp (of_not_not a)),
          or_iff_not_imp_left.mpr (fun a => z.mpr (of_not_not a))⟩⟩)
  exact Scan.bounded Computable.fst (Scan.bounded (Computable.fst.comp Computable.fst) law)

theorem recursive : ComputablePred (fun a : ℕ × ℕ => Earlier Q a.1 a.2) := by
  obtain ⟨f,c,h⟩ := search_total (table_rec Q) (exists_table Q)
  exact read_table c (fun _ _ => correct Q (h _) (by omega) (by omega))

end Googology.Z2.Seeded
