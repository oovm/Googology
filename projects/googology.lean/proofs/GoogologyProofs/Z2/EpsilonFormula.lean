import GoogologyProofs.Z2.EpsilonTable

namespace Googology.Z2.EpsilonOrder
open Formula Extend Radix Product Hereditary Scan Digits
open Seeded (Base)

def supportF (t x y : Term) :=
  all (imp (neg (fetch x.shift (v 0) .zero)) (bitF t.shift (v 0) y.shift))

theorem support_eval (env S t x y) : holds env S (supportF t x y) ↔
    Support (t.eval env) (x.eval env) (y.eval env) := by
  simp only [supportF,Support,holds,holds_neg,fetch_iff,bit_iff,eval_shift,Term.eval,v,push]
  exact forall_congr' fun i => imp_congr (by omega) Iff.rfl

theorem support_arith {n t x y} (ht : Term.scopedAt n t) (hx : Term.scopedAt n x)
    (hy : Term.scopedAt n y) : arithmetic n (supportF t x y) := by
  exact ⟨⟨fetch_arith (scoped_shift hx) (by simp [Term.scopedAt]) trivial,trivial⟩,
    bit_arith (scoped_shift ht) (by simp [Term.scopedAt]) (scoped_shift hy)⟩

theorem support_rec {A : Type} [Primcodable A] {t x y : A → ℕ}
    (p : Primrec t) (a : Primrec x) (b : Primrec y) :
    ComputablePred (fun z => Support (t z) (x z) (y z)) := by
  have h := (bit_prim (p.comp (Primrec.fst (β := ℕ))) Primrec.snd (b.comp Primrec.fst)).computablePred
  have l := (Primrec.eq.comp (prim_digit.comp (a.comp (Primrec.fst (β := ℕ))) Primrec.snd)
    (Primrec.const 0)).computablePred
  apply equivalent (Scan.bounded a.to_comp (disj l h))
  intro z
  constructor
  · intro u i k
    have e : i < x z := by by_contra g;rw [outside le_rfl g] at k;omega
    exact (u i e).resolve_left k.ne'
  · intro u i _
    exact or_iff_not_imp_left.mpr fun ne => u i (Nat.pos_of_ne_zero ne)

def either (p q : Formula) := imp (neg p) q

theorem either_iff (env S p q) : holds env S (either p q) ↔ holds env S p ∨ holds env S q := by
  rw [either,holds,holds_neg,or_iff_not_imp_left]

variable (Q : Presentation)

def stepF (t x y : Term) :=
  let u := t.shift.shift.shift.shift
  let i := x.shift.shift.shift.shift
  let j := y.shift.shift.shift.shift
  let a := eq (v 3) .zero
  let b := eq (v 1) .zero
  someN (someN (both (addr x.shift.shift (v 1) (v 0))
    (someN (someN (both (addr j (v 1) (v 0))
      (either (both b (either (both a (pair Q.code (v 2) (v 0)))
        (both (neg a) (supportF u i j))))
        (both (neg b) (either (both a (neg (supportF u j i)))
          (both (neg a) (liftF u i j))))))))))

def tableF (n t : Term) :=
  all (imp (lt (v 0) n.shift) (all (imp (lt (v 0) n.shift.shift)
    (iffF (bitF t.shift.shift (v 1) (v 0)) (stepF Q t.shift.shift (v 1) (v 0))))))

def formula := someN (both (tableF Q (.succ (.add (v 1) (v 2))) (v 0)) (bitF (v 0) (v 1) (v 2)))

theorem step_eval (env S t x y) : holds env S (stepF Q t x y) ↔
    Entry Q (t.eval env) (x.eval env) (y.eval env) := by
  simp only [stepF,holds_neg,holds_both,holds_someN,addr_holds,pair_holds Q.arith,
    either_iff,support_eval,lift_eval,holds,eval_shift,Term.eval,v,push,unpack,Entry,Base,Presentation.earlier]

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
  simp only [formula,tableF,stepF,addr,either,someN,both,neg,iffF,arithmetic,and_true]
  repeat' first | apply bit_arith | apply support_arith | apply lift_arith | apply pair_arith Q.arith | refine And.intro ?_ ?_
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
  have g : ComputablePred (fun a : B => Entry Q a.1.1.2 a.1.2 a.2) :=
    disj (conj by' (disj (conj bx r) (conj bx.not (support_rec t x y))))
      (conj by'.not (disj (conj bx (support_rec t y x).not) (conj bx.not l)))
  have law : ComputablePred (fun a : B => bit a.1.1.2 a.1.2 a.2 ↔
      Entry Q a.1.1.2 a.1.2 a.2) :=
    equivalent (conj (disj h.not g) (disj g.not h)) (fun _ =>
      ⟨fun z => ⟨fun a => z.1.resolve_left (not_not.mpr a),
        fun a => z.2.resolve_left (not_not.mpr a)⟩,
        fun z => ⟨or_iff_not_imp_left.mpr (fun a => z.mp (of_not_not a)),
          or_iff_not_imp_left.mpr (fun a => z.mpr (of_not_not a))⟩⟩)
  exact Scan.bounded Computable.fst (Scan.bounded (Computable.fst.comp Computable.fst) law)

theorem recursive : ComputablePred (fun a : ℕ × ℕ => Earlier Q a.1 a.2) := by
  obtain ⟨f,c,h⟩ := search_total (table_rec Q) (exists_table Q)
  exact read_table c (fun _ _ => correct Q (h _) (by omega) (by omega))

end Googology.Z2.EpsilonOrder
