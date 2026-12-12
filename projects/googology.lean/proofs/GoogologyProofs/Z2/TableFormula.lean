import GoogologyProofs.Z2.Hereditary

namespace Googology.Z2.Hereditary
open Formula Extend Radix Product Digits

def bitF (t i j : Term) :=
  someN (both (addr (v 0) i.shift j.shift) (fetch t.shift (v 0) (.succ .zero)))

def liftF (t x y : Term) :=
  imp (neg (someN (both (atDigit lt (v 0) x.shift y.shift)
    (all (imp (bitF t.shift.shift (v 1) (v 0))
      (atDigit eq (v 0) x.shift.shift y.shift.shift))))))
    (both (all (atDigit eq (v 0) x.shift y.shift)) (lt x y))

def tableF (n t : Term) :=
  all (imp (lt (v 0) n.shift) (all (imp (lt (v 0) n.shift.shift)
    (iffF (bitF t.shift.shift (v 1) (v 0)) (liftF t.shift.shift (v 1) (v 0))))))

def formula := someN (both (tableF (.succ (.add (v 1) (v 2))) (v 0)) (bitF (v 0) (v 1) (v 2)))

theorem bit_iff (env S t i j) : holds env S (bitF t i j) ↔
    bit (t.eval env) (i.eval env) (j.eval env) := by
  simp [bitF,bit,holds_someN,holds_both,addr_holds,fetch_iff,eval_shift,Term.eval,v,push,eq_comm]

theorem lift_eval (env S t x y) : holds env S (liftF t x y) ↔
    Lift (bit (t.eval env)) (x.eval env) (y.eval env) := by
  simp only [liftF,holds_neg,holds_someN,holds_both,holds,at_eq,at_lt,bit_iff,eval_shift,
    Term.eval,v,push,Lift,funext_iff]
  exact or_iff_not_imp_left.symm

theorem table_eval (env S n t) : holds env S (tableF n t) ↔
    Table (n.eval env) (t.eval env) := by
  simp only [tableF,holds_iff,holds,bit_iff,lift_eval,eval_shift,Term.eval,v,push,Table]

theorem formula_iff (x y) : rel formula x y ↔ Earlier x y := by
  simp only [formula,rel,holds_someN,holds_both,table_eval,bit_iff,Term.eval,v,push]
  constructor
  · rintro ⟨t,h,e⟩
    exact (correct h (by omega) (by omega)).mp e
  · intro e
    obtain ⟨t,h⟩ := exists_table (x+y+1)
    exact ⟨t,h,(correct h (by omega) (by omega)).mpr e⟩

theorem bit_arith {n t i j} (ht : Term.scopedAt n t) (hi : Term.scopedAt n i)
    (hj : Term.scopedAt n j) : arithmetic n (bitF t i j) := by
  have k : arithmetic (n+1) (fetch t.shift (v 0) (.succ .zero)) :=
    fetch_arith (scoped_shift ht) (by simp [Term.scopedAt]) trivial
  simp [bitF,someN,neg,both,arithmetic,addr,Term.scopedAt,k,scoped_shift,hi,hj]

theorem lift_arith {n t x y} (ht : Term.scopedAt n t) (hx : Term.scopedAt n x)
    (hy : Term.scopedAt n y) : arithmetic n (liftF t x y) := by
  simp only [liftF,atDigit,someN,both,neg,arithmetic,Term.scopedAt,and_true]
  repeat' first | apply fetch_arith | apply bit_arith | refine And.intro ?_ ?_
  repeat' first | assumption | apply scoped_shift
  all_goals simp [Term.scopedAt]

theorem arith : arithmetic 2 formula := by
  simp only [formula,tableF,someN,both,neg,iffF,arithmetic,and_true]
  repeat' first | apply bit_arith | apply lift_arith | refine And.intro ?_ ?_
  all_goals simp [Term.scopedAt,Term.shift,Term.sub]

end Googology.Z2.Hereditary
