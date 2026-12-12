import GoogologyProofs.Z2.Radix

namespace Googology.Z2.Radix
open Formula Extend Digits

def keys := Natural.presentation.product Natural.presentation

def dropKey (i d y : Term) :=
  someN (both (pair keys.code (v 0) d.shift) (key i.shift y.shift (v 0)))

def inherits (p : Formula) (i y x : Term) :=
  all (imp (far p i.shift (v 0) y.shift) (far p i.shift (v 0) x.shift))

def move (p : Formula) (i d y x : Term) :=
  imp (neg (far p i y x)) (both (dropKey i d y) (inherits p i y x))

def direct (p : Formula) (i d x : Term) :=
  all (imp (raw p (v 0) x.shift) (move p i.shift d.shift (v 0) x.shift))

def via (p : Formula) (i d x j : Term) :=
  both (pair p j i) (all (imp (far p j.shift (v 0) x.shift)
    (move p i.shift d.shift (v 0) x.shift)))

def choiceF (p : Formula) (i d x : Term) :=
  imp (neg (direct p i d x)) (someN (via p i.shift d.shift x.shift (v 0)))

def ceilingF (p : Formula) (i x : Term) := all (neg (far p i.shift (v 0) x.shift))

/-- These arithmetical conditions only inspect individual comparisons.
No set or well-foundedness predicate occurs in the guard. -/
def guardF (p : Formula) :=
  both (all (someN (ceilingF p (v 0) (v 1))))
    (both (all (all (someN (key (v 2) (v 1) (v 0)))))
      (all (all (all (imp (key (v 2) (v 0) (v 1)) (choiceF p (v 2) (v 1) (v 0)))))))

def code (p : Formula) := both (guardF p) (raw p (v 0) (v 1))

variable (P : Axis)

theorem key_order (i y x : ℕ) : keys.earlier (value i y) (value i x) ↔
    digit y i < digit x i ∨ (digit y i = digit x i ∧ y < x) :=
  Product.relation Natural.presentation.arith Natural.presentation.arith _ _ _ _

def Move (i d y x : ℕ) :=
  ¬ Far P i y x → keys.earlier (value i y) d ∧ ∀ z, Far P i z y → Far P i z x

theorem move_iff (env S i d y x) : holds env S (move P.code i d y x) ↔
    Move P (i.eval env) (d.eval env) (y.eval env) (x.eval env) := by
  simp [move,Move,dropKey,inherits,holds_neg,holds_both,holds_someN,holds,
    far_iff P,Product.pair_holds keys.arith,key_iff,eval_shift,v,Term.eval,push,Presentation.earlier]

theorem max_pos (x : ℕ) (A : ℕ → Prop) (e : ∃ i, A i ∧ 0 < digit x i) :
    ∃ j, A j ∧ 0 < digit x j ∧ ∀ i, A i → 0 < digit x i → ¬ P.earlier j i := by
  classical
  let f := (Finset.range x.unpair.1).filter (fun i => A i ∧ 0 < digit x i)
  have mem (i) (h : A i) (u : 0 < digit x i) : i ∈ f := by
    have l : i < x.unpair.1 := by by_contra g;simp [digit,g] at u
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,h,u⟩
  obtain ⟨k,b,c⟩ := e
  obtain ⟨Q,e⟩ := P.approx x.unpair.1
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image f (Ordinal.typein Q.earlier) ⟨k,mem k b c⟩
  have lt {i} (u : i ∈ f) := Finset.mem_range.mp (Finset.mem_filter.mp u).1
  exact ⟨j,(Finset.mem_filter.mp hj).2.1,(Finset.mem_filter.mp hj).2.2,fun i a l g =>
    (h i (mem i a l)).not_gt ((Ordinal.typein_lt_typein _).mpr
      ((e j i (lt hj) (lt (mem i a l))).mp g))⟩

theorem ceiling_exists (x : ℕ) : ∃ i, ∀ y, ¬Far P i y x := by
  by_cases e : ∃ i, True ∧ 0 < digit x i
  · obtain ⟨i,_,_,m⟩ := max_pos P x _ e
    exact ⟨i,fun _ ⟨j,h,l,_⟩ => m j trivial (Nat.zero_lt_of_lt l) h⟩
  · exact ⟨0,fun _ ⟨j,_,l,_⟩ => e ⟨j,trivial,Nat.zero_lt_of_lt l⟩⟩

theorem fixed_above {i y x : ℕ} (h : ∀ j, P.earlier i j → digit y j = digit x j)
    (z) (e : Far P i z y) : Far P i z x := by
  obtain ⟨k,l,g,a⟩ := e
  exact ⟨k,l,g.trans_eq (h k l),fun j t => (a j t).trans (h j (P.trans l t))⟩

theorem pivot_move {i y x k : ℕ} (e : Pivot P k y x) (b : ¬ P.earlier k i) :
    Move P i (value i x) y x := by
  intro l
  have eq := ((P.linear k i).resolve_left b).resolve_right (fun h => l ⟨k,h,e⟩)
  subst k
  exact ⟨(key_order _ _ _).mpr (.inl e.1),fixed_above P e.2⟩

theorem decompose (i x : ℕ) :
    (∀ y, Compare P y x → Move P i (value i x) y x) ∨
    ∃ j, P.earlier j i ∧ ∀ y, Far P j y x → Move P i (value i x) y x := by
  by_cases e : ∃ j, P.earlier j i ∧ 0 < digit x j
  · obtain ⟨j,a,_,m⟩ := max_pos P x _ e
    exact .inr ⟨j,a,fun _ ⟨k,l,h⟩ =>
      pivot_move P h (fun t => m k t (Nat.zero_lt_of_lt h.1) l)⟩
  · left
    rintro y (⟨k,l,h⟩ | ⟨same,lt⟩)
    · exact pivot_move P (k := k) ⟨l,h⟩ (fun g => e ⟨k,g,Nat.zero_lt_of_lt l⟩)
    · have eq : digit y = digit x := same
      exact fun _ => ⟨(key_order _ _ _).mpr (.inr ⟨congrFun eq i,lt⟩),
        fixed_above P (fun j _ => congrFun eq j)⟩

theorem guard_true (env S) : holds env S (guardF P.code) := by
  simp only [guardF,choiceF,ceilingF,direct,via,holds_both,holds_someN,holds_neg,
    holds,move_iff P,far_iff P,raw_iff P,key_iff,Product.pair_holds P.arith,
    eval_shift,v,Term.eval,push]
  refine ⟨ceiling_exists P,fun _ _ => ⟨_,rfl⟩,?_⟩
  rintro i d x rfl h
  exact (decompose P i x).resolve_left h

theorem relation (P : Presentation) (y x : ℕ) : rel (code P.code) y x ↔ Address P y x := by
  unfold rel code
  let A := Axis.ofPresentation P
  change holds (push y (push x (fun _ => 0))) (fun _ _ => False) (both (guardF A.code) (raw A.code (v 0) (v 1))) ↔ _
  rw [holds_both,and_iff_right (guard_true A _ _),raw_iff A]
  exact or_congr Iff.rfl (and_congr ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩ Iff.rfl)

end Googology.Z2.Radix
