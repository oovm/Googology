import GoogologyProofs.Z2.EpsilonAccess

namespace Googology.Z2.EpsilonOrder
open Formula Extend Radix SelfOrder Digits
open Seeded (Base base_digit)

variable (Q : Presentation)

def axis : Axis where
  code := formula Q
  arith := arith Q
  strict := by
    rw [show rel (formula Q) = Earlier Q from funext fun i => funext fun j =>
      propext (formula_iff Q i j)]
    exact strict Q

theorem compare_iff (x y) : Compare (axis Q) x y ↔ Hereditary.Lift (Earlier Q) x y := by
  simp only [Compare,Pivot,Axis.earlier,show (axis Q).code = formula Q from rfl,
    formula_iff,Hereditary.Lift]

theorem ordinary {x y} (a : ¬Base x) (b : ¬Base y) :
    Earlier Q x y ↔ Hereditary.Lift (Earlier Q) x y := by
  rw [unfold_order,Step,ite_eq_right b,ite_eq_right a]

theorem from_mark {x y} (a : Base x) (b : ¬Base y) :
    Earlier Q x y ↔ ¬Cut Q x.unpair.2 y := by
  rw [unfold_order,Step,ite_eq_right b,ite_eq_left a]

theorem raw_lt {x y} (b : ¬Base y) (e : Earlier Q x y) : Compare (axis Q) x y := by
  by_cases a : Base x
  · have u := (from_mark Q a b).mp e
    rw [cut_digit Q _ b] at u
    push Not at u
    obtain ⟨i,l,_⟩ := u
    obtain ⟨j,_,p,h⟩ := max_pos (axis Q) y (fun _ => True) ⟨i,trivial,l⟩
    refine .inl ⟨j,(base_digit a j).trans_lt p,fun t g => ?_⟩
    rw [base_digit a]
    exact (Nat.eq_zero_of_not_pos (fun k => h t trivial k g)).symm
  · exact (compare_iff Q x y).mpr ((ordinary Q a b).mp e)

theorem ceiling {a x} (b : ¬Base x) (e : Earlier Q x (mark a))
    (h : ¬∀ y, ¬Earlier Q y x) :
    ∃ i, i < x ∧ Earlier Q i (mark a) ∧ ∀ y, ¬Far (axis Q) i y x := by
  by_cases g : ∃ i, True ∧ 0 < digit x i
  · obtain ⟨i,_,p,m⟩ := max_pos (axis Q) x _ g
    have l : i < x := by by_contra k;rw [Hereditary.outside le_rfl k] at p;omega
    rw [to_mark,cut_digit Q _ b] at e
    exact ⟨i,l,(to_mark Q a i).mpr (e i p),fun _ ⟨j,k,u,_⟩ =>
      m j trivial (Nat.zero_lt_of_lt u) k⟩
  · push Not at h
    obtain ⟨y,k⟩ := h
    rcases raw_lt Q b k with ⟨i,u,_⟩|⟨_,l⟩
    · exact (g ⟨i,trivial,Nat.zero_lt_of_lt u⟩).elim
    · exact ⟨y,l,(strict Q).trans k e,fun _ ⟨j,_,u,_⟩ => g ⟨j,trivial,Nat.zero_lt_of_lt u⟩⟩

theorem under_iff (env S x a) : holds env S (under (formula Q) x a) ↔
    Earlier Q (x.eval env) (mark (a.eval env)) := by
  rw [under,Product.pair_holds (arith Q),formula_iff,mark,Seeded.square];rfl

theorem policy_true (env S a x) : holds env S (policy (formula Q) Q.code a x) := by
  rw [policy,holds,under_iff,holds,holds_neg,holds_both]
  intro l old
  have b : ¬Base (x.eval env) := by
    intro k
    have u := (cut_base Q _ k).mp ((to_mark Q _ _).mp l)
    apply old
    simp only [Seeded.below,Seeded.sq,holds_someN,holds_both,Product.pair_holds Q.arith,
      holds,eval_shift,Term.eval,v,push]
    exact ⟨_,Seeded.unpack_base k,u⟩
  constructor
  · intro y
    rw [holds,Product.pair_holds (arith Q),formula_iff,eval_shift,holds_both,
      Product.pair_holds (code_arith (arith Q)),under_iff,eval_shift,eval_shift]
    intro e
    refine ⟨?_,(strict Q).trans e l⟩
    rw [rel,Radix.code,holds_both]
    exact ⟨guard_true (axis Q) _ _,(raw_iff (axis Q) _ _ _ _).mpr (raw_lt Q b e)⟩
  · change holds env S (boundF (axis Q).code a x)
    simp only [boundF,emptyAt,holds_someN,holds_both,holds_neg,holds,ceilingF,far_iff (axis Q),
      Product.pair_holds (axis Q).arith,eval_shift,Term.eval,v,push]
    simp only [show (axis Q).code = formula Q from rfl,under_iff,formula_iff,eval_shift,Term.eval,push]
    exact ceiling Q b l

def Unbounded := ∀ i, ∃ j, Q.earlier i j

variable (large : Unbounded Q)
include large

theorem cofinal (x) : ∃ a, Cut Q a x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases b : Base x
    · obtain ⟨a,g⟩ := large x.unpair.2
      exact ⟨a,(cut_base Q _ b).mpr g⟩
    have all (n : ℕ) (h : n ≤ x) : ∃ a, ∀ i, i < n → Cut Q a i := by
      induction n with
      | zero => exact ⟨0,fun i l => (Nat.not_lt_zero i l).elim⟩
      | succ n prev =>
        obtain ⟨a,k⟩ := prev (by omega)
        obtain ⟨c,t⟩ := ih n h
        rcases Q.linear a c with l|rfl|l
        · exact ⟨c,fun i u => if e : i = n then e.symm ▸ t else mono Q l i (k i (by omega))⟩
        · exact ⟨a,fun i u => if e : i = n then e.symm ▸ t else k i (by omega)⟩
        · exact ⟨a,fun i u => if e : i = n then e.symm ▸ mono Q l n t else k i (by omega)⟩
    obtain ⟨a,k⟩ := all x le_rfl
    exact ⟨a,by rw [Cut,ite_eq_right b];exact fun i l _ => k i l⟩

theorem rules_true (env S) : holds env S (rules (formula Q) Q.code) := by
  rw [rules,holds_both,holds_both]
  refine ⟨guard_true (axis Q) _ _,fun a x => policy_true Q _ _ _ _,?_⟩
  intro x
  obtain ⟨a,h⟩ := cofinal Q large x
  rw [holds_someN]
  exact ⟨a,(under_iff Q _ _ _ _).mpr ((to_mark Q a x).mpr h)⟩

def checked := both (rules (formula Q) Q.code) (formula Q)

theorem checked_iff (x y) : rel (checked Q) x y ↔ Earlier Q x y := by
  unfold rel checked
  rw [holds_both,and_iff_right (rules_true Q large _ _)]
  exact formula_iff Q x y

def presentation (h : Unbounded Q) : Presentation where
  code := checked Q
  arith := ⟨⟨rules_arith (arith Q) Q.arith,arith Q,trivial⟩,trivial⟩
  proof := least_checked (arith Q) Q.arith Q.proof
  recursive := Scan.equivalent (recursive Q) (fun t => (checked_iff Q h t.1 t.2).symm)
  linear x y := by rw [checked_iff Q h,checked_iff Q h];exact (strict Q).linear x y
  trans := by
    intro x y z
    rw [checked_iff Q h,checked_iff Q h,checked_iff Q h]
    exact (strict Q).trans

theorem order_eq : (presentation Q large).earlier = Earlier Q :=
  funext fun i => funext fun j => propext (checked_iff Q large i j)

end Googology.Z2.EpsilonOrder
