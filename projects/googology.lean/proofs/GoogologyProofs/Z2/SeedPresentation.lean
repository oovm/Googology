import GoogologyProofs.Z2.SeedTable

namespace Googology.Z2.Seeded
open Formula Extend Radix SelfOrder Digits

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

theorem prior {x a : ℕ} (e : Earlier Q x (a*a)) :
    ∃ b, x = b*b ∧ Q.earlier b a := by
  rw [unfold_order,← square,Step] at e
  have u : Base (Nat.pair 0 a) := by simp [Base]
  obtain ⟨h,k⟩ := e.resolve_right (fun t => t.2.1 u)
  have k := k.resolve_left (not_not.mpr u)
  rw [Nat.unpair_pair] at k
  exact ⟨_,unpack_base h,k⟩

variable (first : ∀ y, ¬Q.earlier y 0)
include first

theorem bound (x : ℕ) (h : ¬∀ y, ¬Earlier Q y x) :
    ∃ i, i < x ∧ ∀ y, ¬Far (axis Q) i y x := by
  by_cases e : ∃ i, True ∧ 0 < digit x i
  · obtain ⟨i,_,p,m⟩ := max_pos (axis Q) x _ e
    have l : i < x := by by_contra g;rw [Hereditary.outside le_rfl g] at p;omega
    exact ⟨i,l,fun _ ⟨j,g,b,_⟩ => m j trivial (Nat.zero_lt_of_lt b) g⟩
  · have l : x ≠ 0 := by
      rintro rfl
      apply h
      intro y g
      obtain ⟨b,_,w⟩ := prior Q (a := 0) g
      exact first b w
    exact ⟨0,Nat.pos_of_ne_zero l,fun _ ⟨j,_,b,_⟩ => e ⟨j,trivial,Nat.zero_lt_of_lt b⟩⟩

theorem laws_true (env S) : holds env S (laws (formula Q) Q.code) := by
  rw [laws,holds_both,holds_both,holds_both]
  refine ⟨guard_true (axis Q) env S,?_,?_,?_⟩
  · change holds env S (all (cap (axis Q).code (v 0)))
    simp only [cap,emptyAt,holds_someN,holds_both,holds_neg,holds,ceilingF,far_iff (axis Q),
      Product.pair_holds (axis Q).arith,eval_shift,Term.eval,v,push]
    simp only [show (axis Q).code = formula Q from rfl,formula_iff]
    exact bound Q first
  · simp only [initial,below,sq,holds_someN,holds_both,holds,Product.pair_holds (arith Q),
      Product.pair_holds Q.arith,formula_iff,eval_shift,Term.eval,v,push]
    exact fun _ _ => prior Q
  · intro x y
    rw [holds,rel_iff (arith Q),formula_iff,holds,holds_neg,base,holds_someN]
    intro h no
    rw [unfold_order] at h
    rcases h with ⟨u,_⟩|⟨_,_,l⟩
    · exact ⟨_,unpack_base u⟩
    · apply False.elim (no ?_)
      rw [Radix.code,holds_both]
      exact ⟨guard_true (axis Q) _ _,(raw_iff (axis Q) _ _ _ _).mpr ((compare_iff Q _ _).mpr l)⟩

theorem checked_iff (x y) : rel (checked (formula Q) Q.code) x y ↔ Earlier Q x y := by
  unfold rel checked
  rw [holds_both,and_iff_right (laws_true Q first _ _)]
  exact formula_iff Q x y

def presentation (first : ∀ y, ¬Q.earlier y 0) : Presentation where
  code := checked (formula Q) Q.code
  arith := ⟨⟨laws_arith (arith Q) Q.arith,arith Q,trivial⟩,trivial⟩
  proof := least_checked (arith Q) Q.arith Q.proof
  recursive := Scan.equivalent (recursive Q) (fun t => (checked_iff Q first t.1 t.2).symm)
  linear x y := by rw [checked_iff Q first,checked_iff Q first];exact (strict Q).linear x y
  trans := by
    intro x y z
    rw [checked_iff Q first,checked_iff Q first,checked_iff Q first]
    exact (strict Q).trans

theorem order_eq : (presentation Q first).earlier = Earlier Q :=
  funext fun i => funext fun j => propext (checked_iff Q first i j)

theorem equation (x y) : (presentation Q first).earlier x y ↔
    Step Q (presentation Q first).earlier x y := by
  rw [order_eq]
  exact unfold_order Q x y

omit first in
theorem power_first (y) : ¬Q.omegaPower.earlier y 0 := by
  rw [← Hereditary.lift_iff]
  rintro (⟨i,h,_⟩ | ⟨_,h⟩)
  · simp [digit] at h
  · omega

end Googology.Z2.Seeded
