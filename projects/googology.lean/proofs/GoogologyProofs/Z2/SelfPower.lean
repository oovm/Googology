import GoogologyProofs.Z2.TableSearch

namespace Googology.Z2.Hereditary
open Formula Extend Radix SelfOrder Digits

def axis : Axis where
  code := formula
  arith := arith
  strict := by
    constructor
    · intro i j;rw [formula_iff,formula_iff];exact linear i j
    · intro i j k;rw [formula_iff,formula_iff,formula_iff];exact trans
    · intro i;rw [formula_iff];exact (tower (i+i+1)).wf.irrefl.irrefl i

theorem compare_iff (x y) : Compare axis x y ↔ Earlier x y := by
  rw [unfold_order]
  simp only [Compare,Pivot,Axis.earlier,show axis.code = formula from rfl,formula_iff,Lift]

theorem no_prior (y) : ¬Earlier y 0 := by
  rw [unfold_order]
  rintro (⟨i,h,_⟩ | ⟨_,h⟩)
  · simp [digit] at h
  · omega

theorem bound (x : ℕ) (h : ¬∀ y, ¬Earlier y x) : ∃ i, i < x ∧ ∀ y, ¬Far axis i y x := by
  by_cases e : ∃ i, True ∧ 0 < digit x i
  · obtain ⟨i,_,p,m⟩ := max_pos axis x _ e
    have l : i < x := by by_contra g;rw [outside le_rfl g] at p;omega
    exact ⟨i,l,fun _ ⟨j,g,b,_⟩ => m j trivial (Nat.zero_lt_of_lt b) g⟩
  · have l : x ≠ 0 := by rintro rfl;exact h no_prior
    exact ⟨0,Nat.pos_of_ne_zero l,fun _ ⟨j,_,b,_⟩ => e ⟨j,trivial,Nat.zero_lt_of_lt b⟩⟩

theorem laws_true (env S) : holds env S (laws formula) := by
  rw [laws,holds_both,holds_both]
  refine ⟨guard_true axis env S,?_,?_⟩
  · intro x y
    rw [holds,rel_iff arith,formula_iff,Radix.code,holds_both]
    exact fun h => ⟨guard_true axis _ _,(raw_iff axis _ _ _ _).mpr ((compare_iff _ _).mpr h)⟩
  · change holds env S (all (cap axis.code (v 0)))
    simp only [cap,emptyAt,holds_someN,holds_both,holds_neg,holds,ceilingF,far_iff axis,
      Product.pair_holds axis.arith,eval_shift,Term.eval,v,push]
    simp only [show axis.code = formula from rfl,formula_iff]
    exact bound

theorem checked_iff (x y) : rel (checked formula) x y ↔ Earlier x y := by
  unfold rel checked
  rw [holds_both,and_iff_right (laws_true _ _)]
  exact formula_iff x y

def presentation : Presentation where
  code := checked formula
  arith := checked_arith arith
  proof := least_checked arith
  recursive := Scan.equivalent recursive (fun t => (checked_iff t.1 t.2).symm)
  linear x y := by rw [checked_iff,checked_iff];exact linear x y
  trans := by
    intro x y z
    rw [checked_iff,checked_iff,checked_iff]
    exact trans

theorem self_power : presentation.earlier = presentation.omegaPower.earlier := by
  funext x y
  apply propext
  rw [← lift_iff]
  have e : presentation.earlier = Earlier := funext fun i => funext fun j => propext (checked_iff i j)
  rw [e]
  exact unfold_order x y

theorem fixed : Ordinal.omega0 ^ presentation.height = presentation.height := by
  rw [← Presentation.power_height]
  exact Ordinal.type_eq.mpr ⟨⟨Equiv.refl _,fun {x y} => by
    change presentation.earlier x y ↔ presentation.omegaPower.earlier x y
    rw [self_power]⟩⟩

end Googology.Z2.Hereditary
