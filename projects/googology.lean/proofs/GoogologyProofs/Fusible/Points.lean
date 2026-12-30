module

public import GoogologyProofs.Fusible.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The set of unskipped cuts for the weighted recursion. -/

@[expose] public noncomputable section
namespace Googology.Fusible.Weighted

variable {a k r x : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r)

theorem zero_mem : 0 ∈ points ha hk hr := by
  intro t ht
  rw [neg ha hk hr ht]; simp

theorem nonneg (h : x ∈ points ha hk hr) : 0 ≤ x := by
  by_contra! negx
  have p := h (x-1) (by linarith)
  rw [neg ha hk hr (by linarith)] at p; linarith

theorem closed : IsClosed (points ha hk hr) := by
  apply isClosed_of_closure_subset
  intro x hx t ht
  by_contra! lt
  obtain ⟨y,⟨ty,yl⟩,hy⟩ := mem_closure_iff.mp hx
    (Set.Ioo t (t+value ha hk hr t)) isOpen_Ioo ⟨ht,lt⟩
  exact yl.not_ge (hy t ty)

/-- A descending sequence would eventually enter the positive gap immediately
above its infimum. This argument even applies to the unbalanced cut set. -/
theorem wellFounded : (points ha hk hr).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro s hs h
  have bd : BddBelow (Set.range s) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact nonneg ha hk hr (h i)
  let m := sInf (Set.range s)
  have pos := (eval ha hk hr m).pos hr
  obtain ⟨_,⟨i,rfl⟩,lt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty s)
    (lt_add_of_pos_right m pos)
  have mi : m < s i := lt_of_le_of_lt (csInf_le bd (Set.mem_range_self (i+1)))
    (hs (Nat.lt_succ_self i))
  exact lt.not_ge (h i m mi)

/-- A well-founded gap set can contain limits as well as successors.
At the unit weight and delay we recover the entire tame set, including limits. -/
theorem unit_points : points (a := 1) (k := 1) (r := 1/2) one_pos one_pos (by norm_num) = tame := by
  ext z
  change (∀ t < z, t + value _ _ _ t ≤ z) ↔ z ∈ numbers ∧ ∀ t < z, t + f t ≤ z
  simp_rw [unit_weight]
  change (∀ t < z, t + f t ≤ z) ↔ z ∈ numbers ∧ ∀ t < z, t + f t ≤ z
  refine ⟨fun cut => ⟨?_,cut⟩, And.right⟩
  apply closure_minimal Set.Subset.rfl numbers_closed
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have lo := f_pos (z-ε)
  have hi := cut (z-ε) (by linarith)
  refine ⟨_,tame_mem (z-ε),?_⟩
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

/-- The parameter k can be read back from the first nonzero endpoint. -/
theorem first_point (bal : r*(1+k) = 1) :
    IsLeast {z | z ∈ points ha hk hr ∧ 0 < z} (r*(k*a)) := by
  have s := successor_spec ha hk hr bal 0
  rw [first ha hk hr le_rfl ha (by simpa using mul_pos hk ha)] at s
  simpa using s

/-- The endpoint set is the canonical closed choice: all its points can be
approximated from the left by actual outputs of the successor map. -/
theorem points_eq_closure (bal : r*(1+k) = 1) :
    points ha hk hr = closure (Set.range fun t => t + value ha hk hr t) := by
  apply Set.Subset.antisymm
  · intro z hz
    apply Metric.mem_closure_iff.mpr
    intro ε he
    have lo := (eval ha hk hr (z-ε)).pos hr
    have hi := hz (z-ε) (by linarith)
    refine ⟨_, Set.mem_range_self (z-ε), ?_⟩
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  · apply closure_minimal _ (closed ha hk hr)
    rintro _ ⟨t,rfl⟩
    exact (successor_spec ha hk hr bal t).1.1

end Googology.Fusible.Weighted
