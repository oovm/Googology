import GoogologyProofs.Z2.FragmentLimit

noncomputable section
namespace Googology.Z2.Fragment
open Ordinal BM4

variable {n : ℕ} {a b : Ordinal.{0}}

def naturalOrder (n : ℕ) : Certified n := ⟨Natural.presentation,NatOrder.least_nat⟩

def product (P Q : Certified n) : Certified n :=
  ⟨P.val.product Q.val,Product.product_at P.val.arith Q.val.arith P.property Q.property⟩

def power (P : Certified n) : Certified n :=
  ⟨P.val.omegaPower,Radix.power_at P.val.arith P.property⟩

theorem product_height (P Q : Certified n) :
    (product P Q).val.height = Q.val.height * P.val.height :=
  P.val.product_height Q.val

theorem power_height (P : Certified n) : (power P).val.height = ω ^ P.val.height :=
  P.val.power_height

theorem strict_height (P : Certified n) : P.val.height < bound n := by
  have h := height_bound (P := (product (naturalOrder n) P).val) (product (naturalOrder n) P).property
  rw [product_height,show (naturalOrder n).val.height = ω from Natural.height] at h
  have l := mul_lt_mul_of_pos_left one_lt_omega0 (omega0_pos.trans_le (Digits.infinite_height P.val))
  rw [mul_one] at l
  exact l.trans_le h

theorem omega_lt (n : ℕ) : ω < bound n :=
  Natural.height.symm.trans_lt (strict_height (naturalOrder n))

theorem limit (n : ℕ) : Order.IsSuccLimit (bound n) := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(omega0_pos.trans (omega_lt n)).ne',
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro c h
  obtain ⟨P,d,l⟩ := lt_bound.mp h
  exact (Order.succ_le_iff.mpr l).trans_lt (strict_height (n := n) ⟨P,d⟩)

theorem mul_closed (ha : a < bound n) (hb : b < bound n) : a*b < bound n := by
  obtain ⟨P,d,l⟩ := lt_bound.mp ha
  obtain ⟨Q,e,u⟩ := lt_bound.mp hb
  have v := strict_height (product (n := n) ⟨Q,e⟩ ⟨P,d⟩)
  rw [product_height] at v
  grw [l.le,u.le]
  exact v

theorem opow_closed (h : a < bound n) : ω ^ a < bound n := by
  obtain ⟨P,d,l⟩ := lt_bound.mp h
  have k := strict_height (power (n := n) ⟨P,d⟩)
  rw [power_height] at k
  exact ((isNormal_opow one_lt_omega0).strictMono l).trans k

theorem fixed (n : ℕ) : ω ^ bound n = bound n :=
  le_antisymm ((opow_le_of_isSuccLimit omega0_pos.ne' (limit n)).mpr
    (fun _ h => (opow_closed h).le)) ((isNormal_opow one_lt_omega0).strictMono.le_apply)

/-- Each fixed tower requires only set-quantifier-free instances,
including both inductions on the digit keys. -/
theorem tower_zero (k : ℕ) : Proof 0 (least (tower k).code) := by
  induction k with
  | zero => exact NatOrder.least_nat
  | succ k ih => exact Radix.power_at (tower k).arith ih

theorem tower_cut (k : ℕ) :
    ∃ P : Certified 0, P.val.height = Cuts.boundary 1 (k+1) :=
  ⟨⟨tower k,tower_zero k⟩,tower_height k⟩

theorem first_row : rowType 1 ≤ bound 0 := by
  rw [← tower_limit]
  exact Ordinal.iSup_le fun k => height_bound (P := tower k) (tower_zero k)

theorem epsilon_lower (n : ℕ) : ε₀ ≤ bound n :=
  OneRow.rowType_one.symm.trans_le (first_row.trans (monotone (Nat.zero_le n)))

theorem one_row_witness (x : Rows 1) :
    ∃ P : Certified 0, ∃ m, P.val.machine.ordinalRank P.val.terminates m = rank x.val := by
  apply witness.mp
  exact (show rank x.val < rowType 1 by
    rw [rowType_rank];exact rank_lt.mpr x.property).trans_le first_row

theorem strict_row_upper : bound n ≤ rowType (n+1) ↔
    ∀ P : Certified n, ∃ d, P.val.height < Cuts.boundary (n+1) d := by
  constructor
  · intro le P
    rw [← Cuts.limit] at le
    exact Ordinal.lt_iSup_iff.mp ((strict_height P).trans_le le)
  · intro h
    rw [← Cuts.limit]
    exact Ordinal.iSup_le fun P : Certified n => (Ordinal.lt_iSup_iff.mpr (h P)).le

end Googology.Z2.Fragment
