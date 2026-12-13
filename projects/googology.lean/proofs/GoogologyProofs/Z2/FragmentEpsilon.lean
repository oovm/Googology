import GoogologyProofs.Z2.FragmentTower
import GoogologyProofs.Z2.OmegaMatch

noncomputable section
namespace Googology.Z2.Fragment
open Ordinal EpsilonOrder BM4 Y.One.Prime

variable {n : ℕ} {a : Ordinal.{0}}

def enumerate (P : Certified (n+1)) (u : Unbounded P.val) : Certified (n+1) :=
  ⟨EpsilonOrder.presentation P.val u,least_at (arith P.val) P.val.arith P.property⟩

theorem enum_height (P : Certified (n+1)) (u : Unbounded P.val) :
    (enumerate P u).val.height = epsilon P.val.height := EpsilonOrder.height P.val u

theorem enum_address (P : Certified (n+1)) (u : Unbounded P.val) (i : ℕ) :
    (enumerate P u).val.machine.ordinalRank (enumerate P u).val.terminates (mark i) =
      epsilon (P.val.machine.ordinalRank P.val.terminates i) := by
  rw [Presentation.exact_rank,P.val.exact_rank]
  exact label_exact P.val u i

theorem omega_certified : Proof 1 (least omegaStage.code) :=
  least_at (arith Natural.presentation) Natural.presentation.arith NatOrder.least_nat

theorem omega_below : epsilon ω < bound 1 :=
  omega_exact.symm.trans_lt (strict_height (n := 1) ⟨omegaStage,omega_certified⟩)

/-- A power presentation has no last point, even when the input does. -/
theorem epsilon_closed (h : a < bound (n+1)) : epsilon a < bound (n+1) := by
  obtain ⟨P,d,l⟩ := lt_bound.mp h
  have e : P.height ≤ P.omegaPower.height := by
    rw [P.power_height]
    exact (isNormal_opow one_lt_omega0).strictMono.le_apply
  have t : epsilon P.omegaPower.height < bound (n+1) :=
    (EpsilonOrder.height P.omegaPower (power_unbounded P)).symm.trans_lt
      (strict_height (enumerate (power (n := n+1) ⟨P,d⟩) (power_unbounded P)))
  exact (normal_epsilon.strictMono (l.trans_le e)).trans t

theorem epsilon_fixed (n : ℕ) : epsilon (bound (n+1)) = bound (n+1) := by
  let _ : Nonempty (Certified (n+1)) := ⟨naturalOrder _⟩
  have cont : epsilon (bound (n+1)) =
      ⨆ P : Certified (n+1), epsilon P.val.height :=
    normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
  exact le_antisymm (cont.trans_le (Ordinal.iSup_le fun P => (epsilon_closed (strict_height P)).le))
    normal_epsilon.strictMono.le_apply

theorem zeta_lower (n : ℕ) : veblen 2 0 ≤ bound (n+1) := by
  have h : bound (n+1) ∈ Set.range (veblen (1+1)) := by
    rw [veblen_add_one,mem_range_deriv (isNormal_veblen 1)]
    exact epsilon_fixed n
  obtain ⟨a,e⟩ := h
  rw [show (2 : Ordinal.{0}) = 1+1 from one_add_one_eq_two.symm]
  exact ((veblen_right_strictMono _).monotone (show 0 ≤ a from zero_le)).trans_eq e

theorem row_index_lower : rowType (n+2) ≤ bound (n+1) ↔ epsilonIndex (n+1) ≤ bound (n+1) := by
  conv => lhs; rw [← epsilon_height]; rhs; rw [← epsilon_fixed]
  exact normal_epsilon.strictMono.le_iff_le

theorem row_index_upper : bound (n+1) ≤ rowType (n+2) ↔ bound (n+1) ≤ epsilonIndex (n+1) := by
  conv => lhs; rw [← epsilon_height]; lhs; rw [← epsilon_fixed]
  exact normal_epsilon.strictMono.le_iff_le

theorem row_index_eq : bound (n+1) = rowType (n+2) ↔ bound (n+1) = epsilonIndex (n+1) := by
  rw [le_antisymm_iff,row_index_lower,row_index_upper,le_antisymm_iff]

theorem assemble_indices (first : bound 0 ≤ rowType 1)
    (rest : ∀ n, bound (n+1) = epsilonIndex (n+1)) :
    type Y.Zero.Native.Earlier = pto := by
  apply assemble
  rintro (_|n)
  · exact le_antisymm first first_row
  · exact row_index_eq.mpr (rest n)

end Googology.Z2.Fragment
