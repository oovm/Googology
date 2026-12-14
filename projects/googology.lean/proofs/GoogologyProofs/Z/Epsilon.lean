import GoogologyProofs.Z.Embed
import GoogologyProofs.Z.Readback
import GoogologyProofs.Z.Exact

noncomputable section
namespace Googology.Z
open Ordinal Z2 Arithmetic
open scoped Ordinal

namespace First
/-- The bound is obtained from the proof, without a bound on the
    complexity of an algorithm deciding the presented comparison. -/
theorem proof_bound (P : Presentation) (h : TI P.code) : P.height < ε₀ := by
  obtain ⟨n,α,l,d⟩ := Omega.embed h
  obtain ⟨β,b,e⟩ := (d (fun _ => 0)).eliminate l
  exact (Omega.readback P _ e).trans_lt
    (((isNormal_opow one_lt_omega0).strictMono b).trans_eq (omega0_opow_epsilon _))

theorem epsilon_upper : finitePTO 1 ≤ ε₀ := by
  apply le_of_not_gt
  intro l
  obtain ⟨P,h,g⟩ := below l
  exact (proof_bound P h).not_ge g.le

theorem first_pto : finitePTO 1 = ε₀ := le_antisymm epsilon_upper epsilon_lower
end First

theorem Trial.two_epsilon :
    Trial.zmsRank (.finite 2) = ε₀ ∧ Trial.zssRank [1,2] = ε₀ :=
  Trial.finite_ranks (Trial.two_exact.trans First.first_pto)

end Googology.Z
