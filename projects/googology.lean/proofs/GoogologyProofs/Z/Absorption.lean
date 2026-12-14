import GoogologyProofs.Z.ErrorBound
import GoogologyProofs.Z2.Exponent

noncomputable section
namespace Googology.Z.Trial
open Arithmetic Uniform Ordinal
open scoped Ordinal

theorem finite_mono {n m : Nat} (l : n ≤ m) : finitePTO n ≤ finitePTO m := by
  apply Ordinal.iSup_le
  intro P
  exact Ordinal.le_iSup (fun Q : theory.Entry m => theory.height Q)
    ⟨P.val,P.property.trans l⟩

theorem absorb_above {α : O} (l : ε₀ ≤ α) : (ω : O) * ω + α = α := by
  apply add_eq_right_iff_mul_omega0_le.mpr
  have mult := isPrincipal_mul_omega0_opow_opow (ε₀ : O)
  simp only [omega0_opow_epsilon] at mult
  have h : (ω : O) < ε₀ := omega0_lt_epsilon _
  exact (mult (mult h h) h).le.trans l

theorem absorb (n : Nat) (l : 2 ≤ n) :
    (ω : O) * ω + finitePTO n = finitePTO n :=
  absorb_above (Z2.epsilon_lower.trans (second_pto.ge.trans (finite_mono l)))

theorem higher_iff (n : Nat) (l : 2 ≤ n) :
    height (.finite (n+1)) = finitePTO n ↔ BoundedAt n (finitePTO n) :=
  exact_iff n (absorb n l)

theorem three_iff : height (.finite 3) = Z2.pto ↔ BoundedAt 2 Z2.pto := by
  simpa only [second_pto] using higher_iff 2 le_rfl

theorem limit_iff : height .omega = omegaPTO ↔ ∀ n, BoundedAt n omegaPTO := by
  have ge : ε₀ ≤ omegaPTO := by
    rw [exhausted]
    exact Z2.epsilon_lower.trans (second_pto.ge.trans (Ordinal.le_iSup finitePTO 2))
  constructor
  · intro h n
    apply necessary
    rw [← h,omega_exact]
    exact Ordinal.le_iSup (fun j => height (.finite (j+1))) n
  · intro h
    refine le_antisymm ?_ omega_lower
    rw [omega_exact]
    exact Ordinal.iSup_le fun n => (sufficient (h n)).trans (absorb_above ge).le

end Googology.Z.Trial
