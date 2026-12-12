import GoogologyProofs.Z2.RadixInduction

namespace Googology.Z2
open Ordinal Digits

namespace Presentation

variable (P : Presentation)

/-- An actual presentation on all natural addresses, with a finite derivation. -/
def omegaPower : Presentation where
  code := Radix.code P.code
  arith := Radix.code_arith P.arith
  proof := Radix.least_power P.arith P.proof
  recursive := Scan.equivalent (Digits.recursive P) (fun t => (Radix.relation P t.1 t.2).symm)
  linear x y := by
    rw [Radix.relation,Radix.relation]
    exact trichotomous_of (Address P) x y
  trans := by
    intro x y z
    rw [Radix.relation,Radix.relation,Radix.relation]
    exact fun h k => _root_.trans h k

theorem power_order : P.omegaPower.earlier = Address P :=
  funext fun x => funext fun y => propext (Radix.relation P x y)

theorem power_paths : P.omegaPower.machine.Steps = Address P :=
  P.omegaPower.paths.trans P.power_order

theorem power_height : P.omegaPower.height = ω ^ P.height := by
  have e : P.omegaPower.earlier ≃r Address P :=
    ⟨Equiv.refl _,fun {x y} => (Radix.relation P x y).symm⟩
  exact (type_eq.mpr ⟨e⟩).trans (address_height P)

end Presentation

theorem opow_closed {α : Ordinal.{0}} (h : α < pto) : ω ^ α < pto := by
  obtain ⟨P,l⟩ := lt_pto.mp h
  have k := P.omegaPower.height_lt
  rw [P.power_height] at k
  exact ((isNormal_opow one_lt_omega0).strictMono l).trans k

theorem pto_fixed : ω ^ pto = pto :=
  le_antisymm ((opow_le_of_isSuccLimit omega0_pos.ne' pto_limit).mpr
    (fun _ h => (opow_closed h).le)) ((isNormal_opow one_lt_omega0).strictMono.le_apply)

theorem epsilon_lower : ε₀ ≤ pto := epsilon_zero_le_of_omega0_opow_le pto_fixed.le

end Googology.Z2
