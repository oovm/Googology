import GoogologyProofs.Z2.EpsilonHeight
import GoogologyProofs.Z2.FiniteCuts

namespace Googology.Z2
open Ordinal EpsilonOrder Y.One.Prime

theorem natural_unbounded : Unbounded Natural.presentation := fun i => ⟨i+1,Nat.lt_succ_self i⟩

def omegaStage := EpsilonOrder.presentation Natural.presentation natural_unbounded

theorem omega_exact : omegaStage.height = epsilon ω := by
  rw [omegaStage,EpsilonOrder.height,Natural.height]

theorem omega_strict : epsilon ω < pto := omega_exact.symm.trans_lt omegaStage.height_lt

theorem marker_height (i : ℕ) : typein omegaStage.earlier (mark i) = (finiteStage i).height := by
  change label Natural.presentation natural_unbounded i = _
  rw [label_exact,← Natural.presentation.exact_rank,Natural.rank,finiteStage,finite_epsilon]

theorem unbounded_of_limit (P : Presentation) (l : Order.IsSuccLimit P.height) :
    Unbounded P := by
  intro i
  have g := Order.isSuccPrelimit_iff_succ_lt.mp l.isSuccPrelimit
    _ (typein_lt_type P.earlier i)
  obtain ⟨j,h⟩ := typein_surj P.earlier g
  exact ⟨j,(typein_lt_typein _).mp ((Order.lt_succ _).trans_eq h.symm)⟩

theorem power_unbounded (P : Presentation) : Unbounded P.omegaPower := by
  apply unbounded_of_limit
  rw [P.power_height]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (omega0_pos.trans_le (Digits.infinite_height P)).ne'

theorem epsilon_closed {a : Ordinal.{0}} (h : a < pto) : epsilon a < pto := by
  obtain ⟨P,l⟩ := lt_pto.mp h
  have e : P.height ≤ P.omegaPower.height := by
    rw [P.power_height]
    exact (isNormal_opow one_lt_omega0).strictMono.le_apply
  have t := (EpsilonOrder.presentation P.omegaPower (power_unbounded P)).height_lt
  rw [EpsilonOrder.height] at t
  exact (normal_epsilon.strictMono (l.trans_le e)).trans t

theorem epsilon_fixed : epsilon pto = pto := by
  let _ : Nonempty Presentation := ⟨Natural.presentation⟩
  have cont : epsilon pto = ⨆ P : Presentation, epsilon P.height :=
    normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
  exact le_antisymm (cont.trans_le (Ordinal.iSup_le fun P => (epsilon_closed P.height_lt).le))
    normal_epsilon.strictMono.le_apply

theorem zeta_lower : veblen 2 0 ≤ pto := by
  have h : pto ∈ Set.range (veblen (1+1)) := by
    rw [veblen_add_one,mem_range_deriv (isNormal_veblen 1)]
    exact epsilon_fixed
  obtain ⟨a,e⟩ := h
  rw [show (2 : Ordinal.{0}) = 1+1 from one_add_one_eq_two.symm]
  exact ((veblen_right_strictMono _).monotone (show 0 ≤ a from zero_le)).trans_eq e

theorem pto_index_eq : ptoIndex = pto :=
  normal_epsilon.strictMono.injective (epsilon_pto.trans epsilon_fixed.symm)

theorem index_comparison : type Y.Zero.Native.Earlier = pto ↔ zeroIndex = pto := by
  rw [same_index,pto_index_eq]

theorem index_lower_iff : type Y.Zero.Native.Earlier ≤ pto ↔
    ∀ h, ∃ P : Presentation, epsilonIndex h < P.height := by
  have lower : type Y.Zero.Native.Earlier ≤ pto ↔ zeroIndex ≤ pto := by
    conv => lhs; rw [← epsilon_zero_type]; rhs; rw [← epsilon_fixed]
    exact normal_epsilon.strictMono.le_iff_le
  rw [lower]
  constructor
  · intro l h
    exact lt_pto.mp ((index_strict (Nat.lt_succ_self h)).trans_le
      ((Ordinal.le_iSup epsilonIndex (h+1)).trans l))
  · intro f
    exact Ordinal.iSup_le fun h => (lt_pto.mpr (f h)).le

theorem index_upper_iff : pto ≤ type Y.Zero.Native.Earlier ↔
    ∀ P : Presentation, ∃ h, P.height < epsilonIndex h := by
  have upper : pto ≤ type Y.Zero.Native.Earlier ↔ pto ≤ zeroIndex := by
    conv => lhs; rw [← epsilon_zero_type]; lhs; rw [← epsilon_fixed]
    exact normal_epsilon.strictMono.le_iff_le
  rw [upper]
  exact ⟨fun e P => Ordinal.lt_iSup_iff.mp (P.height_lt.trans_le e),
    fun f => Ordinal.iSup_le fun P => (Ordinal.lt_iSup_iff.mpr (f P)).le⟩

end Googology.Z2
