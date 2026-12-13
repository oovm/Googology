import GoogologyProofs.Z2.SeedHeight

namespace Googology.Z2
open Ordinal Digits Y.One.Prime

namespace Presentation
variable (P : Presentation)

/-- The omega power puts address zero first, preserving every epsilon
upper bound. The seeded construction then reaches the next fixed point. -/
def nextEpsilon := Seeded.presentation P.omegaPower (Seeded.power_first P)

theorem next_fixed : ω ^ P.nextEpsilon.height = P.nextEpsilon.height :=
  Seeded.fixed _ _

theorem next_above : P.height < P.nextEpsilon.height := by
  have h : P.height ≤ P.omegaPower.height := by
    rw [power_height]
    exact (isNormal_opow one_lt_omega0).strictMono.le_apply
  exact h.trans_lt (Seeded.above _ _)

theorem next_le {a : O} : P.nextEpsilon.height ≤ epsilon a ↔ P.height < epsilon a := by
  refine ⟨fun l => P.next_above.trans_le l,fun l => Seeded.least _ _ ?_⟩
  rw [P.power_height]
  exact isPrincipal_opow_epsilon _ (omega0_lt_epsilon _) l

theorem next_exact {a : O} (e : P.height = epsilon a) :
    P.nextEpsilon.height = epsilon (Order.succ a) := by
  apply le_antisymm
  · exact P.next_le.mpr (e.trans_lt (normal_epsilon.strictMono (Order.lt_succ _)))
  · obtain ⟨b,h⟩ := mem_range_epsilon.mpr P.next_fixed
    have l : epsilon a < epsilon b := e.symm.trans_lt (P.next_above.trans_eq h.symm)
    exact (normal_epsilon.strictMono.monotone
      (Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp l))).trans_eq h

def iterateEpsilon : ℕ → Presentation
  | 0 => P
  | n+1 => (iterateEpsilon n).nextEpsilon

theorem iterate_exact {a : O} (e : P.height = epsilon a) (n : ℕ) :
    (P.iterateEpsilon n).height = epsilon (a+n) := by
  induction n with
  | zero => simp [iterateEpsilon,e]
  | succ n ih =>
    rw [iterateEpsilon,next_exact _ ih,Order.succ_eq_add_one,Nat.cast_succ,add_assoc]

end Presentation

theorem finite_epsilon (n : ℕ) :
    (Hereditary.presentation.iterateEpsilon n).height = epsilon n := by
  simpa using Hereditary.presentation.iterate_exact (a := 0) Hereditary.height n

theorem epsilon_lt_pto (n : ℕ) : epsilon n < pto :=
  (finite_epsilon n).symm.trans_lt (Presentation.height_lt _)

theorem index_limit : Order.IsSuccLimit ptoIndex := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨?_,Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  · have l : epsilon 0 < epsilon ptoIndex := Hereditary.strict_lower.trans_eq epsilon_pto.symm
    exact (normal_epsilon.strictMono.lt_iff_lt.mp l).ne'
  intro a l
  obtain ⟨P,h⟩ := lt_pto.mp ((normal_epsilon.strictMono l).trans_eq epsilon_pto)
  obtain ⟨b,e⟩ := mem_range_epsilon.mpr P.next_fixed
  have left := normal_epsilon.strictMono.lt_iff_lt.mp ((h.trans P.next_above).trans_eq e.symm)
  have right := normal_epsilon.strictMono.lt_iff_lt.mp
    (e.trans_lt (P.nextEpsilon.height_lt.trans_eq epsilon_pto.symm))
  exact (Order.succ_le_iff.mpr left).trans_lt right

theorem omega_lower : epsilon ω ≤ pto := by
  rw [← iSup_natCast,normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small]
  exact Ordinal.iSup_le fun n => (epsilon_lt_pto n).le

theorem cofinal_next : (⨆ P : Presentation, P.nextEpsilon.height) = pto := by
  apply le_antisymm (Ordinal.iSup_le fun P => height_le _)
  exact Ordinal.iSup_le fun P => P.next_above.le.trans
    (Ordinal.le_iSup (fun Q : Presentation => Q.nextEpsilon.height) P)

end Googology.Z2
