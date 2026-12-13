import GoogologyProofs.Z2.EpsilonUpper

noncomputable section
namespace Googology.Z2.EpsilonOrder
open Ordinal Digits Y.One.Prime
open Seeded (Base)

variable (Q : Presentation) (u : Unbounded Q)

theorem label_exact (a : ℕ) : label Q u a = epsilon (typein Q.earlier a) := by
  induction a using Q.wf.induction with
  | h a ih =>
    refine le_antisymm (le_of_not_gt ?_) (label_lower Q u a)
    intro l
    let P := presentation Q u
    let α := typein Q.earlier a
    have lim : Order.IsSuccLimit (epsilon α) := by
      simpa only [omega0_opow_epsilon] using
        isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos α).ne'
    have mult := isPrincipal_mul_omega0_opow_opow (epsilon α)
    simp only [omega0_opow_epsilon] at mult
    have small (x : ℕ) (e : Cut Q a x) : typein P.earlier x < epsilon α := by
      induction x using Nat.strongRecOn with
      | ind x prev =>
        by_cases b : Base x
        · have g := (cut_base Q a b).mp e
          have h := (ih _ g).trans_lt (normal_epsilon.strictMono ((typein_lt_typein _).mpr g))
          unfold label at h
          rw [← as_mark b] at h
          exact h
        · have below : Below P (epsilon α) (vector x) := by
            intro i high
            rw [vector,ite_eq_right b]
            by_cases t : i < x
            · have z : digit x i = 0 := Nat.eq_zero_of_not_pos (fun k =>
                (prev i t ((cut_digit Q a b).mp e i k)).not_ge high)
              rw [z,Nat.mul_zero]
            · rw [Hereditary.outside le_rfl t,Nat.mul_zero]
          let v : Slice P (epsilon α) := ⟨vector x,vector_support _,below⟩
          obtain ⟨c,k,h⟩ := Digits.bounded lim v
          have le : c ≤ P.height := (k.trans (l.trans (typein_lt_type _ _))).le
          exact (restrict_rank Q u (x := x) le h).trans_lt
            (mult (omega0_lt_epsilon _) (isPrincipal_opow_epsilon _ (omega0_lt_epsilon _) k))
    obtain ⟨x,h⟩ := typein_surj P.earlier (l.trans (typein_lt_type _ _))
    exact (small x ((rank_cut Q u).mp (h.trans_lt l))).ne h

theorem labels_cofinal : (⨆ a, label Q u a) = (presentation Q u).height := by
  refine le_antisymm (Ordinal.iSup_le fun i => (typein_lt_type _ _).le) (le_of_not_gt ?_)
  intro h
  obtain ⟨x,e⟩ := typein_surj (presentation Q u).earlier h
  obtain ⟨a,k⟩ := cofinal Q u x
  exact ((rank_cut Q u).mpr k).not_ge ((Ordinal.le_iSup (label Q u) a).trans_eq e.symm)

theorem input_cofinal (h : Unbounded Q) : (⨆ a, typein Q.earlier a) = Q.height := by
  refine le_antisymm (Ordinal.iSup_le fun i => (typein_lt_type _ _).le) (le_of_not_gt ?_)
  intro l
  obtain ⟨x,e⟩ := typein_surj Q.earlier l
  obtain ⟨y,t⟩ := h x
  exact ((typein_lt_typein _).mpr t).not_ge
    ((Ordinal.le_iSup (typein Q.earlier) y).trans_eq e.symm)

theorem height : (presentation Q u).height = epsilon Q.height := by
  have cont : epsilon (⨆ a, typein Q.earlier a) = ⨆ a, epsilon (typein Q.earlier a) :=
    normal_epsilon.leftOrdContinuous.map_ciSup bddAbove_of_small
  rw [input_cofinal Q u] at cont
  rw [← labels_cofinal,cont]
  exact congrArg iSup (funext (label_exact Q u))

end Googology.Z2.EpsilonOrder
