import GoogologyProofs.Order.Calibration
import GoogologyProofs.Normal

noncomputable section
namespace Googology
open Ordinal
open scoped Ordinal

namespace Cantor

theorem below_epsilon (t : Term) : denote t < ε₀ := by
  induction t with
  | zero => exact epsilon_pos _
  | cons a b ha hb =>
    have add := isPrincipal_add_omega0_opow (ε₀ : Ordinal.{0})
    rw [omega0_opow_epsilon] at add
    apply add _ hb
    simpa only [veblen_zero_apply, omega0_opow_epsilon] using veblen_right_strictMono 0 ha

theorem represent (a : Ordinal.{0}) (h : a < ε₀) :
    ∃ t, Normal t ∧ denote t = a ∧ ∀ e s, t = .cons e s → denote e = log ω a := by
  induction a using (wellFounded_lt (α := Ordinal.{0})).induction with
  | h a ih =>
    by_cases hz : a = 0
    · subst a
      exact ⟨.zero, .zero, rfl, by intros; contradiction⟩
    have l := opow_log_le_self ω hz
    have e : log ω a < a := by
      apply lt_of_le_of_ne (log_le_self _ _)
      intro eq
      rw [eq] at l
      exact h.not_ge (epsilon_zero_le_of_omega0_opow_le l)
    have f := sub_omega0_opow_log_lt hz
    obtain ⟨x, hx, dx, _⟩ := ih _ e (e.trans h)
    obtain ⟨s, hs, ds, head⟩ := ih _ f (f.trans h)
    refine ⟨.cons x s, ?_, by rw [denote, dx, ds, Ordinal.add_sub_cancel_of_le l], ?_⟩
    · cases s with
      | zero => exact .single hx
      | cons y t =>
        have hy : Normal y := by cases hs <;> assumption
        have le : denote y ≤ denote x := by
          rw [head y t rfl, dx]
          exact log_mono_right ω f.le
        apply Normal.more hx hs
        rcases trichotomy hy hx with u | u | u
        · exact .inr u
        · exact .inl u
        · exact (le.not_gt (sound u)).elim
    · rintro _ _ eq
      cases eq
      exact dx

abbrev Form := {t // Normal t}
def Before (a b : Form) := Less a.val b.val
instance : IsWellOrder Form Before := wellOrdered

theorem calibration : Calibration Before (fun a => denote a.val) ε₀ where
  compare a b := less_iff a.property b.property
  below a := below_epsilon a.val
  covers x h := by
    obtain ⟨a, ha, e, _⟩ := represent x h
    exact ⟨⟨a, ha⟩, e⟩

theorem orderType : type Before = ε₀ := calibration.orderType

end Cantor

namespace Veblen

theorem below_gamma (t : Term) : denote t < Γ₀ := by
  induction t with
  | zero => exact gamma_pos
  | phi i a hi ha =>
    exact (veblen_lt_veblen_iff.mpr (.inr (.inl
      ⟨hi, ha.trans_eq (veblen_gamma_zero 0).symm⟩))).trans_eq (veblen_gamma_zero 0)
  | sum a b ha hb =>
    obtain ⟨x, hx⟩ := veblen_mem_range_opow (Γ₀ : Ordinal.{0}) 0
    rw [veblen_gamma_zero] at hx
    change ω ^ x = Γ₀ at hx
    have add := isPrincipal_add_omega0_opow x
    rw [hx] at add
    exact add ha hb

-- To construct a principal normal form we must compare its argument
-- with the new principal *before* we know that the principal is normal.
private theorem belowNew {t i a : Term} (ht : Normal t) (hi : Normal i) (ha : Normal a)
    (h : denote t < denote (.phi i a)) : Less t (.phi i a) := by
  induction ht with
  | zero => exact .zero
  | @principal j b hj hb g _ ih =>
    rcases veblen_lt_veblen_iff.mp h with ⟨eq, l⟩ | ⟨l, u⟩ | ⟨l, u⟩
    · rcases trichotomy hj hi with lt | rfl | gt
      · exact ((sound lt).ne eq).elim
      · exact .sameIndex ((less_iff hb ha).mpr l)
      · exact ((sound gt).ne eq.symm).elim
    · exact .lowerIndex ((less_iff hj hi).mpr l) (ih u)
    · exact .higherIndex ((less_iff hi hj).mpr l)
        ((less_iff (.principal hj hb g) ha).mpr u)
  | more _ _ _ _ ih it =>
    exact .belowPhi (ih (lt_of_le_of_lt le_self_add h)) (it (lt_of_le_of_lt le_add_self h))

private theorem leadNormal {s : Term} (hs : Normal s) : Normal (leading s) := by
  cases hs with
  | zero => exact .zero
  | principal hi ha g => exact .principal hi ha g
  | more h => exact h

theorem represent (a : Ordinal.{0}) (h : a < Γ₀) :
    ∃ t, Normal t ∧ denote t = a ∧ denote (leading t) ≤ ω ^ log ω a := by
  induction a using (wellFounded_lt (α := Ordinal.{0})).induction with
  | h a ih =>
    by_cases hz : a = 0
    · subst a
      exact ⟨.zero, .zero, rfl, zero_le⟩
    let p := log ω a
    have l : ω ^ p ≤ a := opow_log_le_self ω hz
    have lt : invVeblen₁ p < a := by
      have le := (invVeblen₁_le p).trans (log_le_self ω a)
      apply lt_of_le_of_ne le
      intro he
      have bad : veblen a 0 ≤ a := by
        conv => lhs; arg 1; rw [← he]
        exact (veblen_right_strictMono _).monotone zero_le |>.trans
          ((veblen_invVeblen₁_invVeblen₂ p).le.trans l)
      exact h.not_ge (gamma_zero_le_of_veblen_le bad)
    have u := (invVeblen₂_lt p).trans_le l
    obtain ⟨i, hi, di, _⟩ := ih _ lt (lt.trans h)
    obtain ⟨x, hx, dx, _⟩ := ih _ u (u.trans h)
    have dp : denote (.phi i x) = ω ^ p := by
      rw [denote, di, dx, veblen_invVeblen₁_invVeblen₂]
    have hp := Normal.principal hi hx (belowNew hx hi hx (by rw [dx, dp]; exact invVeblen₂_lt p))
    rcases l.eq_or_lt with eq | strict
    · exact ⟨_, hp, dp.trans eq, dp.le⟩
    have f : a - ω ^ p < a := sub_omega0_opow_log_lt hz
    obtain ⟨s, hs, ds, head⟩ := ih _ f (f.trans h)
    have de : denote (.sum (.phi i x) s) = a := by
      rw [denote, dp, ds, Ordinal.add_sub_cancel_of_le l]
    have nz : s ≠ .zero := by
      rintro rfl
      rw [denote, dp, denote, add_zero] at de
      exact strict.ne de
    have headLe : denote (leading s) ≤ denote (.phi i x) := by
      rw [dp]
      refine head.trans ?_
      simpa only [veblen_zero_apply] using
        (veblen_right_strictMono 0).monotone (log_mono_right ω f.le)
    refine ⟨_, .more hp hs nz ?_, de, dp.le⟩
    rcases trichotomy (leadNormal hs) hp with u | u | u
    · exact .inr u
    · exact .inl u
    · exact (headLe.not_gt (sound u)).elim

abbrev Form := {t // Normal t}
def Before (a b : Form) := Less a.val b.val
instance : IsWellOrder Form Before := wellOrdered

theorem calibration : Calibration Before (fun a => denote a.val) Γ₀ where
  compare a b := less_iff a.property b.property
  below a := below_gamma a.val
  covers x h := by
    obtain ⟨a, ha, e, _⟩ := represent x h
    exact ⟨⟨a, ha⟩, e⟩

theorem orderType : type Before = Γ₀ := calibration.orderType

end Veblen

theorem cantor_lt_veblen : type Cantor.Before < type Veblen.Before := by
  rw [Cantor.orderType, Veblen.orderType]
  exact epsilon_zero_lt_gamma 0

end Googology
