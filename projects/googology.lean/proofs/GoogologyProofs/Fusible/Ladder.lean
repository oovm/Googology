module

public import GoogologyProofs.Fusible.Points
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The entire initial segment of the balanced weighted set is a geometric ladder. -/

@[expose] public noncomputable section
namespace Googology.Fusible.Weighted

variable {a k r x : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r) (bal : r*(1+k) = 1)

def rung (a r : ℝ) (n : ℕ) := a - a*r^n

include ha hr in
theorem rung_lt (n : ℕ) : rung a r n < a := by
  unfold rung
  exact sub_lt_self _ (mul_pos ha (pow_pos hr n))

include hk hr bal in
theorem ratio_lt : r < 1 := by linarith [mul_pos hr hk]

include ha hk hr bal in
theorem rung_nonneg (n : ℕ) : 0 ≤ rung a r n := by
  unfold rung
  have le := pow_le_one₀ hr.le (ratio_lt hk hr bal).le (n := n)
  exact sub_nonneg.mpr (mul_le_of_le_one_right ha.le le)

include bal in
theorem rung_step (n : ℕ) : rung a r n + value ha hk hr (rung a r n) = rung a r (n+1) := by
  induction n with
  | zero =>
    have e := (first ha hk hr (x := 0) le_rfl ha (by simpa using mul_pos hk ha))
    simp only [rung, Nat.zero_add, pow_zero, pow_one, mul_one, sub_self, e]
    linarith [congrArg (fun t : ℝ => a*t) bal]
  | succ n ih =>
    have prev : rung a r (n+1) - k * -(rung a r (n+1) - a) = rung a r n := by
      unfold rung
      rw [pow_succ]
      linarith [congrArg (fun t : ℝ => a*r^n*t) bal]
    rw [step ha hk hr (rung_nonneg ha hk hr bal _),
      neg ha hk hr (sub_neg.mpr (rung_lt ha hr _)),prev]
    rw [show value ha hk hr (rung a r n) = rung a r (n+1) - rung a r n by linarith]
    unfold rung; rw [pow_succ _ (n+1),pow_succ]; ring

include bal in
theorem rung_mem (n : ℕ) : rung a r n ∈ points ha hk hr := by
  cases n with
  | zero => simpa [rung] using zero_mem ha hk hr
  | succ n => rw [← rung_step ha hk hr bal]; exact (successor_spec ha hk hr bal _).1.1

include ha hk hr bal in
theorem rung_between (hx : x < a) : ∃ n, x < rung a r n := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hx) ha) (ratio_lt hk hr bal)
  exact ⟨n,by unfold rung; linarith [(lt_div_iff₀ ha).mp hn]⟩

include bal in
theorem initial (hx : x < a) : x ∈ points ha hk hr ↔ ∃ n, x = rung a r n := by
  refine ⟨fun m => ?_,by rintro ⟨n,rfl⟩; exact rung_mem ha hk hr bal n⟩
  have e := rung_between ha hk hr bal hx
  have p := Nat.find_spec e
  cases h : Nat.find e with
  | zero => rw [h] at p; simp [rung] at p; exact ((nonneg ha hk hr m).not_gt p).elim
  | succ n =>
    rw [h] at p
    have le : rung a r n ≤ x := le_of_not_gt (Nat.find_min e (show n < Nat.find e by omega))
    refine ⟨n,le_antisymm (le_of_not_gt fun lt => ?_) le⟩
    rw [← rung_step ha hk hr bal n] at p
    exact p.not_ge (m _ lt)

include bal in
theorem first_limit : a ∈ points ha hk hr ∧ ∀ t < a, ∃ z ∈ points ha hk hr, t < z ∧ z < a := by
  have approach : ∀ t < a, ∃ z ∈ points ha hk hr, t < z ∧ z < a := by
    intro t ht
    obtain ⟨n,hn⟩ := rung_between ha hk hr bal ht
    exact ⟨_,rung_mem ha hk hr bal n,hn,rung_lt ha hr _⟩
  refine ⟨?_,approach⟩
  intro t ht
  obtain ⟨z,m,tz,za⟩ := approach t ht
  exact (m _ tz).trans za.le

end Googology.Fusible.Weighted
