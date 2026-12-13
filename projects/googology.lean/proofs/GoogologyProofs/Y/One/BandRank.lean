import GoogologyProofs.Y.One.BandStep

noncomputable section
namespace Googology.Y.One.Band
open Ordinal Prime Tower

def height (α : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => epsilon α
  | d+1 => epsilon α ^ height α d

def ceiling (α : Ordinal.{0}) := ⨆ d, height α d

variable (α : Ordinal.{0})

theorem high : 1 < epsilon α := one_lt_omega0.trans (omega0_lt_epsilon α)

theorem fixed : (epsilon α) ^ ceiling α = ceiling α := by
  have c : (epsilon α) ^ (⨆ d, height α d) = ⨆ d, (epsilon α) ^ height α d :=
    (isNormal_opow (high α)).leftOrdContinuous.map_ciSup bddAbove_of_small
  unfold ceiling
  rw [c]
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => Ordinal.le_iSup (height α) (d+1)
  · apply Ordinal.iSup_le
    intro d
    cases d with
    | zero =>
      have l := (isNormal_opow (high α)).strictMono.monotone (high α).le
      rw [opow_one] at l
      exact l.trans (Ordinal.le_iSup (fun d => (epsilon α) ^ height α d) 0)
    | succ d => exact Ordinal.le_iSup (fun i => (epsilon α) ^ height α i) d

theorem above : epsilon α < ceiling α := by
  have g := (isNormal_opow (high α)).strictMono (high α)
  rw [opow_one] at g
  exact g.trans_le (Ordinal.le_iSup (height α) 1)

theorem epsilon_eq : ceiling α = epsilon (α+1) := by
  have cap : ω ^ (epsilon α * ceiling α) = ceiling α := by
    rw [opow_mul,omega0_opow_epsilon,fixed]
  have e : (1 : Ordinal) + ceiling α = ceiling α := by
    simpa only [cap] using
      (Ordinal.add_omega0_opow (a := 1) (b := epsilon α * ceiling α)
        (by rw [cap];exact (high α).trans (above α)))
  have q := opow_add (epsilon α) 1 (ceiling α)
  rw [e,opow_one,fixed] at q
  rw [← q] at cap
  apply le_antisymm
  · have h := normal_epsilon.strictMono (Order.lt_succ α)
    rw [Order.succ_eq_add_one] at h
    apply Ordinal.iSup_le
    intro d
    suffices height α d < epsilon (α+1) from this.le
    induction d with
    | zero => exact h
    | succ d ih => exact isPrincipal_opow_epsilon _ h ih
  · obtain ⟨i,b⟩ := mem_range_epsilon.mpr cap
    have l : epsilon α < epsilon i := (above α).trans_eq b.symm
    rw [← b,← Order.succ_eq_add_one]
    exact normal_epsilon.strictMono.monotone
      (Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp l))

theorem action {n : ℕ} (a : ∀ k, Acts k (block k n) (epsilon α)) (k d) :
    Acts k (chain k n d) (height α d) := by
  induction d generalizing k with
  | zero => exact a k
  | succ d ih =>
    rw [chain,height]
    exact ih (k+1) (rooted k n) (high α) (a k)

theorem factor (n k : ℕ) : Acts k (block k n) (epsilon (zeroIndex+n)) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero,add_zero,epsilon_zero_type]
    exact Tower.pair k
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,← epsilon_eq]
    have len : (block k (n+1)).length = n+2+1 := by rw [size]
    have last : 2 < (initial (block k (n+1))).value (n+2) := by
      change 2 < (block k (n+1))[n+2]?.getD 1
      rw [at_pos (by omega),ite_eq_right (by omega),ite_eq_right (by omega)];omega
    exact Acts.limit len last (chain k n) (height (zeroIndex+n))
      (fun _ ctx hw d => instruction_eq ctx hw d) (action _ ih k)

end Googology.Y.One.Band
