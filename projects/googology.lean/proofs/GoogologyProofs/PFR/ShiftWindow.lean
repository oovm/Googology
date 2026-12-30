module
public import GoogologyProofs.PFR.ThreeLogGap

@[expose] public section

namespace Googology.PFR

/-! ## A uniform integer window for a suffix of linear actions -/

set_option exponentiation.threshold 1024

/-- The fixed translation of every permitted slope is bounded by this number. -/
abbrev shiftCap : ℕ := 131072

def ShiftWindow (T M x y : ℕ) : Prop :=
  2^T*(y+shiftCap) ≤ M*(2^T*x+shiftCap) ∧ M*(2^T*x) ≤ 2^T*y+shiftCap*M

theorem firstWindow {T A c d y : ℕ} (ha : 2^T ≤ A) (hd : d ≤ shiftCap)
    (he : y+d = A*(c+d)) : ShiftWindow T A (c+d) y := by
  have h : 2^T*(y+d) = A*(2^T*(c+d)) := by rw [he];ring
  rw [Nat.mul_add] at h
  constructor
  · rw [Nat.mul_add,Nat.mul_add A]
    have := Nat.mul_le_mul_right shiftCap ha
    omega
  · have hh := Nat.mul_le_mul ha hd
    rw [Nat.mul_comm A shiftCap] at hh;omega

theorem extendWindow {T M x y A d z : ℕ} (h : ShiftWindow T M x y)
    (hd : d ≤ shiftCap) (ha : 1 ≤ A) (he : z+d = A*(y+d)) :
    ShiftWindow T (A*M) x z := by
  have hl : A*y ≤ z := by
    have := Nat.le_mul_of_pos_left d ha;rw [Nat.mul_add] at he;omega
  have hu : z+shiftCap ≤ A*(y+shiftCap) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hd
    have := Nat.le_mul_of_pos_left u ha
    rw [hu,← Nat.add_assoc,he,← Nat.add_assoc,Nat.mul_add A (y+d)];omega
  constructor
  · refine (Nat.mul_le_mul_left (2^T) hu).trans ?_
    rw [Nat.mul_left_comm (2^T),Nat.mul_assoc A M];exact Nat.mul_le_mul_left _ h.1
  · rw [Nat.mul_assoc A M]
    refine (Nat.mul_le_mul_left A h.2).trans ?_
    rw [Nat.mul_add,Nat.mul_left_comm A (2^T),Nat.mul_left_comm A shiftCap]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _

theorem unequalShift {A M d y z : ℕ} (hd : 0 < d) (ha : d < A)
    (he : y+d = A*(z+d)) (x : ℕ) : y ≠ A*M*x := by
  intro h
  have hv : A ∣ y := by rw [h,Nat.mul_assoc];exact dvd_mul_right A _
  have hh : A ∣ y+d := by rw [he];exact dvd_mul_right _ _
  exact (not_le.mpr ha) (Nat.le_of_dvd hd ((Nat.dvd_add_right hv).mp hh))

end Googology.PFR
