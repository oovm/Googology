module
public import GoogologyProofs.PFR.ShiftWindow

@[expose] public section

namespace Googology.PFR

/-! ## Slopes below the terminal prime and their exact translations -/

theorem smallTranslation {q e : ℕ} (hq : q.Prime) (hl : 2 < q) (hu : q ≤ 65537)
    (he : q-1 = 2^e) : ∃ d : ℕ, 0 < d ∧ d ≤ shiftCap ∧ e*d = (e+1)*2^e := by
  obtain ⟨j,hj,_⟩ := blockIndex hq hl he
  have hj4 : j ≤ 4 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ j)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 17 ≤ e)
    omega
  rw [hj]
  interval_cases j
  · exact ⟨4,by decide⟩
  · exact ⟨6,by decide⟩
  · exact ⟨20,by decide⟩
  · exact ⟨288,by decide⟩
  · exact ⟨69632,by decide⟩

theorem translateAction {q e : ℕ} (hq : q.Prime) (hl : 2 < q) (hu : q ≤ 65537)
    (he : q-1 = 2^e) (k z : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ shiftCap ∧ (finish q)^[k] z+d = (e+1)^k*(z+d) := by
  obtain ⟨d,hd,hc,ht⟩ := smallTranslation hq hl hu he
  have h0 : 0 < e := by by_contra! h;rw [show e = 0 by omega,pow_zero] at he;omega
  refine ⟨d,hd,hc,Nat.eq_of_mul_eq_mul_left h0 ?_⟩
  rw [Nat.mul_add,ht,affineBlock hq he,Nat.mul_left_comm e,Nat.mul_add e z,ht]

theorem slopeBudget {a q e t T : ℕ} (ha : 0 < a) (he : q-1 = 2^e) (ht : t ≤ T) :
    (e+1)^t * 2^(T*a) ≤ 2^(T*(a*q)) := by
  have hq := Nat.two_pow_pos e
  have h0 : e+1 ≤ 2^(q-1) := by
    have := Nat.lt_two_pow_self (n:=e)
    exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by omega))
  have hh := Nat.pow_le_pow_left h0 t
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have hm : q-1+a ≤ a*q := by
    have hl := Nat.le_mul_of_pos_left (q-1) ha
    rw [Nat.mul_sub,Nat.mul_one] at hl
    have := Nat.le_mul_of_pos_right a (by omega : 0 < q);omega
  calc
    _ ≤ (q-1)*T+T*a := Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _
    _ = T*(q-1+a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hm

theorem slopeSupported {e t : ℕ} (he : e ≤ 16) : SmallSupport ((e+1)^t) := by
  intro p hp hd
  have := Nat.le_of_dvd (by omega : 0 < e+1) (hp.dvd_of_dvd_pow hd);omega

theorem slopeProduct {A M : ℕ} (ha : SmallSupport A) (hm : SmallSupport M) : SmallSupport (A*M) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (ha p hp) (hm p hp)

end Googology.PFR
