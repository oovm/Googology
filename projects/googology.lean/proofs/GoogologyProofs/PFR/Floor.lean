module
public import GoogologyProofs.PFR.PairResidue
public import GoogologyProofs.PFR.Intervals

@[expose] public section

namespace Googology.PFR

/-! ## A small prime of the actual cofactor cannot act linearly -/

theorem firstFixed : D 1 = 7625597484987 := by
  rw [show (1:ℕ) = 0+1 by rfl,dStep]
  change hyperoperation 3 3 (hyperoperation 3 3 3) = _
  rw [hyperoperation_three,hyperoperation_three]
  decide

def smallDivisor (e : ℕ) : ℕ :=
  if e = 32 then 641 else if e = 40 then 257 else if e = 24 then 97 else
    if e%4 = 2 then 5 else 17

theorem shortPowers {e : ℕ} (h : 8 ≤ e) (he : e%2 = 0) (hu : e < 43)
    (hp : (2^e+1).Prime) : e = 8 ∨ e = 16 := by
  have htab : ∀ i : Fin 43, 8 ≤ i.val → i.val%2 = 0 → i.val ≠ 8 → i.val ≠ 16 →
      1 < smallDivisor i.val ∧ smallDivisor i.val < 2^i.val+1 ∧
        (2^i.val+1)%smallDivisor i.val = 0 := by decide +kernel
  by_contra! hx
  obtain ⟨hl,hh,hd⟩ := htab ⟨e,hu⟩ h he hx.1 hx.2
  have hf := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)
  exact hf.elim (ne_of_gt hl) (ne_of_lt hh)

theorem smallNonlinear {q : ℕ} (hq : q.Prime) (hd : q ∣ rest) (hu : q < D 1) :
    2 ≤ height q := by
  by_contra! hh
  have hq0 := restPrime47 hq hd
  obtain ⟨e,he,h⟩ := linearExponent hq (by omega) (heightCeil hq (k:=1) (by omega))
  have heven := (fermatIndex q e hq (by omega) h).2
  have hl : e < 43 := by
    by_contra! hge
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    rw [firstFixed] at hu
    omega
  have hp : (2^e+1).Prime := by rw [show 2^e+1 = q by omega];exact hq
  rcases shortPowers he heven hl hp with rfl|rfl
  · rw [show q = 257 by omega] at hd
    exact absurd (Nat.mod_eq_zero_of_dvd hd) (by rw [restPair.1];decide)
  · rw [show q = 65537 by omega] at hd
    exact absurd (Nat.mod_eq_zero_of_dvd hd) (by rw [restPair.2];decide)

theorem prefixNonlinear {a p b : ℕ} (hv : Pivot rest a p b 0 (graham 1))
    (ha : 1 < a) (hp : p < D 1) : Tall 2 a := by
  have hq := Nat.minFac_prime (show a ≠ 1 by omega)
  have hq' := Nat.minFac_dvd a
  have hle := hv.2.2.2.2.1 _ hq hq'
  have hd : a.minFac ∣ rest := by rw [hv.1];exact dvd_mul_of_dvd_left hq' _
  obtain ⟨x,hx,hx',ht⟩ := tallBelow hq 2 (smallNonlinear hq hd (hle.trans_lt hp))
  exact ⟨x,hx,dvd_trans hx' hq',ht⟩

end Googology.PFR
