module
public import GoogologyProofs.PFR.TailClass

@[expose] public section

namespace Googology.PFR

/-! ## Each step at eleven fixes one more binary digit -/

theorem threeExtra (k : ℕ) : 3^(2^k) ≡ 1 [MOD 2^(k+1)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih.symm.dvd'
    have ha : 3^(2^k) = 1+2^(k+1)*u := by have := Nat.one_le_pow (2^k) 3 (by decide);omega
    rw [pow_succ 2 k,pow_mul,ha]
    symm
    have hl := Nat.one_le_pow 2 (1+2^(k+1)*u) (by omega)
    apply (Nat.modEq_iff_dvd' hl).mpr
    refine ⟨u+2^k*u^2, ?_⟩
    rw [Nat.sub_eq_iff_eq_add hl]
    simp only [pow_succ 2];ring

theorem extraExponent (k x : ℕ) : 3^x ≡ 3^(x%2^k) [MOD 2^(k+1)] := by
  have h := ((threeExtra k).pow (x/2^k)).mul_left (3^(x%2^k))
  rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,Nat.mul_one] at h
  exact h

theorem dyadicExponent (k x : ℕ) : 3^x ≡ 3^(x%2^k) [MOD 2^k] :=
  (extraExponent k x).of_dvd (pow_dvd_pow 2 (Nat.le_succ k))

theorem elevenLift {k x y : ℕ} (h : x ≡ y [MOD 2^k]) :
    finish 11 x ≡ finish 11 y [MOD 2^(k+1)] := by
  have e := dyadicExponent k (x+10)
  rw [show (x+10)%2^k = (y+10)%2^k from h.add_right 10] at e
  have t := (((h.add_right 10).add_right 3).mul (e.trans (dyadicExponent k (y+10)).symm)).mul_left' 2
  rw [← Nat.mul_assoc, ← Nat.mul_assoc 2 (y+10+3), Nat.mul_add 2 (x+10),
    Nat.mul_add 2 (y+10), ← pow_succ'] at t
  apply Nat.ModEq.add_right_cancel' 6
  rw [eleven,eleven];exact t

theorem elevenLock {k z : ℕ} (hf : finish 11 z ≡ z [MOD 2^k]) (n x : ℕ) (hn : k ≤ n) :
    (finish 11)^[n] x ≡ z [MOD 2^k] := by
  induction k generalizing n with
  | zero => simp only [Nat.ModEq, pow_zero, Nat.mod_one]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply']
      exact (elevenLift (ih (hf.of_dvd (pow_dvd_pow 2 (by omega))) n (by omega))).trans hf

/-- A fixed residue only has to be checked once, at the end of the orbit. -/
theorem feedbackLock {k z : ℕ} (hf : finish 11 z ≡ z [MOD 2^k])
    (hk : k ≤ orbit (U+45)+22) : finish 52969 0 ≡ z [MOD 2^k] := by
  rw [orbitEnd,show U+46 = U+45+1 by omega,orbitStep,high p23 Nat.prime_eleven (by decide)]
  exact elevenLock hf _ _ hk

theorem fixedCheck (z k : ℕ)
    (h : ((2*(z+10)+6)%2^k*Nat.powMod 3 (z+10) (2^k))%2^k = (z+6)%2^k) :
    finish 11 z+6 ≡ z+6 [MOD 2^k] := by
  rw [eleven]
  unfold Nat.ModEq
  rw [Nat.mul_mod, ← Nat.powMod_def]
  exact h

/-- The least nonnegative residue of the cofactor modulo 2^512. -/
def residue512 : ℕ :=
  9777377693748511182243308421467685169300485503672383333024476688763468193710517184900116046100441503209689366967241025193052978563490670787653360365629333

set_option exponentiation.threshold 1024

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem rest512 : rest%2^512 = residue512 := by
  have hf : finish 11 (204*residue512) ≡ 204*residue512 [MOD 2^514] := by
    apply Nat.ModEq.add_right_cancel' 6
    exact fixedCheck (204*residue512) 514 (by decide +kernel)
  have hm : 514 ≤ orbit (U+45)+22 := by
    have h : 60092 ≤ U := by have ht := Nat.mod_le U lowMod; rw [firstPair.1] at ht;exact ht
    have he (k : ℕ) : 2*(U+46) ≤ orbit k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => rw [orbitStep]; exact ih.trans (noDecrease 23 _ (by decide))
    have := he (U+45);omega
  have h := feedbackLock hf hm
  rw [restProduct] at h
  change 4*51*rest ≡ 4*51*residue512 [MOD 4*2^512] at h
  rw [Nat.mul_assoc,Nat.mul_assoc 4 51] at h
  have h' := Nat.ModEq.mul_left_cancel' (by decide : (4:ℕ) ≠ 0) h
  have hx := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime (2^512) 51) h'
  exact Eq.trans hx (Nat.mod_eq_of_lt (by decide : residue512 < 2^512))

end Googology.PFR
