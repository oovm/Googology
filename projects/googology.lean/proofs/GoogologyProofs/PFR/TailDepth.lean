module
public import GoogologyProofs.PFR.ExactDepth

@[expose] public section

namespace Googology.PFR

/-! ## A limit on the first removed exponent, without a fixed bit width -/

theorem fixedLimit {y k : ℕ} (h : finish 11 y ≡ y [MOD 2^k]) : k < 3*y+26 := by
  have hy : y < finish 11 y := lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 3)) (h11 y)
  have hu : 2^k ≤ finish 11 y - y := Nat.le_of_dvd (by omega) h.symm.dvd'
  have ht : finish 11 y+6 ≤ 2^(3*y+26) := by
    rw [eleven,show 3*y+26 = y+6+2*(y+10) by omega, pow_add 2, pow_mul]
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
    clear hu hy h
    induction y with
    | zero => decide
    | succ y ih => rw [show y+1+6 = y+6+1 by omega,pow_succ];omega
  by_contra! hge
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
  omega

theorem suffixPrecision {x b e : ℕ} (he : rest = x*b) (hb : b ≡ 1 [MOD 2^e]) :
    let k := min e (lastDepth+1)
    finish 11 (204*x) ≡ 204*x [MOD 2^(k+2)] ∧ k+2 < 612*x+26 := by
  let k := min e (lastDepth+1)
  have hk : k ≤ lastDepth+1 := min_le_right _ _
  have ht := (sharpReadout he hk).mp (hb.of_dvd (pow_dvd_pow 2 (min_le_left _ _)))
  have := fixedLimit ht
  exact ⟨ht,by change k+2 < _;omega⟩

theorem leastTailPrecision {x b e : ℕ} (he : rest = x*b) (hs : LinearTail b)
    (hb : 1 < b) (hp : b.minFac-1 = 2^e) :
    1048576 ≤ e ∧ min e (lastDepth+1)+2 < 612*x+26 := by
  have hq := Nat.minFac_prime (show b ≠ 1 by omega)
  have hd := Nat.minFac_dvd b
  obtain ⟨u,hu,hh⟩ := hs _ hq hd
  have hu' : 8 ≤ e := by
    by_contra! h
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (h.trans_le hu)
    omega
  have hr : b ∣ rest := by rw [he];exact dvd_mul_left _ _
  have hge := (linearActual hq (hd.trans hr) hu' hp).2.1
  have aux (a : ℕ) (ha : 0 < a) (hd' : a ∣ b) : a ≡ 1 [MOD 2^e] := by
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      by_cases hv : 1 < a
      · have pp := Nat.minFac_prime (show a ≠ 1 by omega)
        have hda := Nat.minFac_dvd a
        have hv' := hda.trans hd'
        have hm := Nat.minFac_le_of_dvd pp.two_le hv'
        obtain ⟨r,_,hv''⟩ := hs _ pp hv'
        have hle : e ≤ r := by
          by_contra! h
          have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
          omega
        have hp' : a.minFac ≡ 1 [MOD 2^e] := by
          symm;apply (Nat.modEq_iff_dvd' pp.one_lt.le).mpr;rw [hv'']; exact pow_dvd_pow 2 hle
        have ht := ih _ (Nat.div_lt_self ha pp.one_lt)
          (Nat.div_pos (Nat.le_of_dvd ha hda) pp.pos) ((Nat.div_dvd_of_dvd hda).trans hd')
        have hh' := hp'.mul ht
        rw [Nat.mul_div_cancel' hda,Nat.one_mul] at hh';exact hh'
      · rw [show a = 1 by omega]
  exact ⟨hge,(suffixPrecision he (aux b (by omega) (dvd_refl b))).2⟩

theorem suffixExact {x b e : ℕ} (he : rest = x*b) (hk : e ≤ lastDepth) :
    (b ≡ 1 [MOD 2^e] ∧ ¬ b ≡ 1 [MOD 2^(e+1)]) ↔
    (finish 11 (204*x) ≡ 204*x [MOD 2^(e+2)] ∧
      ¬ finish 11 (204*x) ≡ 204*x [MOD 2^(e+3)]) := by
  rw [sharpReadout he (show e ≤ lastDepth+1 by omega),sharpReadout he (e:=e+1) (by omega)]

end Googology.PFR
