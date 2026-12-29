module
public import GoogologyProofs.PFR.TerminalSignal

@[expose] public section

namespace Googology.PFR

/-! ## A prime congruent to three modulo four forces an even counter -/

theorem evenOddInput {n c : ℕ} (hn : n%2 = 1) (hc : c%2 = 0) : finish n c%2 = 0 := by
  refine evenRun _ _ (by omega) ?_
  rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ n),Nat.add_zero];exact hc

theorem threeModFour {p : ℕ} (hp : p.Prime) (h : p%4 = 3) (c : ℕ) :
    finish p c%2 = 0 := by
  have hv : (p-1).factorization 2 = 1 := by
    have hn : p-1 ≠ 0 := by omega
    have hd := Nat.prime_two.factorization_pos_of_dvd hn (by omega : 2 ∣ p-1)
    have hu : ¬ 2 ≤ (p-1).factorization 2 := by
      intro he
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr he
      omega
    omega
  rw [prime hp]
  refine evenRun _ _ (Nat.pow_pos (Nat.sub_pos_of_lt hp.one_lt)) ?_
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,hv,Nat.mul_one];omega

theorem oddQuotient {n p : ℕ} (ho : n%2 = 1) (hd : p ∣ n) : (n/p)%2 = 1 := by
  by_contra! h
  have ht : 2 ∣ n := dvd_trans (by omega : 2 ∣ n/p) (Nat.div_dvd_of_dvd hd)
  omega

theorem oddExitPrimes {n c : ℕ} (ho : n%2 = 1) (hf : finish n c%2 = 1) :
    ∀ p : ℕ, p.Prime → p ∣ n → p%4 = 1 := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    intro p hp hd
    have hn := hp.one_lt.trans_le (Nat.le_of_dvd (by omega) hd)
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hq' := Nat.minFac_dvd n
    have hu := oddQuotient ho hq'
    rw [consume hn] at hf
    have hd' := hd
    rw [← Nat.mul_div_cancel' hq'] at hd'
    rcases hp.dvd_mul.mp hd' with h|h
    · by_contra! hh
      have hodd : p%2 = 1 := by
        have : ¬2 ∣ p := fun he => (show ¬2 ∣ n by omega) (he.trans hd)
        omega
      have he := (hq.dvd_iff_eq hp.ne_one).mp h
      have ht := evenOddInput hu (threeModFour hq (by omega) c)
      omega
    · exact ih _ (Nat.div_lt_self (by omega) hq.one_lt) hu hf _ hp h

theorem oddExitMod {n c : ℕ} (ho : n%2 = 1) (hf : finish n c%2 = 1) : n%4 = 1 := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn : 1 < n
    · have hq := Nat.minFac_prime (show n ≠ 1 by omega)
      have hd := Nat.minFac_dvd n
      have h1 := oddExitPrimes ho hf _ hq hd
      rw [consume hn] at hf
      have h2 := ih _ (Nat.div_lt_self (by omega) hq.one_lt) (oddQuotient ho hd) hf
      have h := Nat.mul_mod n.minFac (n/n.minFac) 4
      rw [Nat.mul_div_cancel' hd,h1,h2] at h;exact h
    · omega

theorem residueEven {n : ℕ} (hn : n%4 = 3) (c : ℕ) : finish n c%2 = 0 := by
  by_contra! h
  have := oddExitMod (n:=n) (c:=c) (by omega) (by omega)
  omega

end Googology.PFR
