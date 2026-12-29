module
public import GoogologyProofs.PFR.SmallOddPart

@[expose] public section

namespace Googology.PFR

/-! ## The third output has a nontrivial odd divisor -/

theorem threeBlockOdd {k : ℕ} (hk : 3 ≤ k) (z : ℕ) : HasOdd 3 ((finish 3)^[k] z) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  let u := (finish 3)^[i] z
  have h := three 3 u
  change HasOdd 3 ((finish 3)^[3] u)
  exact ⟨2*u+7,by omega,by omega,4,by omega⟩

theorem largePrimeOdd {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (c : ℕ) :
    HasOdd 3 (finish p c) := by
  by_cases ht : Tall 1 (p-1)
  · obtain ⟨q,e,k,z,hq,hu,_,he,hk,_,hy⟩ := descendLast hp ht c
    rw [hy]
    by_cases h3 : q = 3
    · subst q;exact threeBlockOdd (by omega) _
    have h5 : 5 ≤ q := by have := hq.eq_two_or_odd;omega
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
    rw [hi,Nat.add_comm,Function.iterate_succ_apply']
    exact fermatOutput _ _ e hq h5 he
  · obtain ⟨e,he⟩ := binaryOnly (p-1) (by omega) ht
    exact fermatOutput _ _ e hp hl he

theorem oddPartSurvives {n : ℕ} (hn : 5 ≤ n) (ho : n%2 = 1) (he : n ≠ 9) (c : ℕ) :
    HasOdd 3 (finish n c) := by
  obtain ⟨a,p,ha,hp,hm,hl⟩ := largestSplit (show 1 < n by omega)
  by_cases h5 : 5 ≤ p
  · have h := lastPower ha hp hm hl 1 c
    rw [pow_one,pow_one,Function.iterate_one] at h
    rw [h];exact largePrimeOdd hp h5 _
  have h0 : 1 < n := by omega
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  have hd := Nat.minFac_dvd n
  have h3 : n.minFac = 3 := by
    have := hl _ hq hd
    have := hq.two_le
    have h2 : n.minFac ≠ 2 := by intro h;rw [h] at hd;omega
    have := hq.eq_two_or_odd
    omega
  have hu := oddQuotient ho hd
  rw [consume h0,h3,(low c).1]
  rw [h3] at hu
  have hv := Nat.mul_div_cancel' hd
  rw [h3] at hv
  apply oddSurvives _ _ (by omega)
  · rw [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ n/3)];omega
  · exact ⟨n/3,by omega,hu,dvd_refl _⟩

theorem thirdHasOdd : HasOdd 3 (after 52969 2) := by
  obtain ⟨v,d,_,hd,ho,he,hf⟩ := thirdDecomposition
  rw [hf]
  by_cases h3 : d = 3
  · have hv := (smallOddPart (by omega) ho he).1 h3
    rw [h3,(low _).1];exact ⟨v+3,by omega,by omega,2,by omega⟩
  by_cases h9 : d = 9
  · have hv := (smallOddPart (by omega) ho he).2 h9
    rw [h9,show 9 = 3^2 by rfl,power Nat.prime_three]
    have := three 2 (v+1)
    exact ⟨3,by decide,by decide,by omega⟩
  exact oddPartSurvives (by omega) ho h9 _

theorem thirdNotPow (k : ℕ) : after 52969 2 ≠ 2^k := by
  intro h
  obtain ⟨d,hd,ho,hm⟩ := thirdHasOdd
  rw [h] at hm
  have hu := oddDivisorCancel (v:=k) (d:=1) ho (by simpa using hm)
  have := Nat.dvd_one.mp hu;omega

end Googology.PFR
