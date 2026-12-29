module
public import GoogologyProofs.PFR.ReturnTop

@[expose] public section

namespace Googology.PFR

/-! ## Four terminal actions resolve the small odd part nine -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

theorem secondHuge : 2^528 < after 52969 1 := by
  obtain ⟨x,b,p,q,e,k,z,a,d,_,hb,_,_,_,_,_,_,_,hq,_,_,_,hk,hz,hy,_,hr,_⟩ := terminalExists
  rw [hr,hy,← power hq]
  exact lt_of_lt_of_le (hk.trans_le hz) ((noDecrease _ _ (Nat.pow_pos hq.pos)).trans (noDecrease _ _ hb))

theorem shortOddBlock {v d : ℕ} (hd : d ≤ 9) (ho : d%2 = 1)
    (he : after 52969 1 = 2^v*d) :
    ∃ q e k z : ℕ, q.Prime ∧ 5 ≤ q ∧ q-1 = 2^e ∧ 4 ≤ k ∧
      (finish q)^[k] z = 2^v*d := by
  obtain ⟨x,b,p,q,e,k,z,a,h,ht⟩ := terminalExists
  have hq3 : q ≠ 3 := by
    intro h3;subst q
    obtain ⟨n,hn,hu⟩ := (thirdFromSignal (terminalThree ht)).1
    by_cases hv : 3 ≤ v
    · have h8 : 8 ∣ 2^v*d := dvd_mul_of_dvd_left (pow_dvd_pow 2 hv) _
      omega
    · have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : v ≤ 2)) hd
      omega
  obtain ⟨_,hb,hr,hs,_,_,_,_,_,hq,hl,_,hqe,hk,_,hy,_,hc,_⟩ := ht
  have hq5 : 5 ≤ q := by have := hq.eq_two_or_odd;omega
  by_cases hv : 1 < b
  · obtain ⟨_,j,_,_,_,hj,_,hw⟩ := lastTailDivisor hv (by rw [hr];exact dvd_mul_left _ _) hs (finish x 130)
    rw [← hc,he] at hw
    have hh : 2 ∣ 2^j := dvd_pow_self 2 (by omega)
    have h1 := oddDivisorCancel (by omega) hw
    have h2 := Nat.le_of_dvd (by omega : 0 < d) h1
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hj;omega
  rw [show b = 1 by omega,finish.eq_1 1,dite_eq_right (by decide),hy] at hc
  exact ⟨q,e,k,z,hq,hq5,hqe,by omega,hc.symm.trans he⟩

theorem secondNine729 {v : ℕ} (he : after 52969 1 = 2^v*9) : 2^v%729 = 697 := by
  obtain ⟨q,e,k,z,hq,h5,hqe,hk,hy⟩ := shortOddBlock (by decide) (by decide) he
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk
  rw [hi,Function.iterate_add_apply] at hy
  let u := (finish q)^[i] z
  change (finish q)^[4] u = _ at hy
  have hv := (smallOddPart (by decide) (by decide) he).2 rfl
  have hm := (fermatIndex q e hq h5 hqe).2
  have hd : e+1 ∣ 9 := by
    rw [Function.iterate_succ_apply',fermatAction hq hqe] at hy
    exact oddDivisorCancel (v:=v) (by omega) (by rw [← hy];exact dvd_mul_right _ _)
  have hen := (fermatIndex q e hq h5 hqe).1
  obtain ⟨r,hr,he'⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show e+1 ∣ 3^2 from hd)
  have ht := affineBlock hq hqe 4 u
  rw [hy] at ht
  interval_cases r <;> norm_num at he'
  · omega
  · rw [show e = 2 by omega] at ht;omega
  · rw [show e = 8 by omega] at ht;omega

end Googology.PFR
