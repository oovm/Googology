module
public import GoogologyProofs.PFR.BeforeBig

@[expose] public section

namespace Googology.PFR

/-! ## A single 17 before 257 and the earlier primes -/

set_option maxRecDepth 4096

theorem lastSeventeenSmall {n w : ℕ} (hn : 0 < n) (hl : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 17)
    (hb : BinaryValue (w+4)) (he : finish 17 (finish n 1)+256 = 2^w) :
    ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 3 := by
  have hv := (bigExponent (by rw [action17];omega) he hb).2.2
  have hc : 16 ∣ finish n 1 := by rw [action17] at hv;omega
  have hd : ¬ 3 ∣ finish n 1 := by
    intro h
    rw [action17] at he
    exact binaryForbidden (n:=2^w) ⟨3,by decide,by decide,by omega⟩ ⟨w,rfl⟩
  intro r hr hdr
  by_contra! h4
  obtain ⟨a,p,ha,hp,hm,ht⟩ := largestSplit (show 1 < n by have := Nat.le_of_dvd hn hdr;omega)
  have hu := hl p hp (by rw [hm];exact dvd_mul_left _ _)
  have h5 : 5 ≤ p := by have := ht _ hr hdr;have := hr.eq_two_or_odd;omega
  rw [topAct ha hp hm ht] at he hc hd
  by_cases h17 : p = 17
  · subst p;exact noDoubleSeventeen hb he
  by_cases ht' : Tall 1 (p-1)
  · obtain ⟨q,e,k,z,hq,h1,h2,h3,hk,_,hy⟩ := descendLast hp ht' (finish a 1)
    rw [hy] at hc hd
    rcases affineBelow257 hq h1 (by omega) h3 with rfl|rfl|rfl
    · have := threeTailMod (z:=z) (by omega : 3 ≤ k);omega
    · have := five k z
      have h := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : k ≠ 0)) (z+6)
      omega
    · omega
  · obtain ⟨e,he'⟩ := binaryOnly (p-1) (by omega) ht'
    have h : p = 5 := by rcases affineBelow257 hp (by omega) (by omega) he' with h|h|h <;> omega
    subst p;rw [(low _).2] at hd;exact hd (dvd_mul_right _ _)

theorem lastSeventeenShape {n w : ℕ} (hn : 0 < n) (hl : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 17)
    (hb : BinaryValue (w+4)) (he : finish 17 (finish n 1)+256 = 2^w) :
    ∃ a b : ℕ, n = 2^a*3^b ∧ b ≤ 2 ∧ 5*((a+5)*2^b)+316 = 2^w := by
  obtain ⟨a,b,hs⟩ := twoThreeShape hn (lastSeventeenSmall hn hl hb he)
  have hv := (bigExponent (by rw [action17];omega) he hb).2.2
  rw [hs,action17] at he hv
  have ht := twoThreeAction a b
  refine ⟨a,b,hs,?_,by omega⟩
  by_contra! h
  have h8 : 8 ∣ (a+5)*2^b := dvd_mul_of_dvd_right (pow_dvd_pow 2 h) _
  omega

theorem bigShortShape {n w : ℕ} (hn : 0 < n) (hl : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 3)
    (hb : BinaryValue (w+4)) (he : finish n 1+256 = 2^w) :
    ∃ a b : ℕ, n = 2^a*3^b ∧ b ≤ 2 ∧ (a+5)*2^b+252 = 2^w := by
  obtain ⟨a,b,hs⟩ := twoThreeShape hn hl
  have hv := (bigExponent (by have := noDecrease n 1 hn;omega) he hb).2.2
  rw [hs] at he hv
  have ht := twoThreeAction a b
  refine ⟨a,b,hs,?_,by omega⟩
  by_contra! h
  have h8 : 8 ∣ (a+5)*2^b := dvd_mul_of_dvd_right (pow_dvd_pow 2 h) _
  omega

end Googology.PFR
