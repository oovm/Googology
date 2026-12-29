module
public import GoogologyProofs.PFR.SingleSeventeen

@[expose] public section

namespace Googology.PFR

/-! ## Splitting the 257 case by its prefix and reading the final exponent -/

theorem lastFiveOffset {w k z : ℕ} (hk : 5 ≤ k) (hb : BinaryValue (w+4))
    (he : 2^w = (z+6)*3^k+250) :
    w%162 = 70 ∧ ∃ s : ℕ, w+4 = 2^s ∧ s%54 = 43 := by
  have h : 243 ∣ (z+6)*3^k := dvd_mul_of_dvd_right (pow_dvd_pow 3 hk) _
  have hm : 2^w%243 = 7 := by omega
  rw [reduceTwoPeriod (by decide : 1 < 243) (by decide : 2^162%243 = 1)] at hm
  have ht : ∀ r : Fin 162, 2^r.val%243 = 7 → r.val = 70 := by decide +kernel
  have hw := ht ⟨_,Nat.mod_lt w (by decide : 0 < 162)⟩ hm
  change w%162 = 70 at hw
  obtain ⟨s,hs⟩ := hb
  have hu : 2^s%81 = 74 := by omega
  rw [reduceTwoPeriod (by decide : 1 < 81) (by decide : 2^54%81 = 1)] at hu
  have hv : ∀ r : Fin 54, 2^r.val%81 = 74 → r.val = 43 := by decide +kernel
  exact ⟨hw,s,hs,hv ⟨_,Nat.mod_lt s (by decide : 0 < 54)⟩ hu⟩

theorem beforeBigCases {n w : ℕ} (hn : 0 < n) (hl : ∀ r : ℕ, r.Prime → r ∣ n → r < 257)
    (he : finish n 1+256 = 2^w) (hb : BinaryValue (w+4)) :
    (∃ a b : ℕ, n = 2^a*3^b ∧ b ≤ 2 ∧ (a+5)*2^b+252 = 2^w) ∨
    (∃ a b : ℕ, n = 2^a*3^b*17 ∧ b ≤ 2 ∧ 5*((a+5)*2^b)+316 = 2^w) ∨
    (∃ a b : ℕ, 0 < a ∧ n = a*5^b ∧ 1 ≤ b ∧ (∀ r : ℕ, r.Prime → r ∣ a → r ≤ 3) ∧
      (finish a 1+6)*3^b+250 = 2^w) ∨
    (∃ p k z : ℕ, p.Prime ∧ p ∣ n ∧ (∀ r : ℕ, r.Prime → r ∣ n → r ≤ p) ∧
      5 ≤ p ∧ p ≤ k ∧ k ≤ z ∧ finish n 1 = (finish 5)^[k] z ∧
      2^w = (z+6)*3^k+250 ∧ w%162 = 70 ∧ ∃ s : ℕ, w+4 = 2^s ∧ s%54 = 43) := by
  by_cases hs : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ 3
  · exact .inl (bigShortShape hn hs hb he)
  push Not at hs
  obtain ⟨r,hr,hd,hu⟩ := hs
  obtain ⟨a,p,ha,hp,hm,ht⟩ := largestSplit (show 1 < n by have := Nat.le_of_dvd hn hd;omega)
  have h5 : 5 ≤ p := by have := ht _ hr hd;have := hr.eq_two_or_odd;omega
  have hd' : p ∣ n := by rw [hm];exact dvd_mul_left _ _
  have hx := topAct ha hp hm ht 1
  rw [hx] at he
  have hc := noDecrease a 1 ha
  right
  rcases lastBeforeBig hp h5 (hl _ hp hd') hc hb he with h17|h5'|⟨k,z,hk,hz,hy,hf⟩
  · subst p
    obtain ⟨u,b,hu,hb',he'⟩ := lastSeventeenShape ha
      (fun r hr h => ht _ hr (by rw [hm];exact dvd_mul_of_dvd_left h _)) hb he
    exact .inl ⟨u,b,by rw [hm,hu],hb',he'⟩
  · subst p;right;left
    obtain ⟨b,u,hu,hdu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 5 (by decide)
    have hpos : 0 < u := by by_contra! h;rw [show u = 0 by omega,Nat.mul_zero] at hdu;omega
    have hb' : 1 ≤ b := by by_contra! h;rw [show b = 0 by omega,pow_zero,Nat.one_mul] at hdu;exact hu (hdu ▸ hd')
    rw [Nat.mul_comm] at hdu
    have hl' (r : ℕ) (hr : r.Prime) (h : r ∣ u) : r ≤ 3 := by
      have := ht _ hr (by rw [hdu];exact dvd_mul_of_dvd_left h _)
      have hne : r ≠ 5 := by intro h5;subst r;exact hu h
      have := hr.eq_two_or_odd;omega
    refine ⟨u,b,hpos,hdu,hb',hl',?_⟩
    rw [← hx,hdu,joined hpos (Nat.pow_pos Nat.prime_five.pos) (q:=5)
      (fun r hr h => (hl' _ hr h).trans (by decide))
      (fun r hr h => ((Nat.prime_five.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow h)).le),
      power Nat.prime_five] at he
    have := five b (finish u 1);omega
  · have hpk : p ≤ k := by omega
    exact .inr (.inr ⟨p,k,z,hp,hd',ht,h5,hpk,hz,hx.trans hy,hf,lastFiveOffset (h5.trans hpk) hb hf⟩)

end Googology.PFR
