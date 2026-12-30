module
public import GoogologyProofs.PFR.SupportLoss

@[expose] public section

namespace Googology.PFR

/-! ## The prefix of 257 ends in repeated fives, original or generated -/

def OriginalFive (m w : ℕ) : Prop :=
  ∃ a k : ℕ, m = 2^a*3*5^k ∧ a%8 = 5 ∧ 2 ≤ k ∧ k%2 = 0 ∧
    2*(a+6)*3^k+250 = 2^w

def GeneratedFive (m w : ℕ) : Prop :=
  ∃ p k z : ℕ, p.Prime ∧ p ∣ m ∧ (∀ r : ℕ, r.Prime → r ∣ m → r ≤ p) ∧
    Tall 1 (p-1) ∧ 5 < p ∧ p ≤ k ∧ k ≤ z ∧ finish m 1 = (finish 5)^[k] z ∧
    2^w = (z+6)*3^k+250 ∧ w%162 = 70 ∧ ∃ s : ℕ, w+4 = 2^s ∧ s%54 = 43

theorem originalFiveShape {m w : ℕ} (hm : 0 < m) (hd : 5 ∣ m)
    (hl : ∀ r : ℕ, r.Prime → r ∣ m → r ≤ 5) (hw : finish m 1+256 = 2^w)
    (hb : BinaryValue (w+4)) (hf : EndFilter (m*257)) : OriginalFive m w := by
  have hp := noDecrease m 1 hm
  obtain ⟨h12,h4,_⟩ := bigExponent hp hw hb
  have hper := bigPeriod hp hw hb
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 5 (by decide)
  have h0 : 0 < u := by by_contra! h;rw [show u = 0 by omega,Nat.mul_zero] at he;omega
  have hk : 1 ≤ k := by by_contra! h;rw [show k = 0 by omega,pow_zero,Nat.one_mul] at he;exact hu (he ▸ hd)
  rw [Nat.mul_comm] at he
  have ht (r : ℕ) (hr : r.Prime) (h : r ∣ u) : r ≤ 3 := by
    have := hl _ hr (by rw [he];exact dvd_mul_of_dvd_left h _)
    have hne : r ≠ 5 := by intro h5;subst r;exact hu h
    have := hr.eq_two_or_odd;omega
  rw [he,joined h0 (Nat.pow_pos Nat.prime_five.pos) (q:=5)
    (fun r hr h => (ht _ hr h).trans (by decide))
    (fun r hr h => ((Nat.prime_five.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow h)).le),
    power Nat.prime_five] at hw
  have hx : (finish u 1+6)*3^k+250 = 2^w := by have := five k (finish u 1);omega
  obtain ⟨a,b,ha⟩ := twoThreeShape h0 ht
  rw [ha,show finish (2^a*3^b) 1+6 = (a+5)*2^b+2 by have := twoThreeAction a b;omega] at hx
  rw [ha] at he
  rw [he] at hf
  obtain ⟨rfl,hr,hk'⟩ := fivePrefixShape hk h12 hper h4 hx hf
  refine ⟨a,k,he,hr,by omega,hk',?_⟩
  rw [show 2*(a+6) = (a+5)*2^1+2 by ring];exact hx

theorem bigReduced {m w : ℕ} (hm : 0 < m) (hl : ∀ r : ℕ, r.Prime → r ∣ m → r < 257)
    (hw : finish m 1+256 = 2^w) (hb : BinaryValue (w+4)) (hf : EndFilter (m*257)) :
    OriginalFive m w ∨ GeneratedFive m w := by
  have hper := bigPeriod (noDecrease m 1 hm) hw hb
  rcases beforeBigCases hm hl hw hb with ⟨a,b,he,hb',hx⟩|⟨a,b,he,hb',hx⟩|
    ⟨u,k,_,he,hk,hu,_⟩|⟨p,k,z,hp,hd,ht,h5,hk,hz,hy,hx,hr⟩
  · rw [he] at hf;exact False.elim (noShortPrefix hb' hper hx hf)
  · rw [he] at hf;exact False.elim (noSeventeenPrefix hb' hper hx hf)
  · left;apply originalFiveShape hm _ _ hw hb hf
    · rw [he];exact dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega : k ≠ 0)) _
    · intro r hr h;rw [he] at h
      rcases hr.dvd_mul.mp h with h|h
      · exact (hu _ hr h).trans (by decide)
      · exact Nat.le_of_dvd (by decide) (hr.dvd_of_dvd_pow h)
  · by_cases h : p = 5
    · subst p;exact .inl (originalFiveShape hm hd ht hw hb hf)
    have hn : Tall 1 (p-1) := by
      by_contra h'
      obtain ⟨e,he⟩ := binaryOnly (p-1) (by omega) h'
      have h17 : p = 17 := by have := affineBelow257 hp (by omega) (hl p hp hd) he;omega
      subst p
      obtain ⟨v,hv⟩ := hd
      rw [Nat.mul_comm] at hv
      have hv' : 0 < v := by omega
      rw [topAct hv' hp hv ht 1] at hw
      obtain ⟨a,b,hu,hl',he'⟩ := lastSeventeenShape hv'
        (fun r hr h => ht _ hr (by rw [hv];exact dvd_mul_of_dvd_left h _)) hb hw
      rw [hv,hu] at hf;exact noSeventeenPrefix hl' hper he' hf
    exact .inr ⟨p,k,z,hp,hd,ht,hn,by omega,hk,hz,hy,hx,hr⟩

end Googology.PFR
