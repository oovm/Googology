module
public import GoogologyProofs.PFR.BinarySource

@[expose] public section

namespace Googology.PFR

/-! ## An inverse theorem for two successive feedback rounds -/

theorem nonlinearNoReturn {p v d c : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ht : Tall 1 (p-1)) (hs : BinarySource v d) (hy : finish p c = 2^v*d) : False := by
  obtain ⟨q,e,k,z,hq,hl,_,he,hk,_,hz⟩ := descendLast hp ht c
  rw [hz] at hy
  by_cases h3 : q = 3
  · subst q;exact sourceThreeBlock hs (by omega) hy
  have hq5 : 5 ≤ q := by have := hq.eq_two_or_odd;omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ k)
  rw [hi,Nat.add_comm,Function.iterate_succ_apply',Function.iterate_succ_apply'] at hy
  exact repeatedSlopeImpossible hq hq5 he hs hy

theorem topAct {n a p : ℕ} (ha : 0 < a) (hp : p.Prime) (he : n = a*p)
    (hl : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ p) (c : ℕ) :
    finish n c = finish p (finish a c) := by
  have h := lastPower ha hp he hl 1 c
  rwa [pow_one,pow_one,Function.iterate_one] at h

theorem topOnce {n a p e v d c : ℕ} (ha : 0 < a) (hp : p.Prime) (he : n = a*p)
    (hl : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ p) (h5 : 5 ≤ p) (hpe : p-1 = 2^e)
    (hs : BinarySource v d) (hy : finish n c = 2^v*d) : ¬ p ∣ a := by
  intro hd
  rw [topAct ha hp he hl] at hy
  have ha' := Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos
  have h : ∀ r : ℕ, r.Prime → r ∣ a → r ≤ p := fun r hr hrd =>
    hl _ hr (by rw [he];exact dvd_mul_of_dvd_left hrd _)
  rw [topAct ha' hp (Nat.div_mul_cancel hd).symm h] at hy
  exact repeatedSlopeImpossible hp h5 hpe hs hy

/-- The largest prime is unique and determines the odd part one round later. -/
theorem returnTop {n c v d : ℕ} (hn : 1 < n) (hs : BinarySource v d)
    (hy : finish n c = 2^v*d) :
    (∀ r : ℕ, r.Prime → r ∣ n → r ≤ 3) ∨
    ∃ a p : ℕ, 0 < a ∧ p.Prime ∧ n = a*p ∧ (∀ r : ℕ, r.Prime → r ∣ a → r < p) ∧
      ((p = 5 ∧ (d = 3 ∨ d = 9)) ∨ (p = 257 ∧ d = 9)) := by
  obtain ⟨a,p,ha,hp,he,hl⟩ := largestSplit hn
  by_cases h5 : 5 ≤ p
  · have hf := hy
    rw [topAct ha hp he hl] at hf
    have ht : ¬ Tall 1 (p-1) := fun ht => nonlinearNoReturn hp h5 ht hs hf
    obtain ⟨e,hpe⟩ := binaryOnly (p-1) (by omega) ht
    have ho := topOnce ha hp he hl h5 hpe hs hy
    right;refine ⟨a,p,ha,hp,he,?_,?_⟩
    · intro r hr hd
      have := hl _ hr (by rw [he];exact dvd_mul_of_dvd_left hd _)
      exact lt_of_le_of_ne this (by intro h;subst r;exact ho hd)
    · rcases slopeRestriction hp h5 hpe hs hf with ⟨h,_,hd⟩|⟨h,_,hd⟩
      · exact .inl ⟨h,hd⟩
      · exact .inr ⟨h,hd⟩
  · left;intro r hr hd;have := hl _ hr hd;have := hp.eq_two_or_odd;omega

end Googology.PFR
