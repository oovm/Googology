module
public import GoogologyProofs.PFR.LastChain

@[expose] public section

namespace Googology.PFR

/-! ## A lower bound before the last nonlinear action of the actual second round -/

set_option exponentiation.threshold 1024

theorem belowLinearLimit {q : ℕ} (hq : q.Prime) (hd : q ∣ rest) (hu : q ≤ 2^528) :
    Tall 1 (q-1) := by
  by_contra h
  obtain ⟨e,he,hu'⟩ := linearExponent hq (restPrimes hq hd) h
  have hl := (linearActual hq hd he hu').2.1
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 528 ≤ e)
  omega

theorem smallEntry {a : ℕ} (ha : 0 < a) (hd : a ∣ rest)
    (hl : ∀ r : ℕ, r.Prime → r ∣ a → r ≤ 2^528)
    (hc : finish a 130 ≤ 2^528) : a ≤ 399 := by
  by_cases h : 1 < a
  · have hp := Nat.minFac_prime (show a ≠ 1 by omega)
    have hq := Nat.minFac_dvd a
    have ht := belowLinearLimit hp (hq.trans hd) (hl _ hp hq)
    have hv := restPrime47 hp (hq.trans hd)
    have hz := nonlinearStep hp ht 130
    have hy : 2^(130+(a.minFac-1)) ≤ finish a.minFac 130 :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 130+(a.minFac-1))).trans hz
    have hu := Nat.div_pos (Nat.minFac_le ha) hp.pos
    rw [consume h] at hc
    have hr := noDecrease _ (finish a.minFac 130) hu
    have hn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hy.trans (hr.trans hc))
    by_cases h1 : 1 < a/a.minFac
    · let n := a/a.minFac
      have h2 := Nat.minFac_prime (show n ≠ 1 by unfold n;omega)
      have h3 := Nat.minFac_dvd n
      have h4 : n ∣ a := Nat.div_dvd_of_dvd hq
      have h5 := belowLinearLimit h2 ((h3.trans h4).trans hd) (hl _ h2 (h3.trans h4))
      have h6 := nonlinearStep h2 h5 (finish a.minFac 130)
      have h7 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ 130+(a.minFac-1))
      have h8 : 2^(finish a.minFac 130+(n.minFac-1)) ≤ finish n.minFac (finish a.minFac 130) :=
        (Nat.le_mul_of_pos_right _ (by omega : 0 < finish a.minFac 130+(n.minFac-1))).trans h6
      have h9 := noDecrease _ (finish n.minFac (finish a.minFac 130))
        (Nat.div_pos (Nat.minFac_le hu) h2.pos)
      change finish n (finish a.minFac 130) ≤ _ at hc
      rw [consume (show 1 < n from h1)] at hc
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h8.trans (h9.trans hc))
      omega
    · have he := Nat.mul_div_cancel' hq
      rw [show a/a.minFac = 1 by omega,Nat.mul_one] at he;omega
  · omega

theorem lastEntry {a p b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : rest = a*p*b) (hs : LinearTail b) (hl : ∀ r : ℕ, r.Prime → r ∣ a → r ≤ p) :
    2^528 < finish a 130+(p-1) := by
  have hx := (prefixBound hb he hs).2
  have h0 := noDecrease _ 130 ha
  by_contra! h
  have h1 : p ≤ 2^528 := by omega
  have h2 := smallEntry ha (by rw [he,Nat.mul_assoc];exact dvd_mul_right _ _)
    (fun r hr hd => (hl r hr hd).trans h1) (by omega)
  have := Nat.mul_le_mul h2 h1
  omega

theorem secondBlock : ∃ x b p : ℕ, 0 < x ∧ 0 < b ∧ rest = x*b ∧ LinearTail b ∧
    p.Prime ∧ p ∣ x ∧ Tall 1 (p-1) ∧ (∀ q : ℕ, q.Prime → q ∣ x → q ≤ p) ∧
    (∀ q : ℕ, q.Prime → q ∣ b → p ≤ q) ∧ LastBlock p (2^528+1) (finish x 130) ∧
    after 52969 1 = finish b (finish x 130) ∧
    (graham 2 < after 52969 1 ↔ graham 2 < finish x 130) := by
  obtain ⟨x,b,hx,hb,he,_,hs,⟨p,hp,hd,ht,hl,hr⟩,hy,_,_,_,hf⟩ := secondCut
  refine ⟨x,b,p,hx,hb,he,hs,hp,hd,ht,hl,hr,?_,hy,hf⟩
  let a := x/p
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hx hd) hp.pos
  have hax : a*p = x := Nat.div_mul_cancel hd
  have hla (q : ℕ) (hq : q.Prime) (h : q ∣ a) : q ≤ p :=
    hl _ hq (h.trans (Nat.div_dvd_of_dvd hd))
  have hu := lastEntry ha hb (show rest = a*p*b by rw [hax,he]) hs hla
  rw [← hax,joined ha hp.pos hla (fun _ hq hd' => (hp.dvd_iff_eq hq.ne_one).mp hd' |>.le)]
  obtain ⟨q,e,k,u,h1,h2,h3,h4,h5,h6,h7⟩ := descendLast hp ht (finish a 130)
  exact ⟨q,e,k,u,h1,h2,h3,h4,hu.trans_le h5,h6,h7⟩

end Googology.PFR
