module
public import GoogologyProofs.PFR.TerminalGap

@[expose] public section

namespace Googology.PFR

/-! ## A height threshold for the first crossing of each Graham milestone -/

theorem prefixWide (i a : ℕ) (ha : 0 < a) (hl : a ≤ after 52969 i) :
    A (graham (i+1)-4) (finish a 1) < graham (i+2) ∨
    A (graham (i+1)-4) (graham (i+2)) < finish a 1 := by
  let k := graham (i+1)-5
  have h0 := (grahamLarge i).2
  have h1 := (seedSpace i).2.1
  have he : graham (i+1) = k+5 := by unfold k; omega
  have hr := (seedFourth i).trans_le (dMono.monotone (by omega : seed i-1 ≤ k+2))
  have hd : graham (i+2) = D (k+4) := by rw [← dGraham i,he]; rfl
  have ht := Nat.mul_le_mul (by omega : 20*a+20 ≤ 20*after 52969 i+20)
    (by omega : 20*a+20 ≤ 20*after 52969 i+20)
  rw [hd,he]
  exact wideInput k _ ha ((Nat.mul_le_mul ht ht).trans_lt hr)

theorem stepThreshold {i a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hs : a*p ≤ after 52969 i) (he : finish (a*p) 1 = finish p (finish a 1))
    (hl : finish a 1 ≤ graham (i+2)) (hh : graham (i+2) < finish (a*p) 1) :
    graham (i+1)-1 ≤ height p := by
  let k := graham (i+1)-5
  let n := after 52969 i
  let w := 20*n+20
  let c := finish a 1
  have hk := (grahamLarge i).2
  have ha' := (Nat.le_mul_of_pos_right a hp.pos).trans hs
  have hp' : p ≤ n := (Nat.le_mul_of_pos_left p ha).trans hs
  have h1 : A (k+1) c < graham (i+2) := by
    rw [show k+1 = graham (i+1)-4 by unfold k;omega]
    exact (prefixWide i a ha ha').resolve_right (fun h => (not_lt_of_ge hl) ((aSelf _ _).trans h))
  have h2 := (prefixWide i _ (Nat.mul_pos ha hp.pos) hs).resolve_left
    (fun h => (not_lt_of_ge hh.le) ((aSelf _ _).trans h))
  rw [he,show graham (i+1)-4 = k+1 by unfold k;omega] at h2
  by_contra! h
  have hu := primeCost hp k c (by unfold k;omega)
  have hv : graham (i+2) < cost p c := (aMono (k+1)).lt_iff_lt.mp (h2.trans_le hu)
  have hd : (w*w)*(w*w) < graham (i+2) := by
    have hs' := (seedSpace i).2.1
    rw [← dGraham i]
    exact (seedFourth i).trans_le (dMono.monotone (by omega))
  have ht : 2 ≤ w := by unfold w;omega
  have hx := factorCountLe (Nat.sub_pos_of_lt hp.one_lt)
  have hb := Nat.mul_le_mul (by unfold w; omega : 1+4*countFactors (p-1) ≤ w)
    (by unfold w;omega : c+(p-1) ≤ c+(w-1))
  rw [Nat.mul_add w c, Nat.mul_sub,Nat.mul_one] at hb
  have hw := Nat.le_mul_of_pos_left w (show 0 < w by omega)
  have hw' : 20 ≤ w := by unfold w;omega
  unfold cost at hv
  have hsq := squeeze (c:=c) ht hd (by omega)
  have h5 := squareFour (k+1) c (by omega)
  omega

theorem cutAtHeight {i a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a*b ≤ after 52969 i)
    (hl : ∀ x : ℕ, x.Prime → x ∣ a → x ≤ q) (hr : ∀ x : ℕ, x.Prime → x ∣ b → q ≤ x)
    (hs : ∀ x : ℕ, x.Prime → x ∣ b → height x < graham (i+1)-1) :
    graham (i+2) < finish (a*b) 1 ↔ graham (i+2) < finish a 1 := by
  induction b using Nat.strong_induction_on generalizing a q with
  | ind b ih =>
    by_cases he : 1 < b
    · have hp := Nat.minFac_prime (show b ≠ 1 by omega)
      have hd := Nat.minFac_dvd b
      have ht := Nat.div_pos (Nat.le_of_dvd hb hd) hp.pos
      have hq := hr _ hp hd
      have eq : a*b.minFac*(b/b.minFac) = a*b := by rw [Nat.mul_assoc,Nat.mul_div_cancel' hd]
      have hleft (x : ℕ) (hx : x.Prime) (hv : x ∣ a*b.minFac) : x ≤ b.minFac := by
        rcases hx.dvd_mul.mp hv with h|h
        · exact (hl _ hx h).trans hq
        · exact Nat.le_of_dvd hp.pos h
      have hright (x : ℕ) (hx : x.Prime) (hv : x ∣ b/b.minFac) :=
        Nat.minFac_le_of_dvd hx.two_le (dvd_trans hv (Nat.div_dvd_of_dvd hd))
      have hstep := ih _ (Nat.div_lt_self hb hp.one_lt) (Nat.mul_pos ha hp.pos) ht
        (eq.trans_le hle) hleft hright (fun x hx h => hs _ hx (dvd_trans h (Nat.div_dvd_of_dvd hd)))
      rw [eq] at hstep
      have hf := joined ha hp.pos hl (fun _ hx hv => by rw [← (hp.dvd_iff_eq hx.ne_one).mp hv]; exact hq) 1
      rw [hstep]
      constructor
      · intro h
        by_contra! hn
        have ht' := (Nat.le_mul_of_pos_right _ ht).trans (eq.trans_le hle)
        exact (not_le_of_gt (hs _ hp hd)) (stepThreshold ha hp ht' hf hn h)
      · intro h; rw [hf]; exact h.trans_le (noDecrease _ _ hp.pos)
    · rw [show b = 1 by omega,Nat.mul_one]

theorem roundCut {i a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (he : after 52969 i = a*b)
    (hl : ∀ x : ℕ, x.Prime → x ∣ a → x ≤ q) (hr : ∀ x : ℕ, x.Prime → x ∣ b → q ≤ x)
    (hs : ∀ x : ℕ, x.Prime → x ∣ b → height x < graham (i+1)-1) :
    graham (i+2) < after 52969 (i+1) ↔ graham (i+2) < finish a 1 := by
  rw [afterNext, he]
  exact cutAtHeight ha hb he.ge hl hr hs

/-- Every admissible tail has the same answer. The next actual input still uses the full output. -/
theorem trimmedMilestones : Question ↔ ∀ i < 63, ∀ a b q : ℕ, 0 < a → 0 < b →
    after 52969 i = a*b → (∀ x : ℕ, x.Prime → x ∣ a → x ≤ q) →
    (∀ x : ℕ, x.Prime → x ∣ b → q ≤ x) → (∀ x : ℕ, x.Prime → x ∣ b → height x < graham (i+1)-1) →
    graham (i+2) < finish a 1 := by
  constructor
  · intro h i hi a b q ha hb he hl hr hs
    exact (roundCut ha hb he hl hr hs).mp (allMilestones h (i+1) hi)
  · intro h
    have ht : graham (62+2) < finish (after 52969 62) 1 := by
      apply h 62 (by decide) _ 1 (after 52969 62) (afterPos _) (by decide) (Nat.mul_one _).symm
      · exact fun _ _ hd => Nat.le_of_dvd (afterPos _) hd
      · intro x hx hd; have := Nat.le_of_dvd (by decide) hd; have := hx.one_lt; omega
      · intro x hx hd; have := Nat.le_of_dvd (by decide) hd; have := hx.one_lt; omega
    rw [← afterNext] at ht
    exact ht

end Googology.PFR
