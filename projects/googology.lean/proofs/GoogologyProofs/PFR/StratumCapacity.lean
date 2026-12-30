module
public import GoogologyProofs.PFR.HitStratum

@[expose] public section

namespace Googology.PFR

/-! ## A capacity bound that includes the deleted primes as free coordinates -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

theorem envelopeStep {n K : ℕ} (hk : K ≤ n) :
    n + K*(K+1)^n ≤ E (E (E (E n))) := by
  have h := doubleExp n
  have he : 0 < E n := Nat.pow_pos (by decide)
  have hs : n*n ≤ E (E n) := by
    have hh := Nat.mul_self_le_mul_self (show n ≤ E n by omega)
    apply hh.trans
    change 3^n * 3^n ≤ 3^(E n)
    rw [← pow_add];exact Nat.pow_le_pow_right (by decide) h.le
  have hp : (K+1)^n ≤ E (E (E n)) := by
    apply (Nat.pow_le_pow_left (show K+1 ≤ E n by omega) n).trans
    change (3^n)^n ≤ 3^(E (E n))
    rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) hs
  have h1 := doubleExp (E n)
  have h2 := doubleExp (E (E n))
  have h3 := doubleExp (E (E (E n)))
  have h4 : E n * E (E (E n)) ≤ E (E (E n) + E (E n)) := by
    apply (Nat.mul_le_mul_right _ (show E n ≤ E (E (E n)) by omega)).trans
    unfold E;rw [pow_add]
  have h5 : E (E (E n) + E (E n)) < E (E (E (E n))) := exp_m (by omega)
  have hc : n + K*(K+1)^n ≤ E n * E (E (E n)) := by
    have hh := Nat.mul_le_mul (show K ≤ n by omega) hp
    have hm := Nat.le_mul_of_pos_right n (show 0 < E (E (E n)) by omega)
    have hh' := Nat.mul_le_mul_right (E (E (E n))) h.le
    rw [Nat.add_mul] at hh';omega
  exact (hc.trans h4).trans h5.le

theorem shallowCapacity {s x : Finset ℕ} {K h d : ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (hc : ∀ p ∈ s, ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∈ s ∪ x)
    (hx : x.card ≤ T h) (hk : K ≤ T h) (hv : ∀ i < d, ¬ Variation (stratum s i) K) :
    (shallowSet s d).card + x.card ≤ T (h+4*d) := by
  induction d with
  | zero =>
    have hz : shallowSet s 0 = ∅ := by ext p;rw [memShallow,HitPath];simp
    simpa only [hz,Finset.card_empty,Nat.zero_add,Nat.mul_zero,Nat.add_zero] using hx
  | succ d ih =>
    have hi := ih (fun i h => hv i (by omega))
    have hl := layerBound (fun p hp => hs p (stratumSub s d hp)) (stratumSupport (d:=d) hc) (hv d (by omega))
    have h1 := (Finset.card_union_le (shallowSet s d) x).trans hi
    have h2 : (stratum s d).card ≤ K*(K+1)^T (h+4*d) := hl.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (Nat.succ_pos _) h1))
    have h3 : (shallowSet s (d+1)).card ≤ (shallowSet s d).card + (stratum s d).card := by
      have h4 := Finset.card_sdiff_add_card_inter (shallowSet s (d+1)) (shallowSet s d)
      have h5 := Finset.card_le_card (Finset.inter_subset_right (s₁:=shallowSet s (d+1)) (s₂:=shallowSet s d))
      unfold stratum;omega
    have he := envelopeStep (hk.trans (tm.monotone (show h ≤ h+4*d by omega)))
    rw [show h+4*(d+1) = h+4*d+1+1+1+1 by omega,Tstep,Tstep,Tstep,Tstep]
    omega

theorem pathOrVariation {s x : Finset ℕ} {K h d : ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (hc : ∀ p ∈ s, ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∈ s ∪ x)
    (hx : x.card ≤ T h) (hk : K ≤ T h) (hl : T (h+4*d) < s.card+x.card) :
    (∃ p, HitPath s d p) ∨ ∃ i < d, Variation (stratum s i) K := by
  by_cases hv : ∃ i < d, Variation (stratum s i) K
  · exact Or.inr hv
  left
  by_contra hp
  have he : shallowSet s d = s := by
    ext p;rw [memShallow];exact ⟨And.left,fun hm => ⟨hm,fun h => hp ⟨p,h⟩⟩⟩
  have hh := shallowCapacity (d:=d) hs hc hx hk (fun i hi h => hv ⟨i,hi,h⟩)
  rw [he] at hh;exact (not_lt.mpr hh) hl

end Googology.PFR
