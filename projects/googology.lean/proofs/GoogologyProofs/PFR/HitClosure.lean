module
public import GoogologyProofs.PFR.Basic

@[expose] public section

namespace Googology.PFR

/-! ## Distinct primes actually hit by a round and their predecessor closure -/

local instance : WellFoundedRelation (Colex (ℕ →₀ ℕ)) :=
  ⟨(· < ·), wellFounded_lt⟩

def hitPrimes (n c : ℕ) : Finset ℕ :=
  if h : 1 < n then
    let p := n.minFac
    let t := c+(p-1)
    insert p (hitPrimes (n/p*(p-1)^t) t)
  else ∅
termination_by toColex n.factorization
decreasing_by exact drop h (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)

def Covers (B n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ n → B < p → p ∈ s) ∧
  ∀ p ∈ s, ∀ q : ℕ, q.Prime → q ∣ p-1 → B < q → q ∈ s

def hitAbove (B n c : ℕ) := (hitPrimes n c).filter (fun p => B < p)

theorem hitsCover (B n c : ℕ) (hn : 0 < n) : Covers B n (hitAbove B n c) := by
  induction n, c using finish.induct with
  | case2 n c h =>
    have h1 : n = 1 := by omega
    subst n
    constructor
    · intro p hp hd;exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    · simp [hitAbove,hitPrimes.eq_1]
  | case1 n c h p t ih =>
    have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have hd : p ∣ n := Nat.minFac_dvd n
    have hv := Nat.sub_pos_of_lt hp.one_lt
    have ht : 0 < t := by dsimp [t];omega
    have hz := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos) (Nat.pow_pos (n:=t) hv)
    obtain ⟨hroot,hchild⟩ := ih hz
    have he : hitPrimes n c = insert p (hitPrimes (n/p*(p-1)^t) t) := by
      rw [hitPrimes.eq_1,dite_eq_left h]
    have hsub : hitAbove B (n/p*(p-1)^t) t ⊆ hitAbove B n c := by
      unfold hitAbove;rw [he]
      intro r hr
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem h1,h2⟩
    constructor
    · intro r hr hrd hb
      by_cases heq : r = p
      · subst r;unfold hitAbove;rw [he];exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hb⟩
      rw [← Nat.mul_div_cancel' hd] at hrd
      have hdiv := (hr.dvd_mul.mp hrd).resolve_left (fun hv => heq ((hp.dvd_iff_eq hr.ne_one).mp hv).symm)
      exact hsub (hroot _ hr (dvd_mul_of_dvd_left hdiv _) hb)
    · intro r hr q hq hqd hB
      unfold hitAbove at hr;rw [he] at hr
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hr
      rcases Finset.mem_insert.mp h1 with rfl | h1
      · exact hsub (hroot _ hq (dvd_mul_of_dvd_right (dvd_pow hqd ht.ne') _) hB)
      · exact hsub (hchild _ (Finset.mem_filter.mpr ⟨h1,h2⟩) _ hq hqd hB)

theorem hitsMinimal {B n c : ℕ} {s : Finset ℕ} (hn : 0 < n) (hs : Covers B n s) :
    hitAbove B n c ⊆ s := by
  induction n, c using finish.induct with
  | case2 n c h => simp [hitAbove,hitPrimes.eq_1,h]
  | case1 n c h p t ih =>
    have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have hd : p ∣ n := Nat.minFac_dvd n
    have hv := Nat.sub_pos_of_lt hp.one_lt
    have hz := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos) (Nat.pow_pos (n:=t) hv)
    have hs' : Covers B (n/p*(p-1)^t) s := by
      refine ⟨?_,hs.2⟩
      intro q hq hqd hb
      rcases hq.dvd_mul.mp hqd with h1|h1
      · exact hs.1 _ hq (h1.trans (Nat.div_dvd_of_dvd hd)) hb
      · have hdiv := hq.dvd_of_dvd_pow h1
        have := Nat.le_of_dvd hv hdiv
        exact hs.2 p (hs.1 _ hp hd (by omega)) _ hq hdiv hb
    have he : hitPrimes n c = insert p (hitPrimes (n/p*(p-1)^t) t) := by
      rw [hitPrimes.eq_1,dite_eq_left h]
    intro q hq
    unfold hitAbove at hq;rw [he] at hq
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hq
    rcases Finset.mem_insert.mp h1 with rfl|h1
    · exact hs.1 _ hp hd h2
    · exact ih hz hs' (Finset.mem_filter.mpr ⟨h1,h2⟩)

theorem hitsIndependent (B n c d : ℕ) (hn : 0 < n) : hitAbove B n c = hitAbove B n d :=
  Finset.Subset.antisymm (hitsMinimal hn (hitsCover B n d hn)) (hitsMinimal hn (hitsCover B n c hn))

end Googology.PFR
