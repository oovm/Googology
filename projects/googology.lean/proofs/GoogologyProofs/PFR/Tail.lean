module
public import GoogologyProofs.PFR.TerminalGap

@[expose] public section

namespace Googology.PFR

/-! ## A power gain at the last prime with an odd predecessor factor -/

theorem primeBudget (p : ℕ) : 256*p^30 ≤ 2^(130+(p-1)) := by
  have tab : ∀ n : Fin 65, 256*n.val^30 ≤ 2^(130+(n.val-1)) := by decide +kernel
  by_cases hs : p < 65
  · exact tab ⟨p,hs⟩
  induction p, show 65 ≤ p by omega using Nat.le_induction with
  | base => decide
  | succ p h ih =>
    have h1 : (p+1)*64 ≤ p*65 := by omega
    have h2 : (p+1)^30 ≤ p^30*2 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 64^30 by decide)
      rw [Nat.mul_assoc, ← Nat.mul_pow]
      exact (Nat.pow_le_pow_left h1 30).trans (by
        rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (by decide))
    rw [show 130+(p+1-1) = 130+(p-1)+1 by omega,Nat.pow_succ 2 (130+(p-1))]
    apply le_trans (Nat.mul_le_mul_left 256 h2)
    rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right 2 (ih (by omega))

theorem prefixBudget (n c : ℕ) (hn : n%2 = 1) (hc : 130 ≤ c) :
    2^c*n^30 ≤ 2^(finish n c) := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases h : n = 1
    · subst n; rw [one_pow,Nat.mul_one]
      exact Nat.pow_le_pow_right (by decide) (noDecrease _ _ (by decide))
    have h1 : 1 < n := by omega
    have hp := Nat.minFac_prime h
    have hd := Nat.minFac_dvd n
    have he := Nat.mul_div_cancel' hd
    have hodd : n.minFac%2 = 1 ∧ n/n.minFac%2 = 1 := by
      have hh := Nat.mul_mod n.minFac (n/n.minFac) 2
      rw [he] at hh
      have e : n.minFac%2 = 0 ∨ n.minFac%2 = 1 := by omega
      rcases e with e|e <;> rw [e] at hh <;> simp only [Nat.zero_mul, Nat.one_mul, Nat.mod_mod] at hh <;> omega
    have hu := oddPrimeDouble hp hodd.1 c
    have hl : 2^c*n.minFac^30 ≤ 2^(finish n.minFac c) := by
      have hb := (Nat.le_mul_of_pos_left (n.minFac^30) (by decide : 0 < 256)).trans (primeBudget _)
      exact (Nat.mul_le_mul_left (2^c) hb).trans (by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [consume h1]
    have hi := ih _ (Nat.div_lt_self (by omega) hp.one_lt) (finish n.minFac c) hodd.2 (by omega)
    exact le_trans (by rw [Nat.mul_assoc,← Nat.mul_pow,he]) ((Nat.mul_le_mul_right _ hl).trans hi)

theorem nonlinearStep {p : ℕ} (hp : p.Prime) (ht : Tall 1 (p-1)) (c : ℕ) :
    2^(c+(p-1))*(c+(p-1)) ≤ finish p c := by
  obtain ⟨q,hq,hd,h⟩ := ht
  change 1 < q-1 at h
  have ho : q%2 = 1 := by have := hq.eq_two_or_odd; omega
  let t := c+(p-1)
  rw [prime hp]
  exact copies hq (fun i => 2^i*t) (by
    intro i z hz
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (hz.trans (Nat.le_add_right _ _))).trans (oddPrimeDouble hq ho z))
    ((p-1)^t) t t (Nat.pow_pos (Nat.sub_pos_of_lt hp.one_lt)) (pow_dvd_pow_of_dvd hd t) (by simp)

theorem gainAtPrime {a p : ℕ} (ha : a%2 = 1) (hp : p.Prime) (ht : Tall 1 (p-1)) :
    33280*(a*p)^30 ≤ finish p (finish a 130) := by
  have hb := prefixBudget a 130 ha le_rfl
  have hc : 130 ≤ finish a 130 := noDecrease a _ (by omega)
  have hg : 256*(a*p)^30 ≤ 2^(finish a 130+(p-1)) := by
    calc
      _ = (256*p^30)*a^30 := by rw [Nat.mul_pow, Nat.mul_assoc,Nat.mul_comm (p^30)]
      _ ≤ 2^(130+(p-1))*a^30 := Nat.mul_le_mul_right _ (primeBudget p)
      _ = (2^130*a^30)*2^(p-1) := by rw [pow_add,Nat.mul_right_comm]
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ hb
  rw [show 33280*(a*p)^30 = 256*(a*p)^30*130 by omega]
  exact (Nat.mul_le_mul hg (by omega : 130 ≤ finish a 130+(p-1))).trans (nonlinearStep hp ht _)

def LinearTail (b : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ b → ∃ e : ℕ, 8 ≤ e ∧ q-1 = 2^e

theorem linearExponent {p : ℕ} (hp : p.Prime) (hl : 23 ≤ p) (hs : ¬ Tall 1 (p-1)) :
    ∃ e : ℕ, 8 ≤ e ∧ p-1 = 2^e := by
  obtain ⟨e,he⟩ := binaryOnly _ (by omega) hs
  refine ⟨e,?_,he⟩
  have ht : ∀ k : Fin 8, 23 ≤ 2^k.val+1 → ¬ (2^k.val+1).Prime := by
    simp only [Nat.prime_def_lt]; decide +kernel
  by_contra! h
  have hu : p = 2^e+1 := by omega
  rw [hu] at hl hp
  exact ht ⟨e,h⟩ hl hp

theorem linearBound {b : ℕ} (hb : 0 < b) (hs : LinearTail b) (c : ℕ) :
    b%256 = 1 ∧ 9^countFactors b*c ≤ finish b c := by
  induction b using Nat.strong_induction_on generalizing c with
  | ind b ih =>
    by_cases hv : 1 < b
    · have hp := Nat.minFac_prime (show b ≠ 1 by omega)
      have hd := Nat.minFac_dvd b
      obtain ⟨e,he,hu⟩ := hs _ hp hd
      have hm : b.minFac%256 = 1 := by
        have hd' : 256 ∣ b.minFac-1 := by rw [hu]; exact pow_dvd_pow 2 he
        have := hp.two_le; omega
      have hq := Nat.div_pos (Nat.le_of_dvd hb hd) hp.pos
      obtain ⟨hm',hc⟩ := ih _ (Nat.div_lt_self hb hp.one_lt) hq
        (fun q hq' hq'' => hs _ hq' (dvd_trans hq'' (Nat.div_dvd_of_dvd hd))) (finish b.minFac c)
      constructor
      · have h := Nat.mul_mod b.minFac (b/b.minFac) 256
        rw [Nat.mul_div_cancel' hd, hm,hm'] at h; exact h
      · have ht : 9*c ≤ finish b.minFac c := by
          rw [prime hp,hu,← pow_mul,power Nat.prime_two,two,← one_add_mul]
          exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
        rw [consume hv,countStep hv,pow_succ,Nat.mul_assoc]
        exact (Nat.mul_le_mul_left _ ht).trans hc
    · rw [show b = 1 by omega,countFactors,Nat.primeFactorsList_one,List.length_nil,pow_zero,Nat.one_mul]
      exact ⟨rfl,noDecrease _ _ (by decide)⟩

theorem tailCut {n : ℕ} (hn : 0 < n) (h : ¬ LinearTail n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → 23 ≤ q) :
    ∃ a p b : ℕ, n = a*(p*b) ∧ 0 < a ∧ p.Prime ∧ 0 < b ∧
      (∀ q : ℕ, q.Prime → q ∣ a → q ≤ p) ∧ (∀ q : ℕ, q.Prime → q ∣ b → p ≤ q) ∧
      Tall 1 (p-1) ∧ LinearTail b := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he : 1 < n := by
      by_contra! hg
      apply h
      intro q hq hd
      have := Nat.le_of_dvd hn hd; have := hq.one_lt; omega
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.minFac_dvd n
    have hu := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have lo (x : ℕ) (hx : x.Prime) (hv : x ∣ n/n.minFac) :=
      Nat.minFac_le_of_dvd hx.two_le (dvd_trans hv (Nat.div_dvd_of_dvd hd))
    by_cases hl : LinearTail (n/n.minFac)
    · refine ⟨1,n.minFac,n/n.minFac,by rw [Nat.one_mul,Nat.mul_div_cancel' hd],
        by decide,hp,hu,fun x _ hv => (Nat.le_of_dvd (by decide) hv).trans hp.pos,lo,?_,hl⟩
      by_contra hh
      apply h
      intro q hq hv
      rw [← Nat.mul_div_cancel' hd] at hv
      rcases hq.dvd_mul.mp hv with hv|hv
      · rw [← (hp.dvd_iff_eq hq.ne_one).mp hv];exact linearExponent hp (hs _ hp hd) hh
      · exact hl _ hq hv
    · obtain ⟨a,p,b,heq,ha,hp',hb,hla,hr,hi⟩ := ih _ (Nat.div_lt_self hn hp.one_lt) hu hl
        (fun x hx hx' => hs x hx (dvd_trans hx' (Nat.div_dvd_of_dvd hd)))
      have hle := lo p hp' (by rw [heq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      refine ⟨n.minFac*a,p,b,by rw [Nat.mul_assoc,← heq,Nat.mul_div_cancel' hd],
        Nat.mul_pos hp.pos ha,hp',hb,?_,hr,hi⟩
      intro x hx hv
      rcases hx.dvd_mul.mp hv with h'|h'
      · exact (Nat.le_of_dvd hp.pos h').trans hle
      · exact hla _ hx h'

end Googology.PFR
