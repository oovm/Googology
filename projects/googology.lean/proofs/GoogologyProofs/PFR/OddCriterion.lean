module
public import GoogologyProofs.PFR.OddSignal

@[expose] public section

namespace Googology.PFR

/-! ## An exact test for odd output, including recursively generated odd primes -/

/-- Every node of the odd-prime descent has even two-adic valuation at its predecessor. -/
inductive Clear : ℕ → Prop where
  | intro {p : ℕ} : (p-1).factorization 2 % 2 = 0 →
      (∀ q : ℕ, q.Prime → q ∣ p-1 → q ≠ 2 → Clear q) → Clear p

def ClearInput (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → Clear p

theorem clearNode {p : ℕ} : Clear p ↔ (p-1).factorization 2 % 2 = 0 ∧ ClearInput (p-1) := by
  constructor
  · rintro ⟨hv,hc⟩;exact ⟨hv,hc⟩
  · rintro ⟨hv,hc⟩;exact .intro hv hc

theorem clearOne : ClearInput 1 := by
  intro p hp hd;exact False.elim (hp.ne_one (Nat.dvd_one.mp hd))

theorem clearMul {a b : ℕ} : ClearInput (a*b) ↔ ClearInput a ∧ ClearInput b := by
  constructor
  · intro h
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨ha,hb⟩ p hp hd
    exact (hp.dvd_mul.mp hd).elim (ha p hp) (hb p hp)

theorem clearPower {a t : ℕ} (ht : 0 < t) : ClearInput (a^t) ↔ ClearInput a := by
  constructor
  · exact fun h p hp hd => h p hp (dvd_pow hd ht.ne')
  · exact fun h p hp hd => h p hp (hp.dvd_of_dvd_pow hd)

theorem clearPrime {p : ℕ} (hp : p.Prime) : ClearInput p ↔ (p ≠ 2 → Clear p) := by
  constructor
  · exact fun h => h _ hp (dvd_refl p)
  · intro h q hq hd
    rw [← (hp.dvd_iff_eq hq.ne_one).mp hd];exact h

theorem oddProduct (u v : ℕ) :
    (u+u*v)%2 = 1 ↔ u%2 = 1 ∧ v%2 = 0 := by
  rw [Nat.add_mod,Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one u with hu|hu <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv|hv <;> simp [hu,hv]

theorem oddCriterion (n c : ℕ) (hn : 0 < n) :
    finish n c%2 = 1 ↔ (c+n.factorization 2)%2 = 1 ∧ ClearInput n := by
  induction n, c using finish.induct with
  | case2 n c h =>
    rw [finish,dite_eq_right h,show n = 1 by omega,Nat.factorization_one]
    simp [clearOne]
  | case1 n c h p t ih =>
    have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have hd : p ∣ n := Nat.minFac_dvd n
    have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hr := Nat.pow_pos (n:=t) (Nat.sub_pos_of_lt hp.one_lt)
    have ht : 0 < t := by change 0 < c+(p-1);have := hp.one_lt;omega
    have he : ClearInput n ↔ (p ≠ 2 → Clear p) ∧ ClearInput (n/p) := by
      rw [← clearPrime hp,← clearMul,Nat.mul_div_cancel' hd]
    rw [finish,dite_eq_left h]
    change finish (n/p*(p-1)^t) t%2 = 1 ↔ _
    rw [ih (Nat.mul_pos hq hr),clearMul,clearPower ht,he,Nat.factorization_mul hq.ne' hr.ne',
      Nat.factorization_div hd,Nat.factorization_pow,Finsupp.add_apply,Finsupp.tsub_apply,
      Finsupp.smul_apply,smul_eq_mul]
    rcases hp.eq_two_or_odd with ha|ha
    · have hh := hp.factorization_pos_of_dvd hn.ne' hd
      have eq : t = c+1 := by change c+(p-1) = _;omega
      rw [ha] at hh ⊢
      rw [Nat.prime_two.factorization_self,show 2-1 = 1 by rfl,Nat.factorization_one]
      simp only [Finsupp.zero_apply,Nat.mul_zero,Nat.add_zero,clearOne,and_true,ne_eq,
        not_true_eq_false,false_implies,true_and]
      rw [show t+(n.factorization 2-1) = c+n.factorization 2 by omega]
    · have h2 := hp.two_le
      have h3 : ¬ 2 ∣ n := fun h' => by
        have hh : p ≤ 2 := Nat.minFac_le_of_dvd (by decide) h'
        omega
      have hu : p ≠ 2 := by omega
      have te : t%2 = c%2 := by change (c+(p-1))%2 = _;omega
      rw [Nat.factorization_eq_zero_of_not_dvd h3,Nat.zero_sub,Nat.zero_add,Nat.add_zero,
        oddProduct,te,imp_iff_right hu,clearNode]
      tauto

end Googology.PFR
