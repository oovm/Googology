module
public import GoogologyProofs.PFR.OrbitPrimes

@[expose] public section

namespace Googology.PFR

/-! ## A slope support bound in terms of the counter, not a fixed prime cutoff -/

set_option maxRecDepth 4096

def ShortSlopes (u m : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ m → ∃ j : ℕ, 2^(2^j) ≤ u ∧ r ∣ 2^j+1

def Miss (m x y : ℕ) : Prop :=
  y < m*x ∨ ∃ a : ℕ, a%2 = 1 ∧ a ∣ m ∧ ¬ a ∣ y

def OnlyThree (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 3

theorem missAfterRemoval {m x y w v : ℕ} (h : Miss m x y) (hw : w ≤ y)
    (hd : w ∣ 2^v*y) : w ≠ m*x := by
  intro he
  rcases h with h|⟨a,ha,hm,hy⟩
  · omega
  · apply hy
    rw [he] at hd
    exact oddDivisorCancel ha ((dvd_mul_of_dvd_left hm x).trans hd)

theorem shortSlopeBlock {q e u : ℕ} (hq : q.Prime) (hl : 2 < q) (he : q-1 = 2^e)
    (hu : q ≤ u) (t : ℕ) : ShortSlopes u ((e+1)^t) := by
  obtain ⟨j,rfl,_⟩ := blockIndex hq hl he
  exact fun r hr hd => ⟨j,by omega,hr.dvd_of_dvd_pow hd⟩

theorem shortSlopesMul {u m n : ℕ} (hm : ShortSlopes u m) (hn : ShortSlopes u n) :
    ShortSlopes u (m*n) :=
  fun r hr hd => (hr.dvd_mul.mp hd).elim (hm r hr) (hn r hr)

theorem blockShift {Q q e : ℕ} (hq : q.Prime) (hl : 2 < q) (hu : q ≤ Q)
    (he : q-1 = 2^e) (t z : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2*Q ∧ (q = 3 → d = 4) ∧
      (finish q)^[t] z+d = (e+1)^t*(z+d) := by
  by_cases h3 : q = 3
  · subst q
    have he1 : e = 1 := by
      exact (Nat.pow_right_injective (by decide : 1 < 2)) (show 2^e = 2^1 by omega)
    subst e
    exact ⟨4,by decide,by omega,fun _ => rfl,by rw [three,Nat.mul_comm]⟩
  · obtain ⟨d,hd,hc,h⟩ := movingAction hq hl hu he t z
    exact ⟨d,hd,hc,fun h => (h3 h).elim,h⟩

theorem shiftRoom {q Q t e : ℕ} (hl : 2 < q) (he : q-1 = 2^e)
    (ht : Q ≤ t) (ht' : 3 ≤ t) : 2^t ≤ (e+1)^t ∧ 2*Q < (e+1)^t := by
  have h0 : 0 < e := by by_contra! h;rw [show e = 0 by omega,pow_zero] at he;omega
  have h := Nat.pow_le_pow_left (by omega : 2 ≤ e+1) t
  refine ⟨h,lt_of_lt_of_le ?_ h⟩
  have hh (k : ℕ) (hk : 3 ≤ k) : 2*k < 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ];omega
  have := hh t ht';omega

theorem oddBlockMiss {q e A d y z : ℕ} (hq : q.Prime) (hl : 3 < q) (he : q-1 = 2^e)
    {t : ℕ} (ha : A = (e+1)^t) (hd : 0 < d) (hd' : d < A)
    (hy : y+d = A*(z+d)) (M x : ℕ) : Miss (A*M) x y := by
  obtain ⟨j,hj,_⟩ := blockIndex hq (by omega) he
  have h0 : 0 < j := by by_contra! h;rw [show j = 0 by omega,pow_zero] at hj;subst e;norm_num at he;omega
  have he2 : 2 ∣ e := hj.symm ▸ dvd_pow_self 2 h0.ne'
  have ho : Odd A := by rw [ha];exact (Nat.odd_iff.mpr (by omega : (e+1)%2 = 1)).pow
  refine Or.inr ⟨A,Nat.odd_iff.mp ho,dvd_mul_right _ _,?_⟩
  intro h
  have h1 : A ∣ y+d := by rw [hy];exact dvd_mul_right _ _
  exact (not_le.mpr hd') (Nat.le_of_dvd hd ((Nat.dvd_add_right h).mp h1))

end Googology.PFR
