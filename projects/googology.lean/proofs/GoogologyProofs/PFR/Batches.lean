module
public import GoogologyProofs.PFR.WindowBase

@[expose] public section

namespace Googology.PFR

/-! # Two possible cuts in the first run of highest predecessors -/

theorem tReserve (k t : ℕ) (ht : D (k+3) < t*t) : 2*D (k+2) ≤ t := warmSquare _ _ ht

theorem batchBefore (k t m w v : ℕ) (hv : 0 < v) (hvl : v ≤ D (k+3))
    (hs : ¬ Tall (k+4) v) (hw : w+4 < D (k+2)) (ht : D (k+3) < t*t)
    (hl : m*t ≤ D (k+3)) (hh : D (k+3) ≤ m*t+w+4) (htl : t ≤ D (k+3)) :
    Apart k (finish (v^t) t) := by
  have h := tReserve _ _ ht
  have h0 := dMin (k+2)
  refine batchGap k t m w v t (topCount (k+1) v) 0 hv hvl hs (by omega) le_rfl ?_
    hw ht (by omega) hl hh
  rw [topPower hv,Nat.mul_comm t,Nat.add_zero (topCount (k+1) v * t)]

theorem oddRepeat {v t : ℕ} (hv : 0 < v) (ht : 0 < t) (hs : Tall 1 v) :
    2*(t*t) ≤ finish (v^t) t := by
  obtain ⟨q,hq,hd,h⟩ := hs
  change 1 < q-1 at h
  have ho : q%2 = 1 := by have := hq.eq_two_or_odd; omega
  have hu : 2*t ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have he := copies hq (fun i => 2^i*t) (by
    intro i z hz
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (hz.trans (Nat.le_add_right _ _))).trans (oddPrimeDouble hq ho z))
    (v^t) t t (Nat.pow_pos hv) (pow_dvd_pow_of_dvd hd t) (by simp)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right t hu).trans he

theorem batchAfter {q : ℕ} (hq : q.Prime) (k t m w v : ℕ) (hhq : height q = k+4)
    (hv : 0 < v) (hvl : v ≤ D (k+3)) (hq2 : (q-1)*(q-1)+11 ≤ D (k+2))
    (hw : w+4 < D (k+2)) (ht : D (k+3) < t*t)
    (hl : m*t ≤ D (k+3)) (hh : D (k+3) ≤ m*t+w+4) (htl : t ≤ D (k+3)) :
    Apart k (finish q (finish (v^t) t)) := by
  have h := tReserve _ _ ht
  have h0 := dMin (k+2)
  have h1 := Nat.sub_pos_of_lt hq.one_lt
  by_cases hs : Tall 1 v
  · left
    have he := oddRepeat hv (by omega : 0 < t) hs
    exact (Nat.mul_le_mul_left 2 ((aMono _).monotone
      (by omega : D (k+3) ≤ finish (v^t) t+(q-1)))).trans (retainOne hq (k+1) _ hhq.ge)
  obtain ⟨e,he⟩ := binaryOnly v hv hs
  let r := topCount (k+1) (q-1)
  have hr : r ≤ q-1 := (topRange hq k hhq).2
  have ht' : finish (v^t) t = (e+1)*t := by
    rw [he,← pow_mul,power Nat.prime_two,two,Nat.add_one_mul,Nat.add_comm]
  have hu := Nat.mul_le_mul_right (q-1) hr
  have hqv : q-1 ≤ D (k+3) := by
    have hq' := Nat.le_mul_of_pos_left (q-1) h1
    have := dMono (show k+2 < k+3 by omega); omega
  have hve : e+1 ≤ D (k+3) := by
    rw [he] at hvl
    exact (Nat.lt_pow_self (n:=e) (by decide : 1 < 2)).trans_le hvl
  have hs' := Nat.mul_le_mul hve htl
  have hle := Nat.le_mul_of_pos_left t (show 0 < e+1 by omega)
  rw [ht',prime hq]
  refine batchGap k t m w (q-1) ((e+1)*t+(q-1)) (r*(e+1)) (r*(q-1)) h1 hqv
    (heightCeil hq hhq.le) (by omega) (by omega) ?_ hw ht (by omega) hl hh
  rw [topPower h1,Nat.mul_comm _ (topCount _ _)]
  change r*((e+1)*t+(q-1)) = _
  rw [Nat.mul_add,← Nat.mul_assoc]

theorem twoHeads {a q d t : ℕ} (ha : 0 < a) (hq : q.Prime) (hd : 0 < d) (ht : 2 ≤ t)
    (hl : ∀ x : ℕ, x.Prime → x ∣ a → x ≤ q)
    (hr : ∀ x : ℕ, x.Prime → x ∣ d → q ≤ x) :
    ∃ v : ℕ, (a*(q*d))^t = a^t*(q*(q*v)) ∧ 0 < v ∧
      (∀ x : ℕ, x.Prime → x ∣ v → q ≤ x) ∧
      finish ((a*(q*d))^t) t = finish (q*(q*v)) (finish (a^t) t) := by
  let v := q^(t-2)*d^t
  have hv : 0 < v := Nat.mul_pos (Nat.pow_pos hq.pos) (Nat.pow_pos hd)
  have he : (a*(q*d))^t = a^t*(q*(q*v)) := by
    have eq : q^t = q*(q*q^(t-2)) := by
      conv => lhs; rw [show t = t-2+1+1 by omega,Nat.pow_succ',Nat.pow_succ']
    rw [Nat.mul_pow,Nat.mul_pow,eq,Nat.mul_assoc q,Nat.mul_assoc q]
  have lo (x : ℕ) (hx : x.Prime) (hdx : x ∣ v) : q ≤ x := by
    rcases hx.dvd_mul.mp hdx with h|h
    · exact ((hq.dvd_iff_eq hx.ne_one).mp (hx.dvd_of_dvd_pow h)).le
    · exact hr x hx (hx.dvd_of_dvd_pow h)
  refine ⟨v,he,hv,lo,?_⟩
  rw [he]
  apply joined (q:=q) (Nat.pow_pos ha) (Nat.mul_pos hq.pos (Nat.mul_pos hq.pos hv))
  · exact fun x hx hu => hl x hx (hx.dvd_of_dvd_pow hu)
  · intro x hx hu
    rcases hx.dvd_mul.mp hu with h|h
    · exact ((hq.dvd_iff_eq hx.ne_one).mp h).le
    rcases hx.dvd_mul.mp h with h'|h'
    · exact ((hq.dvd_iff_eq hx.ne_one).mp h').le
    · exact lo x hx h'

end Googology.PFR
