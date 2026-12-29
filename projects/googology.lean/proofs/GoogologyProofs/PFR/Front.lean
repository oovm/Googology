module
public import GoogologyProofs.PFR.FirstOdd

@[expose] public section

namespace Googology.PFR

/-! # Splitting the ordered expansion at its first highest predecessor -/

theorem topProduct (k : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    topCount k (a*b) = topCount k a + topCount k b := by
  have h := (((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map height).filter
    (fun l => decide (k+2 ≤ l))).length_eq
  rw [List.map_append,List.filter_append,List.length_append] at h
  exact h

theorem belowTop {n k : ℕ} (hn : 0 < n) (h : ¬ Tall (k+2) n) : topCount k n = 0 := by
  classical
  by_contra he
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (show ((word n).filter
    (fun j => decide (k+2 ≤ j))) ≠ [] from fun hh => he (by rw [topCount,hh];rfl))
  obtain ⟨ha,hk⟩ := List.mem_filter.mp ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hn.ne').mp hq
  obtain ⟨x,hx,hx',ht⟩ := tallBelow hp (k+2) (by simpa using hk)
  rw [← (hp.dvd_iff_eq hx.ne_one).mp hx'] at ht
  exact h ⟨q,hp,hd,ht⟩

theorem noHigher {n k : ℕ} (h : ∀ q : ℕ, q.Prime → q ∣ n → height q < k+1) :
    ¬ Tall (k+1) n := by
  classical
  rintro ⟨q,hq,hd,ht⟩
  have hu : Tall (k+1) q := ⟨q,hq,dvd_refl _,ht⟩
  have hl : k+1 ≤ height q := Nat.le_findGreatest (P:=fun j => Tall j q)
    (by have := tallSize hq.pos hu; omega) hu
  exact not_le_of_gt (h q hq hd) hl

theorem belowPrime {k n q : ℕ} (h : ¬ Tall (k+1) n) (hq : q.Prime) (hd : q ∣ n) :
    height q < k+1 := by
  by_contra! he
  obtain ⟨x,hx,hx',ht⟩ := tallBelow hq (k+1) he
  rw [← (hq.dvd_iff_eq hx.ne_one).mp hx'] at ht
  exact h ⟨q,hq,hd,ht⟩

theorem terminalSuffix (k b : ℕ) (hb : 0 < b) (ht : need (word b) (k+5) = k+5) :
    ¬ Tall (k+5) b ∧ between (k+1) b = topCount (k+2) b := by
  have bound : ∀ w : List ℕ, need w (k+5) = k+5 → ∀ j ∈ w, j < k+5 := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih =>
      intro he
      have h := needFloor w (k+5) (by omega)
      have he' : a < k+5 ∧ need w (k+5) = k+5 := by
        rw [need,back] at he; split_ifs at he <;> omega
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact he'.1
      · exact ih he'.2 _ hj
  have h := bound _ ht
  constructor
  · apply noHigher
    intro q hq hd
    exact h _ (List.mem_map_of_mem ((Nat.mem_primeFactorsList hb.ne').mpr ⟨hq,hd⟩))
  · have keep (w : List ℕ) (hw : ∀ j ∈ w, j < k+5) :
        w.takeWhile (fun j => decide (j < k+5)) = w := by
      induction w with
      | nil => rfl
      | cons a w ih =>
        rw [List.takeWhile_cons_of_pos (by simpa using hw a (by simp)),
          ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))]
    rw [between,keep _ h]; rfl

/-- Keep the entire run of the first prime achieving the designated height. -/
theorem frontCut (n k : ℕ) (hn : 0 < n) (ht : 0 < topCount k n) :
    ∃ a q d : ℕ, n = a*(q*d) ∧ 0 < a ∧ 0 < d ∧ q.Prime ∧ k+2 ≤ height q ∧
      (¬ Tall (k+2) a) ∧ (∀ x : ℕ, x.Prime → x ∣ a → x ≤ q) ∧
      ∀ x : ℕ, x.Prime → x ∣ d → q ≤ x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he : 1 < n := by
      by_contra! hg
      rw [show n = 1 by omega] at ht; simp [topCount,word] at ht
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.minFac_dvd n
    have hu := Nat.div_pos (Nat.minFac_le hn) hp.pos
    have lo (x : ℕ) (hx : x.Prime) (hv : x ∣ n/n.minFac) :=
      Nat.minFac_le_of_dvd hx.two_le (dvd_trans hv (Nat.div_dvd_of_dvd hd))
    by_cases hi : k+2 ≤ height n.minFac
    · refine ⟨1,n.minFac,n/n.minFac,by rw [Nat.one_mul,Nat.mul_div_cancel' hd],by decide,
        hu,hp,hi,?_,?_,lo⟩
      · exact noHigher (fun x hx hv => by have h := Nat.le_of_dvd (by decide) hv; have := hx.one_lt; omega)
      · exact fun x _ hv => (Nat.le_of_dvd (by decide) hv).trans hp.pos
    · rw [topCount,wordStep he,List.filter_cons_of_neg (by simpa using hi)] at ht
      obtain ⟨a,q,d,h,ha,hb,hq,hh,hs,hl,hr⟩ := ih _ (Nat.div_lt_self hn hp.one_lt) hu ht
      have hle := lo q hq (by rw [h]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      refine ⟨n.minFac*a,q,d,by rw [Nat.mul_assoc,← h,Nat.mul_div_cancel' hd],
        Nat.mul_pos hp.pos ha,hb,hq,hh,?_,?_,hr⟩
      · apply noHigher
        intro x hx hv
        rcases hx.dvd_mul.mp hv with h'|h'
        · rw [← (hp.dvd_iff_eq hx.ne_one).mp h']; omega
        · exact belowPrime hs hx h'
      · intro x hx hv
        rcases hx.dvd_mul.mp hv with h'|h'
        · exact (Nat.le_of_dvd hp.pos h').trans hle
        · exact hl _ hx h'

theorem joined {a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ x : ℕ, x.Prime → x ∣ a → x ≤ q)
    (hr : ∀ x : ℕ, x.Prime → x ∣ b → q ≤ x) (c : ℕ) :
    finish (a*b) c = finish b (finish a c) := by
  by_cases h : b = 1
  · rw [h,Nat.mul_one,finish.eq_1 1,dite_eq_right (by decide)]
  exact split hb (hr _ (Nat.minFac_prime h) (Nat.minFac_dvd _)) _ _ hl ha

theorem unrollHead {q d : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hr : ∀ x : ℕ, x.Prime → x ∣ d → q ≤ x) (c : ℕ) :
    finish (q*d) c = finish d (finish q c) :=
  joined hq.pos hd (fun _ _ hv => Nat.le_of_dvd hq.pos hv) hr c

theorem topHead {q d k : ℕ} (hq : q.Prime) (hd : 0 < d) (hh : k+2 ≤ height q) :
    topCount k (q*d) = 1 + topCount k d := by
  rw [topProduct _ hq.pos hd]
  have h : topCount k q = 1 := by
    rw [topCount,word,Nat.primeFactorsList_prime hq,List.map_cons,
      List.filter_cons_of_pos (by simpa using hh)]; rfl
  rw [h]

end Googology.PFR
