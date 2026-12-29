module
public import GoogologyProofs.PFR.Reduction

@[expose] public section

namespace Googology.PFR

/-! ## The least prime reaching each crossed height has exponent one. -/

/-- The first prime in numerical order that reaches height r hits r exactly,
and occurs only once in the entire input. -/
def SimpleRecord (n r p : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ height p = r ∧ n.factorization p = 1 ∧
    ∀ q : ℕ, q.Prime → q ∣ n → r ≤ height q → p ≤ q

theorem pivotRecord {n a p b k d : ℕ} (hv : Pivot n a p b k d)
    (hn : 1 < need (word n) d) : SimpleRecord n (k+3) p := by
  rw [readPrefix hv] at hn
  obtain ⟨he,ha,hp,hb,_,hr,hh,ht⟩ := hv
  have small := demandCeiling ha (show 1 ≤ k+2 by omega) hn
  have hpa : ¬p ∣ a := fun h => by have := small p hp h; omega
  have hpb : ¬p ∣ b := by
    intro h
    have h1 := hp.one_lt.trans_le (Nat.le_of_dvd hb h)
    have heq : b.minFac = p := le_antisymm (Nat.minFac_le_of_dvd hp.two_le h)
      (hr _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd b))
    rw [wordStep h1, heq, hh, need] at ht
    unfold back at ht
    split_ifs at ht <;> omega
  rw [he]
  refine ⟨hp,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,hh,?_,?_⟩
  · rw [Nat.factorization_mul ha.ne' (Nat.mul_pos hp.pos hb).ne',
        Nat.factorization_mul hp.ne_zero hb.ne',Finsupp.add_apply,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpa, Nat.factorization_eq_zero_of_not_dvd hpb,
        hp.factorization_self]
    decide
  · intro q hq hd hqk
    rcases hq.dvd_mul.mp hd with h|h
    · have := small q hq h; omega
    rcases hq.dvd_mul.mp h with h|h
    · exact ((hp.dvd_iff_eq hq.ne_one).mp h).le
    · exact hr _ hq h

theorem scannedRecord {n d r : ℕ} (hn : 0 < n) (hr : 3 ≤ r) (hd : r ≤ d)
    (hl : 1 < need (word n) d) (hu : need (word n) d < r) :
    ∃ p : ℕ, SimpleRecord n r p := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, r = k+3 := ⟨r-3,by omega⟩
  obtain ⟨a,p,b,hv⟩ := readPivot hn hd hl hu
  exact ⟨p,pivotRecord hv hl⟩

theorem recordStrict {n r s p q : ℕ} (hp : SimpleRecord n r p) (hq : SimpleRecord n s q)
    (h : r < s) : p < q := by
  have hle := hp.2.2.2.2 q hq.1 hq.2.1 (h.le.trans hq.2.2.1.ge)
  exact lt_of_le_of_ne hle (by intro he;rw [← hp.2.2.1,← hq.2.2.1,he] at h;omega)

theorem secondRecords (hl : 1 < need (word rest) (graham 1))
    (hu : need (word rest) (graham 1) ≤ 5) (r : ℕ) (hr : 6 ≤ r) (hd : r ≤ graham 1) :
    ∃ p : ℕ, SimpleRecord rest r p :=
  scannedRecord restPos (by omega) hd hl (by omega)

/-- A failed record test in even one required height removes the middle branch. -/
theorem secondRecordTest {r : ℕ} (hr : 6 ≤ r) (hd : r ≤ graham 1)
    (h : ¬∃ p : ℕ, SimpleRecord rest r p) :
    (graham 2 < after 52969 1 ↔ need (word rest) (graham 1) ≤ 1) ∧
    (1 < need (word rest) (graham 1) → F 52969 < graham 64) := by
  have hm (hl : 1 < need (word rest) (graham 1)) : 5 < need (word rest) (graham 1) :=
    lt_of_not_ge fun hu => h (secondRecords hl hu r hr hd)
  have he : graham 2 < after 52969 1 ↔ need (word rest) (graham 1) ≤ 1 := by
    rw [secondCriterion]
    exact ⟨fun ht => ht.elim id (fun hc => False.elim (not_lt_of_ge hc.2.1 (hm hc.1))), Or.inl⟩
  refine ⟨he,fun hl => ?_⟩
  rcases finalGap with hh|hh
  · exact hh
  · exact False.elim (not_lt_of_ge (he.mp (allMilestones (doubleIff.mpr hh) 1 (by decide))) hl)

end Googology.PFR
