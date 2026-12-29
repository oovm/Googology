module
public import GoogologyProofs.PFR.Crossing

@[expose] public section

namespace Googology.PFR

/-! ## An exact decision at any sufficiently high reverse-scan pivot -/

theorem smallerFourth {a n j : ℕ} (ha : a ≤ n)
    (hr : let w := 20*n+20; (w*w)*(w*w) < D j) :
    let w := 20*a+20; (w*w)*(w*w) < D j := by
  have h := Nat.mul_le_mul (by omega : 20*a+20 ≤ 20*n+20) (by omega : 20*a+20 ≤ 20*n+20)
  exact (Nat.mul_le_mul h h).trans_lt hr

theorem pivotDecision {n a p b j d : ℕ} (hv : Pivot n a p b (j+3) d) (hd : 2 ≤ d)
    (hr : let w := 20*n+20; (w*w)*(w*w) < D (j+2)) :
    D (d-1) ≤ finish n 1 ↔ D (j+4) < finish a 1 := by
  have ha := hv.2.1
  have hp := hv.2.2.1
  have hb := hv.2.2.2.1
  have hq := Nat.le_mul_of_pos_right a (Nat.mul_pos hp.pos hb)
  rw [← hv.1] at hq
  constructor
  · intro h
    have h4 : (20*n+20)*(20*n+20)*((20*n+20)*(20*n+20)) < D (j+2) := hr
    have hw := localWindow hv 1 (h4.trans (dMono (by omega : j+2 < j+3+1))) h
    have h0 : 20 ≤ 20*n+20 := by omega
    have h1 := (Nat.le_mul_of_pos_left (20*n+20) (by omega : 0 < 20*n+20)).trans_lt hw.1
    rcases wideInput j a ha (smallerFourth hq hr) with low|high
    · have hsq := squareFour (j+1) (finish a 1) (by omega)
      have := hw.2.2
      change D (j+4) < finish a 1 * finish a 1 at this
      omega
    · exact (aSelf _ _).trans high
  · intro h
    rw [pivotRun hv]
    have ht := trigger hp (j+3) (finish a 1) hv.2.2.2.2.2.2.1.ge (h.le.trans (Nat.le_add_right _ _))
    have hu := suffixLower _ _ d (j+3+3) hb hd (by omega) hv.2.2.2.2.2.2.2.le ht
    omega

theorem pivotStrict {n a p b j d : ℕ} (hv : Pivot n a p b (j+3) d) (hd : 2 ≤ d)
    (hr : let w := 20*n+20; (w*w)*(w*w) < D (j+2)) :
    D (d-1) < finish n 1 ↔ D (j+4) < finish a 1 := by
  refine ⟨fun h => (pivotDecision hv hd hr).mp h.le,fun h => ?_⟩
  have hp := hv.2.2.1
  have ht := trigger hp (j+3) (finish a 1) hv.2.2.2.2.2.2.1.ge (h.le.trans (Nat.le_add_right _ _))
  have hu := suffixLower _ _ d (j+3+3) hv.2.2.2.1 hd (by omega) hv.2.2.2.2.2.2.2.le ht
  rw [pivotRun hv]; have := dMin (d-1); omega

/-! ## Composition of ordered segments -/

theorem orderedWord {a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ x : ℕ, x.Prime → x ∣ a → x ≤ q) (hr : ∀ x : ℕ, x.Prime → x ∣ b → q ≤ x) :
    word (a*b) = word a ++ word b := by
  have hp := Nat.perm_primeFactorsList_mul ha.ne' hb.ne'
  have ho : List.Pairwise (· ≤ ·) (a.primeFactorsList ++ b.primeFactorsList) := by
    refine List.pairwise_append.mpr ⟨(Nat.primeFactorsList_sorted _).pairwise,
      (Nat.primeFactorsList_sorted _).pairwise,?_⟩
    intro x hx y hy
    obtain ⟨hx',hd⟩ := (Nat.mem_primeFactorsList ha.ne').mp hx
    obtain ⟨hy',he⟩ := (Nat.mem_primeFactorsList hb.ne').mp hy
    exact (hl _ hx' hd).trans (hr _ hy' he)
  have h := hp.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (Nat.primeFactorsList_sorted _).pairwise ho
  rw [word,h,List.map_append];rfl

theorem needJoin (l w : List ℕ) (d : ℕ) :
    need (l ++ w) d = need l (need w d) := by
  induction l with
  | nil =>
    have h : 1 ≤ need w d := by
      cases w with
      | nil => simp [need]
      | cons x w => rw [need]; unfold back;split_ifs <;> omega
    rw [List.nil_append,need,max_eq_right h]
  | cons h l ih => rw [List.cons_append,need,ih,need]

theorem extendPivot {a p v b n q k r d : ℕ} (hv : Pivot n a p v k r)
    (hb : 0 < b) (hl : ∀ x : ℕ, x.Prime → x ∣ n → x ≤ q)
    (hr : ∀ x : ℕ, x.Prime → x ∣ b → q ≤ x) (he : need (word b) d = r) :
    Pivot (n*b) a p (v*b) k d := by
  obtain ⟨h,ha,hp,hv,h1,h2,h3,h4⟩ := hv
  have hpq := hl p hp (by rw [h];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hle : ∀ x : ℕ, x.Prime → x ∣ v → x ≤ q := by
    intro x hx hd
    exact hl _ hx (by rw [h]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
  refine ⟨by rw [h, Nat.mul_assoc,Nat.mul_assoc],ha,hp,Nat.mul_pos hv hb,h1,?_,h3,?_⟩
  · intro x hx hd
    rcases hx.dvd_mul.mp hd with hh|hh
    · exact h2 _ hx hh
    · exact hpq.trans (hr _ hx hh)
  · rw [orderedWord hv hb hle hr,needJoin,he,h4]

/-- The suffix fixes an exact threshold for the prefix, even if no pivot is specified. -/
theorem suffixDecision {a b q j d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 2 ≤ d)
    (hl : ∀ x : ℕ, x.Prime → x ∣ a → x ≤ q) (hr : ∀ x : ℕ, x.Prime → x ∣ b → q ≤ x)
    (he : need (word b) d = j+6)
    (hw : let w := 20*(a*b)+20; (w*w)*(w*w) < D (j+2)) :
    D (d-1) < finish (a*b) 1 ↔ D (j+5) < finish a 1 := by
  have hle := Nat.le_mul_of_pos_right a hb
  have hu := smallerFourth hle hw
  have hp : (20*a+20)*(20*a+20)*((20*a+20)*(20*a+20)) < D (j+2) := hu
  have hs := hp.trans (dMono (by omega : j+2 < j+1+2))
  constructor
  · intro h
    by_cases ht : Tall (j+7) a
    · have h1 := tallRise (k:=j+4) ha ht 1
      exact (aMono (j+5) (by omega : 3 < j+4+4)).trans_le h1
    by_cases h1 : need (word a) (j+6) < j+6
    · obtain ⟨x,p,v,hv⟩ := lastPivot a (j+1) ha ht h1
      exact (pivotStrict hv (by omega) hu).mpr ((pivotDecision (extendPivot hv hb hl hr he) hd hw).mp h.le)
    have h2 := needFloor (word a) (j+6) (by omega)
    have h3 : need (word (a*b)) d = j+6 := by
      rw [orderedWord ha hb hl hr,needJoin,he];omega
    have h4 : 11*(a*b)+5 < D (j+2) := by
      let w := 20*(a*b)+20
      have hh : 0 < w := by unfold w;omega
      exact (show 11*(a*b)+5 < w by unfold w;omega).trans_le
        ((Nat.le_mul_of_pos_left w hh).trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hh hh)).trans hw.le))
    have h5 : Upper (j+3) (a*b) 1 :=
      ⟨a*b+5,le_rfl,by change _ < D (j+2);omega,by have := aSelf (j+3-1) (a*b+5);omega⟩
    exact False.elim (not_lt_of_ge h.le (cold _ _ _ _ (Nat.mul_pos ha hb) (by omega) h5 (by omega)))
  · intro h
    have ht := (wideInput (j+1) a ha hs).resolve_left
      (fun h' => not_lt_of_ge h.le ((aSelf _ _).trans h'))
    have h1 : D (j+5)+D (j+5) < finish a 1 := (aTwice _ _).trans ht
    have h2 : 2*D (j+6-1) ≤ finish a 1 := by change 2*D (j+5) ≤ _;omega
    rw [joined ha hb hl hr]
    have := suffixLower b _ d (j+6) hb hd (by omega) he.le h2
    have := dMin (d-1);omega

end Googology.PFR
