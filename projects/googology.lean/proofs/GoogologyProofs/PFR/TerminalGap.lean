module
public import GoogologyProofs.PFR.Wide

@[expose] public section

namespace Googology.PFR

/-! # A hyperoperation gap at the last required height -/

/-- A single pair of repeated predecessors covers both possible offsets. -/
theorem terminalPair {k p t b : ℕ} (hp : p.Prime) (hi : height p = k+5)
    (hb : 0 < b) (hsb : ¬ Tall (k+5) b) (hbl : b ≤ D (k+3))
    (hp2 : (p-1)*(p-1)+11 ≤ D (k+2)) (hw : topCount (k+2) b+4 < D (k+2))
    (ht : D (k+3) < t*t)
    (he : let y := topCount (k+2) (p-1)*t+topCount (k+2) b
          D (k+3) = y+3 ∨ D (k+3) = y+4) :
    Wide k (finish b (finish ((p-1)^t) t)) := by
  let m := topCount (k+2) (p-1)
  let w := topCount (k+2) b
  change D (k+3) = m*t+w+3 ∨ D (k+3) = m*t+w+4 at he
  have hm : 0 < m := (topRange hp (k+1) hi).1
  have hh : D (k+3) ≤ m*t+w+4 := by omega
  have hl : m*t ≤ D (k+3) := by omega
  have htl := (Nat.le_mul_of_pos_left t hm).trans hl
  have h2 := tReserve _ _ ht
  have h0 := dMin (k+2)
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  have hpl : p-1 ≤ D (k+3) := by
    have := Nat.le_mul_of_pos_left (p-1) h1
    have hx := dMono (show k+2 < k+3 by omega); omega
  obtain ⟨a,q,d,hcut,ha,hd,hq,hhq,hsa,hla,hld⟩ := frontCut (p-1) (k+2) h1 hm
  have hqd : q ∣ p-1 := by rw [hcut]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hqa := Nat.le_of_dvd h1 hqd
  have hqv : height q = k+4 := by have := belowPrime (heightCeil hp hi.le) hq hqd; omega
  have hq2 := (Nat.add_le_add_right (Nat.mul_le_mul (by omega : q-1 ≤ p-1)
    (by omega : q-1 ≤ p-1)) 11).trans hp2
  have hal := (Nat.le_of_dvd h1 (show a ∣ p-1 by rw [hcut]; exact dvd_mul_right _ _)).trans hpl
  obtain ⟨v,hv,hv0,hvo,hf⟩ := twoHeads ha hq hd (by omega : 2 ≤ t) hla hld
  rw [← hcut] at hv hf
  have hvq := Nat.mul_pos hq.pos hv0
  have htq : q*(q*v) ∣ (p-1)^t := by rw [hv]; exact dvd_mul_left _ _
  have hdq : q*v ∣ (p-1)^t := dvd_trans (dvd_mul_left _ _) htq
  have hdv : v ∣ (p-1)^t := dvd_trans (dvd_mul_left _ _) hdq
  have hvq' (x : ℕ) (hx : x.Prime) (hx' : x ∣ q*v) : q ≤ x := by
    rcases hx.dvd_mul.mp hx' with h|h
    · exact ((hq.dvd_iff_eq hx.ne_one).mp h).le
    · exact hvo x hx h
  have hbnd := gapRoom k (p-1) t b hpl htl hbl
  have hn := Nat.pow_pos (n:=t) h1
  have hr (x : ℕ) (hx : x ∣ (p-1)^t) : 22*(x*b)+10 < A (k+2) (D (k+3)) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 22 (Nat.mul_le_mul_right b (Nat.le_of_dvd hn hx))) 10).trans_lt hbnd
  have hs := boundPower _ _ h1 t (heightCeil hp hi.le)
  have count : m*t = topCount (k+2) (q*(q*v)) := by
    have h := topPower h1 (k+2) t
    rw [hv,topProduct _ (Nat.pow_pos ha) (Nat.mul_pos hq.pos hvq),
      belowTop (Nat.pow_pos ha) (boundPower _ _ ha _ hsa),Nat.zero_add,Nat.mul_comm t] at h
    exact h.symm
  rw [hf]
  rcases he with e|e
  · have hz := batchAfter hq k t m w a hqv ha hal hq2 hw ht hl hh htl
    rw [unrollHead hq hvq hvq']
    refine wideTail hq hqv (hqa.trans hpl) hv0 hb (shallowDiv _ _ _ hdv hn hs) hsb hvo
      (hr _ hdv) ?_ hz
    rw [topHead hq hvq hhq] at count
    change topCount (k+2) (q*v)+w+4 = _
    omega
  · have hz := batchBefore k t m w a ha hal hsa hw ht hl hh htl
    refine wideTail hq hqv (hqa.trans hpl) hvq hb (shallowDiv _ _ _ hdq hn hs) hsb hvq'
      (hr _ hdq) ?_ hz
    rw [← count]; exact e.symm

/-- The last height d is selected without assuming anything about the output. -/
theorem lastPivot (n k : ℕ) (hn : 0 < n) (hs : ¬ Tall (k+6) n)
    (ht : need (word n) (k+5) < k+5) : ∃ a p b : ℕ, Pivot n a p b (k+2) (k+5) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he : 1 < n := by
      by_contra! hg
      rw [show n = 1 by omega,word,Nat.primeFactorsList_one,List.map_nil,need] at ht; omega
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.minFac_dvd n
    have hu := Nat.div_pos (Nat.minFac_le hn) hp.pos
    have lo (x : ℕ) (hx : x.Prime) (hv : x ∣ n/n.minFac) :=
      Nat.minFac_le_of_dvd hx.two_le (dvd_trans hv (Nat.div_dvd_of_dvd hd))
    by_cases h : need (word (n/n.minFac)) (k+5) < k+5
    · obtain ⟨a,p,b,heq,ha,hp',hb,hl,hr,hi⟩ := ih _ (Nat.div_lt_self hn hp.one_lt) hu
        (shallowDiv _ _ _ (Nat.div_dvd_of_dvd hd) hn hs) h
      have hle := lo p hp' (by rw [heq]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      refine ⟨n.minFac*a,p,b,by rw [Nat.mul_assoc,← heq,Nat.mul_div_cancel' hd],
        Nat.mul_pos hp.pos ha,hp',hb,?_,hr,hi⟩
      intro x hx hv
      rcases hx.dvd_mul.mp hv with h'|h'
      · exact (Nat.le_of_dvd hp.pos h').trans hle
      · exact hl _ hx h'
    · have hle := needFloor (word (n/n.minFac)) (k+5) (by omega)
      have hv : need (word (n/n.minFac)) (k+5) = k+5 := by omega
      have hl := belowPrime hs hp hd
      have hi : height n.minFac = k+5 := by
        rw [wordStep he,need,hv,back] at ht; split_ifs at ht <;> omega
      exact ⟨1,n.minFac,n/n.minFac,by rw [Nat.one_mul,Nat.mul_div_cancel' hd],
        by decide,hp,hu,fun x _ hv' => (Nat.le_of_dvd (by decide) hv').trans hp.pos,lo,hi,hv⟩

theorem terminalWide {n a p b k : ℕ} (hv : Pivot n a p b (k+2) (k+5)) (u : ℕ)
    (hr : let r := 20*n+20; (r*r)*(r*r) < D (k+2)) : Wide k (finish n u) := by
  have hp := hv.2.2.1
  have hb := hv.2.2.2.1
  have hi : height p = k+5 := hv.2.2.2.2.2.2.1
  obtain ⟨hsb,he⟩ := terminalSuffix k b hb hv.2.2.2.2.2.2.2
  have hpn := Nat.le_mul_of_pos_left (p*b) hv.2.1
  rw [← hv.1] at hpn
  have hp0 := (Nat.le_mul_of_pos_right p hb).trans hpn
  have hb0 := (Nat.le_mul_of_pos_left b hp.pos).trans hpn
  let r := 20*n+20
  have h1 : 0 < r := by unfold r; omega
  have h2 := Nat.le_mul_of_pos_left r h1
  have h3 := (Nat.le_mul_of_pos_left (r*r) (Nat.mul_pos h1 h1)).trans_lt hr
  have h4 := dMono (show k+2 < k+3 by omega)
  have h6 := Nat.mul_le_mul (show p-1 ≤ p by omega) (show p-1 ≤ p by omega)
  have h8 := Nat.mul_le_mul (show p ≤ n+1 by omega) (show p ≤ n+1 by omega)
  have h9 := Nat.mul_le_mul (show 2*(n+1) ≤ r by unfold r; omega) (show 2*(n+1) ≤ r by unfold r; omega)
  rw [Nat.mul_mul_mul_comm,show 2*2 = 4 by decide] at h9
  have h10 := dMin (k+2)
  have hp2 : (p-1)*(p-1)+11 ≤ D (k+2) := by omega
  have hw' := betweenLe (k+1) hb
  rw [he] at hw'
  have hwb : topCount (k+2) b+4 < D (k+2) := by unfold r at *; omega
  have hbl : b ≤ D (k+3) := by unfold r at *; omega
  let t := finish a u+(p-1)
  let m := topCount (k+2) (p-1)
  let w := topCount (k+2) b
  let v := (p-1)^t
  have hp1 := Nat.sub_pos_of_lt hp.one_lt
  have hv0 : 0 < v := Nat.pow_pos hp1
  have ht0 : 0 < t := by unfold t; omega
  have ht : topCount (k+2) v = m*t := by unfold v m; rw [topPower hp1,Nat.mul_comm t]
  have hm : 1 ≤ m ∧ m ≤ p-1 := topRange hp (k+1) hi
  have hpos : 0 < topCount (k+2) v := ht.symm ▸ Nat.mul_pos hm.1 ht0
  rw [pivotRun hv,prime hp]
  by_cases hl : m*t+w+4 < D (k+3)
  · left
    have hle := Nat.le_mul_of_pos_left t hm.1
    have ht' : t < D (k+3) := by omega
    have entry := jointEntry (p:=p) (k+1) t b ht' (by unfold t; omega) hbl
    exact strongUpper k v b 4 t hv0 hb (boundPower _ _ hp1 t (heightCeil hp hi.le)) hsb
      entry (by rw [ht]; unfold w at *; omega)
  have hs := largePrefix (k:=k) hm.2 hp0 (hw'.trans hb0) hr (le_of_not_gt hl)
  by_cases high : D (k+3) ≤ m*t+w+2
  · right
    have hstart : 2*A (k+3) 2 ≤ t := by
      rw [show A (k+3) 2 = D (k+2) from hyperTwo (k+2)]; exact warmSquare _ _ hs
    exact strongLower k v b 2 t hv0 hb hpos hstart (by rw [ht]; unfold w at *; omega)
  exact terminalPair hp hi hb hsb hbl hp2 hwb hs (by
    change D (k+3) = m*t+w+3 ∨ D (k+3) = m*t+w+4; omega)

/-- The size assumption is only on the original input, not on a computed prefix. -/
theorem wideInput (k n : ℕ) (hn : 0 < n)
    (hr : let r := 20*n+20; (r*r)*(r*r) < D (k+2)) : Wide k (finish n 1) := by
  by_cases hh : Tall (k+6) n
  · right
    have hv := tallRise (k:=k+3) hn hh 1
    have hx : A (k+1) (D (k+4)) ≤ A (k+4) 4 := by
      rw [aStep (k+3) 3]; exact aLevel (by omega) _
    exact (hx.trans_lt ((aMono (k+4)) (by omega : 4 < k+3+4))).trans_le hv
  by_cases ht : need (word n) (k+5) < k+5
  · obtain ⟨a,p,b,hv⟩ := lastPivot n k hn hh ht
    exact terminalWide hv 1 hr
  left
  have h := (terminalSuffix k n hn (le_antisymm (needFloor _ _ (by omega)) (le_of_not_gt ht))).1
  have hu := sharpBound (k+3) n 1 hn h
  let r := 20*n+20
  have h1 : 0 < r := by unfold r; omega
  have h2 := (Nat.le_mul_of_pos_left r h1).trans
    (Nat.le_mul_of_pos_left (r*r) (Nat.mul_pos h1 h1))
  have h3 := (h2.trans_lt hr).trans (dMono (by omega : k+2 < k+3))
  have hx := (aMono (k+1)).monotone hu
  have hy := hx.trans (aHigher (k+1) _)
  rw [← aStep (k+2)] at hy
  rw [dStep (k+3)]
  exact hy.trans_lt ((aMono (k+3)) (by unfold r at h3; omega))

/-- The strict gap holds in every subsequent round, with no upper limit on i. -/
theorem roundWide (i : ℕ) :
    A (graham (i+1)-4) (after 52969 (i+1)) < graham (i+2) ∨
    A (graham (i+1)-4) (graham (i+2)) < after 52969 (i+1) := by
  let k := graham (i+1)-5
  have h0 := (grahamLarge i).2
  have h1 := (seedSpace i).2.1
  have he : graham (i+1) = k+5 := by unfold k; omega
  have hr := (seedFourth i).trans_le (dMono.monotone (by omega : seed i-1 ≤ k+2))
  have hd : graham (i+2) = D (k+4) := by rw [← dGraham i,he]; rfl
  rw [afterNext,hd,he]
  exact wideInput k _ (afterPos i) hr

theorem secondWide :
    A (graham 1-4) (after 52969 1) < graham 2 ∨
    A (graham 1-4) (graham 2) < after 52969 1 := roundWide 0

theorem finalWide :
    A (graham 63-4) (F 52969) < graham 64 ∨
    A (graham 63-4) (graham 64) < F 52969 := roundWide 62

theorem roundGap (i : ℕ) :
    after 52969 (i+1) < graham (i+2) ∨ 2*graham (i+2) ≤ after 52969 (i+1) := by
  rcases roundWide i with h|h
  · exact Or.inl ((aSelf _ _).trans h)
  · right
    rw [two_mul]
    exact ((aTwice _ _).trans h).le

theorem secondGap : after 52969 1 < graham 2 ∨ 2*graham 2 ≤ after 52969 1 :=
  roundGap 0

theorem finalGap : F 52969 < graham 64 ∨ 2*graham 64 ≤ F 52969 := roundGap 62

theorem finalNe : F 52969 ≠ graham 64 := by
  have h := finalGap
  have hg := (grahamLarge 64).1
  omega

theorem doubleIff : Question ↔ 2*graham 64 ≤ F 52969 := by
  unfold Question
  have h := finalGap
  have hg := (grahamLarge 64).1
  omega

theorem doubleMilestones : Question ↔ ∀ i < 63, 2*graham (i+2) ≤ after 52969 (i+1) := by
  constructor
  · intro win i hi
    exact (roundGap i).resolve_left (not_lt_of_ge (allMilestones win (i+1) hi).le)
  · exact fun h => doubleIff.mpr (h 62 (by decide))

theorem wideIff : Question ↔ A (graham 63-4) (graham 64) < F 52969 := by
  constructor
  · intro h
    exact finalWide.resolve_left (not_lt_of_ge (lt_trans h (aSelf _ _)).le)
  · exact fun h => (aSelf _ _).trans h

theorem lossIff : ¬ Question ↔ A (graham 63-4) (F 52969) < graham 64 := by
  constructor
  · intro h
    exact finalWide.resolve_right (fun he => h (wideIff.mpr he))
  · exact fun h => not_lt_of_ge ((aSelf _ _).trans h).le

end Googology.PFR
