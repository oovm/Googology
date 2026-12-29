module
public import GoogologyProofs.PFR.Separation

@[expose] public section

namespace Googology.PFR

/-! # The first highest predecessor after the binary part -/

theorem kickCopies (k n c : ℕ) (hn : 0 < n) (ht : 0 < topCount (k+1) n)
    (hc : D (k+2) ≤ c+2^(k+3)) :
    2*A (k+2) (topCount (k+1) n+3) ≤ finish n c := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases he : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hq := Nat.div_pos (Nat.minFac_le hn) hp.pos
      rw [consume he]
      rw [topCount,wordStep he] at ht ⊢
      by_cases hi : k+3 ≤ height n.minFac
      · have hsize := tallMass hp.pos (tallBelow hp (k+3) hi)
        have hu := retainOne hp k c hi
        have hv : 2*A (k+2) 4 ≤ finish n.minFac c := by
          rw [aStep (k+1) 3]
          have ha : D (k+2) ≤ c+(n.minFac-1) := by omega
          exact (Nat.mul_le_mul_left 2 ((aMono _).monotone ha)).trans hu
        rw [List.filter_cons_of_pos (by simpa using hi),List.length_cons,
          Nat.add_assoc, Nat.add_comm _ (1+3)]
        exact topCopies (k+1) _ 4 _ hq hv
      · rw [List.filter_cons_of_neg (by simpa using hi)] at ht ⊢
        exact ih _ (Nat.div_lt_self hn hp.one_lt) _ hq ht
          (hc.trans (Nat.add_le_add_right (noDecrease _ _ hp.pos) _))
    · rw [show n = 1 by omega] at ht
      simp [topCount,word] at ht

theorem binaryTop (k e : ℕ) : topCount (k+1) (2^e) = 0 := by
  have hh := tallMass Nat.prime_two.pos (heightSpec Nat.prime_two)
  have he := Nat.lt_pow_self (n:=height 2) (by decide : 1 < 2)
  have h : height 2 < k+3 := by omega
  rw [topPower (by decide : 0 < 2),topCount,word,Nat.primeFactorsList_prime Nat.prime_two,
    List.map_cons,List.filter_cons_of_neg (by simpa using h)]
  simp

theorem peelBinary {n z : ℕ} (k e c : ℕ) (hz : 0 < z) (he : n = 2^e*z)
    (ht : 0 < topCount (k+1) n) :
    topCount (k+1) n = topCount (k+1) z ∧ finish n c = finish z (c+e) := by
  rw [he]
  have h : topCount (k+1) (2^e*z) = topCount (k+1) z := by
    have hu := (((Nat.perm_primeFactorsList_mul (Nat.two_pow_pos e).ne' hz.ne').map height).filter
      (fun h => decide (k+1+2 ≤ h))).length_eq
    rw [List.map_append,List.filter_append,List.length_append] at hu
    exact hu.trans (congrArg (fun j => j+topCount (k+1) z) (binaryTop k e) |>.trans (Nat.zero_add _))
  have h1 : z ≠ 1 := by
    rw [he,h] at ht
    intro h0
    simp [h0,topCount,word] at ht
  refine ⟨h,?_⟩
  rw [split hz (Nat.minFac_prime h1).two_le _ _ (fun _ hq hd =>
    Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow hd)) (Nat.two_pow_pos e),
    power Nat.prime_two,two]

theorem binaryKick {p : ℕ} (hp : p.Prime) (k c e : ℕ) (hi : height p = k+4)
    (hd : 2^e ∣ p-1) (hc : D (k+2) ≤ (e+1)*(c+(p-1))+2^(k+3)) :
    2*A (k+2) (topCount (k+1) (p-1)*(c+(p-1))+3) ≤ finish p c := by
  let t := c+(p-1)
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  have hh := Nat.div_pos (Nat.le_of_dvd h1 hd) (Nat.two_pow_pos e)
  have he : (p-1)^t = 2^(e*t)*((p-1)/2^e)^t := by
    rw [pow_mul,← Nat.mul_pow,Nat.mul_div_cancel' hd]
  have ht : topCount (k+1) ((p-1)^t) = topCount (k+1) (p-1)*t := by
    rw [topPower h1,Nat.mul_comm]
  have hu : 0 < topCount (k+1) ((p-1)^t) := by
    rw [ht]
    exact Nat.mul_pos (topRange hp _ hi).1 (by unfold t; omega)
  obtain ⟨hl,hr⟩ := peelBinary k _ t (Nat.pow_pos hh) he hu
  rw [prime hp,hr,← ht,hl]
  apply kickCopies k _ _ (Nat.pow_pos hh) (hl ▸ hu)
  rw [Nat.add_comm t,← Nat.add_one_mul]; exact hc

theorem kickedSide {n a p b k d u : ℕ} (hv : Pivot n a p b (k+1) d)
    (hd : 2 ≤ d) (hbq : b ≤ D (k+2)) (hf : finish n u < 2*D (d-1))
    (hh : 2*A (k+2) (topCount (k+1) (p-1)*(finish a u+(p-1))+3) ≤ finish p (finish a u)) :
    weight k p b (finish a u)+3 < D (k+2) := by
  rw [pivotRun hv] at hf
  obtain ⟨_,_,hp,hb,_,_,hi,ht⟩ := hv
  have hl := (blockedStep _ (k+1) _ _ _ hp hb hd hi.ge ht.le hf).1
  let v := topCount (k+1) (p-1)*(finish a u+(p-1))
  have hu := pivotSlack hp k _ b hi.le hl hb hbq
  have hs : Slack k b (finish p (finish a u)) (v+1+4) := by
    obtain ⟨x,hx,hg,ht'⟩ := hu
    exact ⟨x,hx,hg.trans_le ((aMono _).monotone (by unfold v; omega)),ht'⟩
  have h := (passage b _ k d (v+1) hb hbq ht hd hs hh).1 hf
  change v+between k b+3 < D (k+2)
  omega

theorem secondObstruction {a p b k : ℕ} (hv : Pivot rest a p b (k+1) (graham 1))
    (hk : 2 ≤ k) (hw : graham 2 ≤ after 52969 1) (hf : after 52969 1 < 2*graham 2)
    (e : ℕ) (he : 2^e ∣ p-1) (hw' : between k b%2 = 0)
    (hsmall : between k b+3 ≤ 2^(k+3)) :
    e+2 ≤ topCount (k+1) (p-1) := by
  have hex := secondExact hv hk hw hf
  rw [hw',Nat.add_zero,weight] at hex
  have hs := (Nat.le_mul_of_pos_left b hv.2.2.1.pos).trans (Nat.le_mul_of_pos_left (p*b) hv.2.1)
  rw [← hv.1] at hs
  have h0 : rest ≤ finish 52969 0 := by
    have hm : 17*rest = M := Nat.mul_div_cancel' hit17
    have hh : finish 52969 0 = 12*M := by unfold M; have := firstMod; omega
    omega
  have h1 : 11*finish 52969 0+5 < D (k+2) :=
    firstSpace.trans_le (dMono.monotone (by omega : 5-1 ≤ k+2))
  have ha : after 52969 1 = finish rest 130 := second130
  rw [ha,← show D (graham 1-1) = graham 2 from dGraham 0] at hf
  by_contra! hg
  have hu := Nat.mul_le_mul_right (finish a 130+(p-1)) (by omega : topCount (k+1) (p-1) ≤ e+1)
  have ht := kickedSide hv (le_trans (by decide) (grahamLarge 1).1) (by omega) hf
    (binaryKick hv.2.2.1 k _ e hv.2.2.2.2.2.2.1 he (by omega))
  unfold weight at ht
  omega

theorem earlyCopies {q : ℕ} (hq : q.Prime) (ho : q%2 = 1) (k n r c : ℕ)
    (hn : 0 < n) (hd : q^r ∣ n)
    (hs : ∀ x : ℕ, x.Prime → x ∣ n → x ≤ q → height x < k+3)
    (hc : 2*D (k+2) ≤ 2^r*c) :
    2*A (k+2) (topCount (k+1) n+3) ≤ finish n c := by
  induction n using Nat.strong_induction_on generalizing r c with
  | ind n ih =>
    cases r with
    | zero =>
      rw [pow_zero,Nat.one_mul] at hc
      rw [Nat.add_comm (topCount (k+1) n)]
      exact topCopies (k+1) _ 3 _ hn hc
    | succ r =>
      have hq' := dvd_trans (dvd_pow_self q (Nat.succ_ne_zero r)) hd
      have he := hq.one_lt.trans_le (Nat.le_of_dvd hn hq')
      have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hv := Nat.minFac_dvd n
      have hpos := Nat.div_pos (Nat.minFac_le hn) hp.pos
      have hl := Nat.div_lt_self hn hp.one_lt
      have hi := hs _ hp hv (Nat.minFac_le_of_dvd hq.two_le hq')
      have hh (x : ℕ) (hx : x.Prime) (ha : x ∣ n/n.minFac) :=
        hs x hx (dvd_trans ha (Nat.div_dvd_of_dvd hv))
      rw [topCount,wordStep he,List.filter_cons_of_neg (by simpa using hi),consume he]
      by_cases eq : n.minFac = q
      · have hd' : q^r ∣ n/n.minFac := by
          apply Nat.dvd_of_mul_dvd_mul_left hp.pos
          rw [Nat.mul_div_cancel' hv,eq,← Nat.pow_succ']; exact hd
        apply ih _ hl r _ hpos hd' hh
        rw [Nat.pow_succ,Nat.mul_assoc] at hc
        rw [eq]
        exact hc.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)).trans
          (oddPrimeDouble hq ho c)))
      · have hcp : q.Coprime n.minFac := hq.coprime_iff_not_dvd.mpr
          (fun h => eq ((hp.dvd_iff_eq hq.ne_one).mp h))
        have hd' : q^(r+1) ∣ n/n.minFac := (hcp.pow_left _).dvd_of_dvd_mul_left
          (by rw [Nat.mul_div_cancel' hv]; exact hd)
        exact ih _ hl _ _ hpos hd' hh (hc.trans (Nat.mul_le_mul_left _ (noDecrease _ _ hp.pos)))

theorem oddKick {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : q%2 = 1)
    (hd : q ∣ p-1) (k c : ℕ) (hc : D (k+2) < c*c)
    (hs : ∀ x : ℕ, x.Prime → x ∣ p-1 → x ≤ q → height x < k+3) :
    2*A (k+2) (topCount (k+1) (p-1)*(c+(p-1))+3) ≤ finish p c := by
  let t := c+(p-1)
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  have ht : 0 < t := by unfold t; omega
  have ht2 : 2*t ≤ 2^t := by
    suffices ∀ j : ℕ, 1 ≤ j → 2*j ≤ 2^j from this _ ht
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have hv : 2*D (k+2) ≤ 2^t*t := by
    have hct : c ≤ t := by unfold t; omega
    have h := Nat.mul_le_mul_left 2 (hc.le.trans (Nat.mul_le_mul hct hct))
    rw [← Nat.mul_assoc] at h
    exact h.trans (Nat.mul_le_mul_right _ ht2)
  have hh := earlyCopies hq ho k _ _ _ (Nat.pow_pos h1) (pow_dvd_pow_of_dvd hd t)
    (fun x hx h => hs x hx (hx.dvd_of_dvd_pow h)) hv
  rw [topPower h1,Nat.mul_comm t] at hh
  rw [prime hp]; exact hh

theorem firstOddHigh {a p b k q : ℕ} (hv : Pivot rest a p b (k+1) (graham 1)) (hk : 2 ≤ k)
    (hw : graham 2 ≤ after 52969 1) (hf : after 52969 1 < 2*graham 2)
    (hw' : between k b%2 = 0) (hq : q.Prime) (ho : q%2 = 1) (hd : q ∣ p-1)
    (hmin : ∀ x : ℕ, x.Prime → x ∣ p-1 → x%2 = 1 → q ≤ x) :
    height q = k+3 := by
  have hp := hv.2.2.1
  have hi : height p = k+4 := hv.2.2.2.2.2.2.1
  have hle : height q ≤ k+3 := by
    by_contra! hg
    obtain ⟨x,hx,hx',ht⟩ := tallBelow hq (k+4) hg
    rw [← (hq.dvd_iff_eq hx.ne_one).mp hx'] at ht
    exact heightCeil hp hi.le ⟨q,hq,hd,ht⟩
  by_contra hn
  have hs (x : ℕ) (hx : x.Prime) (hx' : x ∣ p-1) (hl : x ≤ q) : height x < k+3 := by
    rcases hx.eq_two_or_odd with h|h
    · have h2 := tallMass hx.pos (heightSpec hx)
      have he := Nat.lt_pow_self (n:=height x) (by decide : 1 < 2)
      omega
    · rw [le_antisymm hl (hmin x hx hx' h)]; omega
  have hh := secondExact hv hk hw hf
  have hc := (pivotWindow hv (by omega) hw).2.2
  have hb := (Nat.le_mul_of_pos_left b hp.pos).trans (Nat.le_mul_of_pos_left (p*b) hv.2.1)
  rw [← hv.1] at hb
  have hr := fourthRoom.trans_le (dMono.monotone (by omega : 4 ≤ k+2))
  have hu : b ≤ D (k+2) := by
    have h : 0 < 20*rest+20 := by omega
    have ha := Nat.le_mul_of_pos_left (20*rest+20) h
    have he := Nat.le_mul_of_pos_left ((20*rest+20)*(20*rest+20)) (Nat.mul_pos h h)
    omega
  have ha : after 52969 1 = finish rest 130 := second130
  rw [ha,← show D (graham 1-1) = graham 2 from dGraham 0] at hf
  have ht := kickedSide hv (le_trans (by decide) (grahamLarge 1).1) hu hf (oddKick hp hq ho hd k _ hc hs)
  rw [hw',Nat.add_zero] at hh
  exact (ne_of_lt ht) hh.symm

theorem largeOdd {a p b k : ℕ} (hv : Pivot rest a p b (k+1) (graham 1)) (hk : 2 ≤ k)
    (hw : graham 2 ≤ after 52969 1) (hf : after 52969 1 < 2*graham 2)
    (hw' : between k b%2 = 0) (q : ℕ) (hq : q.Prime) (ho : q%2 = 1) (hd : q ∣ p-1) :
    2^(k+3)+1 ≤ q := by
  classical
  have h : ∃ x : ℕ, x.Prime ∧ x ∣ p-1 ∧ x%2 = 1 := ⟨q,hq,hd,ho⟩
  obtain ⟨hx,hx',hx''⟩ := Nat.find_spec h
  have he := firstOddHigh hv hk hw hf hw' hx hx'' hx'
    (fun x hq' hd' ho' => Nat.find_min' h ⟨hq',hd',ho'⟩)
  exact (tallMass hx.pos (tallBelow hx _ he.ge)).trans (Nat.find_min' h ⟨hq,hd,ho⟩)

theorem topMass (k n : ℕ) (hn : 0 < n) : (2^(k+3)+1)^topCount (k+1) n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hd := Nat.minFac_dvd n
      have hl := ih _ (Nat.div_lt_self hn hp.one_lt) (Nat.div_pos (Nat.minFac_le hn) hp.pos)
      rw [topCount,wordStep he]
      by_cases ht : k+3 ≤ height n.minFac
      · rw [List.filter_cons_of_pos (by simpa using ht),List.length_cons,Nat.pow_succ']
        exact (Nat.mul_le_mul (tallMass hp.pos (tallBelow hp (k+3) ht)) hl).trans_eq
          (Nat.mul_div_cancel' hd)
      · rw [List.filter_cons_of_neg (by simpa using ht)]
        exact hl.trans (Nat.div_le_self _ _)
    · rw [show n = 1 by omega]; simp [topCount,word]

theorem cleanGap {a p b k : ℕ} (hv : Pivot rest a p b (k+1) (graham 1)) (hk : 2 ≤ k)
    (hw : graham 2 ≤ after 52969 1) (hf : after 52969 1 < 2*graham 2)
    (hw' : between k b%2 = 0) (hsmall : between k b+3 ≤ 2^(k+3)) :
    p%3 = 2 ∧ 3 ≤ topCount (k+1) (p-1) ∧ (2^(k+3)+1)^3 < p := by
  have hp := hv.2.2.1
  have ht := tallMass hp.pos (tallBelow hp (k+4) hv.2.2.2.2.2.2.1.ge)
  have hg := Nat.lt_pow_self (n:=k+4) (by decide : 1 < 2)
  have ho := hp.eq_two_or_odd
  have h2 : 2^1 ∣ p-1 := by rw [pow_one]; omega
  have h3 := secondObstruction hv hk hw hf 1 h2 hw' hsmall
  have he : ¬3 ∣ p-1 := by
    intro h
    have hh := largeOdd hv hk hw hf hw' 3 Nat.prime_three rfl h
    have := Nat.lt_pow_self (n:=k+3) (by decide : 1 < 2)
    omega
  have hn : ¬3 ∣ p := fun h => by
    have := (hp.dvd_iff_eq (by decide : (3:ℕ) ≠ 1)).mp h; omega
  refine ⟨by omega,h3,?_⟩
  exact ((Nat.pow_le_pow_right (by omega : 0 < 2^(k+3)+1) h3).trans
    (topMass k _ (Nat.sub_pos_of_lt hp.one_lt))).trans_lt (by omega)

/-- Either a real intervening occurrence is needed, or the pivot satisfies
all the arithmetic restrictions on the very same prime and prefix. -/
theorem secondAlternatives (k : ℕ) (hk : 2 ≤ k) (hd : k+4 ≤ graham 1)
    (hw : graham 2 ≤ after 52969 1) (hf : after 52969 1 < 2*graham 2) :
    ∃ a p b : ℕ, Pivot rest a p b (k+1) (graham 1) ∧
      let m := topCount (k+1) (p-1)
      let v := m*(finish a 130+(p-1))
      let w := between k b
      D (k+2) = v+w+3+w%2 ∧
        (0 < w ∨ (v%144 = 24 ∧ p%3 = 2 ∧ 3 ≤ m ∧ (2^(k+3)+1)^3 < p ∧
          (∀ e : ℕ, 2^e ∣ p-1 → e+2 ≤ m) ∧
          ∀ q : ℕ, q.Prime → q%2 = 1 → q ∣ p-1 → 2^(k+3)+1 ≤ q)) := by
  have hn : need (word rest) (graham 1) ≤ 5 := by
    by_contra! hg
    have h := cold rest 130 (graham 1) 5 restPos (by decide) restSpace hg
    rw [show D (graham 1-1) = graham 2 from dGraham 0] at h
    exact not_le_of_gt (second130.trans_lt h) hw
  have h : finish rest 130 < 2*D (graham 1-1) := by
    rw [show D (graham 1-1) = graham 2 from dGraham 0]
    exact second130.symm.trans_lt hf
  obtain ⟨a,p,b,hv,_⟩ := gate rest 130 _ (k+1) restPos hd (by omega) h
  refine ⟨a,p,b,hv,secondExact hv hk hw hf,?_⟩
  by_cases h0 : 0 < between k b
  · exact Or.inl h0
  have he : between k b = 0 := by omega
  have hpar : between k b%2 = 0 := by omega
  have hs : between k b+3 ≤ 2^(k+3) := by
    have := Nat.lt_pow_self (n:=k+3) (by decide : 1 < 2); omega
  obtain ⟨h1,h2,h3⟩ := cleanGap hv hk hw hf hpar hs
  exact Or.inr ⟨(emptyBetween hv hk he hw hf).2.1,h1,h2,h3,
    fun e he' => secondObstruction hv hk hw hf e he' hpar hs,largeOdd hv hk hw hf hpar⟩

end Googology.PFR
