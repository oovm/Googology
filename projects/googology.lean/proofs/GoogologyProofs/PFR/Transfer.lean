module
public import GoogologyProofs.PFR.Prefix

@[expose] public section

namespace Googology.PFR

/-! # Prime-Factor Feedback Rewriting: actual counts on a selected staircase -/

/-- At height k+3, retain all copies of one predecessor, with multiplicity e. -/
theorem retain {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (k c e : ℕ)
    (ht : Tall (k+1) (q-1)) (hd : q^e ∣ p-1) (he : 0 < e) :
    2*A (k+1) (e*(c+(p-1))) ≤ finish p c := by
  let t := c+(p-1)
  have hp1 := Nat.sub_pos_of_lt hp.one_lt
  have hq1 := Nat.le_of_dvd hp1 hd
  have h2 := Nat.one_lt_pow (by omega : e ≠ 0) hq.one_lt
  rw [prime hp]
  refine copies hq (fun i => 2*A (k+1) i) ?_ ((p-1)^t) (e*t) t (Nat.pow_pos hp1) ?_ ?_
  · intro i z hz
    rw [aStep]
    exact Nat.mul_le_mul_left 2 ((aMono k).monotone (Nat.le_succ _)) |>.trans
      (chainPrime hq k ht _ _ hz)
  · rw [pow_mul]; exact pow_dvd_pow_of_dvd hd _
  · rw [A,hyperoperation_ge_three_eq_one]; unfold t; omega

theorem retainOne {p : ℕ} (hp : p.Prime) (k c : ℕ) (ht : k+3 ≤ height p) :
    2*A (k+1) (c+(p-1)) ≤ finish p c := by
  have ht0 := tallBelow hp (k+3) ht
  obtain ⟨a,ha,hd,hh⟩ := ht0
  rw [← (hp.dvd_iff_eq ha.ne_one).mp hd] at hh
  obtain ⟨q,hq,hqp,h⟩ := hh
  simpa only [one_mul] using retain hp hq k c 1 h (by rw [pow_one]; exact hqp) (by decide)

theorem trigger {p : ℕ} (hp : p.Prime) (k c : ℕ) (ht : k+3 ≤ height p)
    (he : D (k+1) ≤ c+(p-1)) : 2*D (k+2) ≤ finish p c := by
  rw [dStep (k+1)]
  exact (Nat.mul_le_mul_left 2 ((aMono _).monotone he)).trans (retainOne hp k c ht)

/-- Reading the right-hand suffix determines the counter it needs. -/
theorem suffixLower (n c d s : ℕ) (hn : 0 < n) (hd : 2 ≤ d) (hs : 2 ≤ s)
    (ht : need (word n) d ≤ s) (hc : 2*D (s-1) ≤ c) : 2*D (d-1) ≤ finish n c := by
  have h1 := (needIff _ _ _ (by omega : 1 ≤ s)).mp ht
  have hh := lowerScan n c s hn (by
    intro k hk
    rw [show k+1 = s-1 by omega]; exact hc)
  let k := scan s (word n)-2
  have hu := hh k (by unfold k; omega)
  exact (Nat.mul_le_mul_left 2 (dMono.monotone (by unfold k; omega : d-1 ≤ k+1))).trans hu

def Blocked (p k c : ℕ) :=
  c+(p-1) < D (k+1) ∧
  ∀ q e : ℕ, q.Prime → Tall (k+1) (q-1) → q^e ∣ p-1 → e*(c+(p-1)) < D (k+1)

theorem blockedStep (p k c b d : ℕ) (hp : p.Prime) (hb : 0 < b) (hd : 2 ≤ d)
    (hi : k+3 ≤ height p) (ht : need (word b) d ≤ k+3)
    (hf : finish b (finish p c) < 2*D (d-1)) : Blocked p k c := by
  have h : finish p c < 2*D (k+2) := by
    by_contra hg
    exact not_le_of_gt hf (suffixLower b _ d (k+3) hb hd (by omega) ht (le_of_not_gt hg))
  refine ⟨lt_of_not_ge (fun hg => not_le_of_gt h (trigger hp k c hi hg)),?_⟩
  intro q e hq hv hq'
  by_cases he : 0 < e
  · have hh := retain hp hq k c e hv hq' he
    rw [dStep (k+1)] at h
    exact lt_of_not_ge (fun hg => not_le_of_gt h
      ((Nat.mul_le_mul_left 2 ((aMono _).monotone hg)).trans hh))
  · have hs : 3 < D (k+1) := aSelf (k+1) 3
    rw [show e = 0 by omega, Nat.zero_mul]; omega

/-- A genuine cut in the sorted factor list, immediately before a required height. -/
def Pivot (n a p b k d : ℕ) : Prop :=
  n = a*(p*b) ∧ 0 < a ∧ p.Prime ∧ 0 < b ∧
  (∀ q : ℕ, q.Prime → q ∣ a → q ≤ p) ∧ (∀ q : ℕ, q.Prime → q ∣ b → p ≤ q) ∧
  height p = k+3 ∧ need (word b) d = k+3

theorem gate (n c d k : ℕ) (hn : 0 < n) (hd : k+3 ≤ d)
    (ht : need (word n) d < k+3) (hf : finish n c < 2*D (d-1)) :
    ∃ a p b : ℕ, Pivot n a p b k d ∧ Blocked p k (finish a c) := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases he : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hv := Nat.minFac_dvd n
      have hb := Nat.div_pos (Nat.le_of_dvd hn hv) hp.pos
      have hl : 1 < need (word n) d := by
        by_contra hg
        exact not_le_of_gt hf (hot n c d hn (by omega) (le_of_not_gt hg))
      rw [wordStep he,need] at ht hl
      rw [consume he] at hf
      by_cases hu : need (word (n/n.minFac)) d < k+3
      · obtain ⟨a,p,b,⟨heq,ha,hp',hb',hl',hr',hi,hs⟩,hw⟩ :=
          ih _ (Nat.div_lt_self hn hp.one_lt) _ hb hu hf
        have hmin (q : ℕ) (hq : q.Prime) (hdv : q ∣ a*(p*b)) : n.minFac ≤ q := by
          rw [← heq] at hdv
          exact Nat.minFac_le_of_dvd hq.two_le (dvd_trans hdv (Nat.div_dvd_of_dvd hv))
        have hsplit : finish (n.minFac*a) c = finish a (finish n.minFac c) := by
          by_cases h1 : a = 1
          · rw [h1,Nat.mul_one,finish.eq_1 1,dite_eq_right (by decide)]
          · exact split ha (hmin _ (Nat.minFac_prime h1)
              (dvd_mul_of_dvd_left (Nat.minFac_dvd a) _)) _ _
              (fun _ _ hv' => Nat.le_of_dvd hp.pos hv') hp.pos
        refine ⟨n.minFac*a,p,b,⟨?_,Nat.mul_pos hp.pos ha,hp',hb',?_,hr',hi,hs⟩,hsplit.symm ▸ hw⟩
        · rw [Nat.mul_assoc,← heq,Nat.mul_div_cancel' hv]
        · intro q hq hq'
          rcases hq.dvd_mul.mp hq' with h|h
          · exact (Nat.le_of_dvd hp.pos h).trans
              (hmin p hp' (dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
          · exact hl' q hq h
      · have hi : height n.minFac = k+3 ∧ need (word (n/n.minFac)) d = k+3 := by
          unfold back at ht hl
          split_ifs at ht hl <;> omega
        refine ⟨1,n.minFac,n/n.minFac,⟨?_,by decide,hp,hb,?_,?_,hi⟩,?_⟩
        · rw [Nat.one_mul,Nat.mul_div_cancel' hv]
        · intro q _ hv'
          exact (Nat.le_of_dvd (by decide) hv').trans hp.pos
        · intro q hq hq'
          exact Nat.minFac_le_of_dvd hq.two_le (dvd_trans hq' (Nat.div_dvd_of_dvd hv))
        · rw [finish.eq_1 1,dite_eq_right (by decide)]
          exact blockedStep _ _ _ _ _ hp hb (by omega) hi.1.ge hi.2.le hf
    · rw [show n = 1 by omega,word,Nat.primeFactorsList_one,List.map_nil,need] at ht
      omega

/-! ## Cost per prime occurrence rather than per unit of the integer -/

def countFactors (n : ℕ) := n.primeFactorsList.length

theorem countPower {a : ℕ} (ha : 0 < a) (t : ℕ) :
    countFactors (a^t) = t*countFactors a := by
  induction t with
  | zero => simp [countFactors]
  | succ t ih =>
    rw [pow_succ,Nat.succ_mul,← ih]
    exact (Nat.perm_primeFactorsList_mul (Nat.pow_pos ha).ne' ha.ne').length_eq.trans
      List.length_append

theorem countStep {n : ℕ} (h : 1 < n) : countFactors n = countFactors (n/n.minFac)+1 := by
  simpa only [word,List.length_map,List.length_cons,countFactors] using congrArg List.length (wordStep h)

theorem fourPerPrime (k n c x : ℕ) (hn : 0 < n) (hs : ¬ Tall (k+3) n)
    (hx : 5 ≤ x) (hl : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ x) (hc : c ≤ A (k+1) x) :
    finish n c ≤ A (k+1) (x+4*countFactors n) := by
  induction n using Nat.strong_induction_on generalizing c x with
  | ind n ih =>
    by_cases he : 1 < n
    · let p := n.minFac
      let t := c+(p-1)
      have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
      have dv := Nat.minFac_dvd n
      have hpx := hl p hp dv
      have hr := Nat.sub_pos_of_lt hp.one_lt
      have hq := Nat.div_pos (Nat.le_of_dvd hn dv) hp.pos
      have hu : ¬ Tall (k+2) (p-1) := fun e => hs ⟨p,hp,dv,e⟩
      have hw := sharpBound k ((p-1)^t) t (Nat.pow_pos hr) (boundPower (k+2) _ hr _ hu)
      have hy := aSelf (k+1) x
      have h1 := aTwice k (A (k+1) x)
      rw [← aStep] at h1
      have ht : t ≤ A (k+1) (x+1) := by unfold t; omega
      have h2 := childRoom k (p-1) t (A (k+1) (x+1)) (by omega) ht (by omega)
      rw [← aStep, ← aStep] at h2
      have h3 := hw.trans ((aMono k).monotone h2)
      rw [← aStep] at h3
      have hz : finish p c ≤ A (k+1) (x+4) := by rw [prime hp]; exact h3
      rw [consume he,countStep he,show x+4*(countFactors (n/n.minFac)+1) = x+4+4*countFactors (n/n.minFac) by omega]
      exact ih _ (Nat.div_lt_self hn hp.one_lt) _ _ hq
        (shallowDiv _ _ _ (Nat.div_dvd_of_dvd dv) hn hs) (by omega)
        (fun q hq' hv => (hl q hq' (dvd_trans hv (Nat.div_dvd_of_dvd dv))).trans (by omega)) hz
    · rw [finish,dite_eq_right he]
      exact hc.trans ((aMono _).monotone (by omega))

def cost (p c : ℕ) := (1+4*countFactors (p-1))*(c+(p-1))+5

theorem primeCost {p : ℕ} (hp : p.Prime) (k c : ℕ) (hi : height p ≤ k+3) :
    finish p c ≤ A (k+1) (cost p c) := by
  let t := c+(p-1)
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  have hl (q : ℕ) (hq : q.Prime) (hd : q ∣ (p-1)^t) : q ≤ t+5 := by
    have hh := Nat.le_of_dvd h1 (hq.dvd_of_dvd_pow hd)
    unfold t; omega
  have hs := boundPower _ _ h1 t (heightCeil hp hi)
  have hx := fourPerPrime k _ t (t+5) (Nat.pow_pos h1) hs (by omega) hl
    ((show t ≤ t+5 by omega).trans (aSelf _ _).le)
  rw [countPower h1,Nat.mul_comm t,← Nat.mul_assoc] at hx
  rw [prime hp,cost,Nat.add_mul,one_mul,Nat.add_right_comm _ _ 5]
  exact hx

theorem pivotRun {n a p b k d : ℕ} (hv : Pivot n a p b k d) (c : ℕ) :
    finish n c = finish b (finish p (finish a c)) := by
  obtain ⟨he,ha,hp,hb,hl,hr,_,_⟩ := hv
  have ht := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p hb)
  have hm := Nat.minFac_prime (show p*b ≠ 1 by omega)
  have hmin : (p*b).minFac = p := by
    refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p b)) ?_
    rcases hm.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · exact ((hp.dvd_iff_eq hm.ne_one).mp h).le
    · exact hr _ hm h
  rw [he,split (Nat.mul_pos hp.pos hb) hmin.ge _ _ hl ha,consume ht,hmin,Nat.mul_div_cancel_left _ hp.pos]

theorem pivotFloor {n a p b k d : ℕ} (hv : Pivot n a p b k d) (c : ℕ)
    (hs : 11*b+5 < D (k+1)) (hw : D (d-1) ≤ finish n c) :
    D (k+1) ≤ cost p (finish a c)+10*b := by
  rw [pivotRun hv] at hw
  obtain ⟨_,_,hp,hb,_,_,hi,hn⟩ := hv
  by_contra! h
  let x := max (b+5) (cost p (finish a c))
  have hu : Upper (k+2) b (finish p (finish a c)) := by
    refine ⟨x,le_max_left _ _,?_,?_⟩
    · change x+10*b < D (k+1)
      unfold x; omega
    · exact (primeCost hp k _ hi.le).trans ((aMono _).monotone (le_max_right _ _))
  exact not_le_of_gt (cold b _ d (k+2) hb (by omega) hu (by omega)) hw

theorem fourSlots (j n x : ℕ) (hx : 5 ≤ A (j+1) x) (hn : n ≤ A (j+1) x)
    (hd : x+4 < D (j+1)) :
    let w := 20*n+20
    (w*w)*(w*w) < D (j+2) := by
  have q (i : ℕ) (hi : x ≤ i) : 6*A (j+1) i+6 ≤ A (j+1) (i+1) := by
    rw [aStep]; exact aQuant j _ (hx.trans ((aMono _).monotone hi))
  have s (i : ℕ) (hi : x ≤ i) : A (j+1) i * A (j+1) i < A (j+1) (i+1) := by
    rw [aStep]
    exact (show A (j+1) i * A (j+1) i < A (j+1) i * A (j+1) i + A (j+1) i + 5 by omega).trans_le
      ((squareRoom _ (hx.trans ((aMono _).monotone hi))).trans (aExp j _))
  have h0 := q x le_rfl
  have h1 : 6*A (j+1) (x+1)+6 ≤ A (j+1) (x+2) := q (x+1) (by omega)
  have hw : 20*n+20 < A (j+1) (x+2) := by omega
  have h2 := (Nat.mul_le_mul hw.le hw.le).trans_lt (s (x+2) (by omega))
  have h3 := (Nat.mul_le_mul h2.le h2.le).trans_lt (s (x+3) (by omega))
  rw [dStep (j+1)]
  exact h3.trans ((aMono _) hd)

theorem seedFourth (i : ℕ) :
    let w := 20*after 52969 i+20
    (w*w)*(w*w) < D (seed i-1) := by
  cases i with
  | zero =>
    have hh : 4 < P 3 := by
      rw [threeP]
      exact lt_of_lt_of_le (by exact (show 4 < 3^27 by decide) : 4 < T 3) (tm.id_le _)
    have hs : A 3 4 = P (graham 1) := by
      rw [aStep 2 3, show A (2+1) 3 = graham 1 by rfl]; exact h5 _
    have hl := upper.trans ((pm (show P 4 < graham 1 by rw [g1]; exact pm hh)).trans_eq hs.symm)
    have hg : 130 < D 3 := (grahamLarge 0).2
    exact fourSlots 2 _ 4 (aSelf 3 4) hl.le (show 4+4 < D 3 by omega)
  | succ i =>
    let d := graham (i+2)
    let k := Nat.log 2 d-3
    have hl := (logRange (show 130 < d from (grahamLarge (i+1)).2)).1
    have he : Nat.log 2 d = k+3 := by unfold k; omega
    have hb : after 52969 i < 2^(k+4) := by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
      rw [he] at hh
      exact (upperPath i).trans hh
    have hs : ¬ Tall (k+4) (after 52969 i) := fun t => by have := tallMass (afterPos i) t; omega
    have ha := sharpBound (k+2) _ 1 (afterPos i) hs
    have hu : 6*2^(k+4)+8 < D (k+2) := levelRoom (k+1)
    rw [seed,afterNext,Nat.add_sub_cancel,show Nat.log 2 (graham (i+2)) = k+3 from he]
    exact fourSlots (k+1) _ _ ((show 5 ≤ 1+6*after 52969 i+5 by omega).trans (aSelf _ _).le) ha
      (show 1+6*after 52969 i+5+4 < D (k+2) by omega)

theorem factorCountLe {n : ℕ} (hn : 0 < n) : countFactors n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hm := Nat.div_lt_self hn hp.one_lt
      have hs := ih _ hm (Nat.div_pos (Nat.minFac_le hn) hp.pos)
      rw [countStep he]; omega
    · rw [show n = 1 by omega]; simp [countFactors]

theorem fourthRoom :
    let w := 20*rest+20
    (w*w)*(w*w) < D 4 := by
  let w := 20*rest+20
  have hm : 17*rest = M := Nat.mul_div_cancel' hit17
  have hc : finish 52969 0 = 12*M := by unfold M; have := firstMod; omega
  have h1 : rest ≤ finish 52969 0 := by omega
  have h2 := Nat.mul_le_mul_left 20 h1
  have h3 := Nat.add_le_add_right h2 20
  have h4 := Nat.mul_le_mul h3 h3
  exact (Nat.mul_le_mul h4 h4).trans_lt (seedFourth 0)

theorem compressCost {p b c n : ℕ} (hp : p.Prime) (hpq : p ≤ n) (hb : b ≤ n) :
    let w := 20*n+20
    cost p c + 10*b ≤ w*c+w*w := by
  have ht := factorCountLe (Nat.sub_pos_of_lt hp.one_lt)
  have h1 := Nat.mul_le_mul_right c (by omega : 1+4*countFactors (p-1) ≤ 20*n+20)
  have h2 := Nat.mul_le_mul (by omega : 1+4*countFactors (p-1) ≤ 20*n+20)
    (by omega : p-1 ≤ n)
  dsimp only [cost]
  rw [Nat.mul_add,Nat.mul_add (20*n+20) (20*n) 20,Nat.mul_left_comm (20*n+20) 20]
  omega

theorem squeeze {w c d : ℕ} (hw : 2 ≤ w) (hd : (w*w)*(w*w) < d)
    (hc : d ≤ w*c+w*w) : w*w < c ∧ d < (w+1)*c ∧ d < c*c := by
  have h1 : w+1 ≤ w*w := by have := Nat.mul_le_mul_left w hw; omega
  have ht : w*w < c := by
    by_contra! hg
    have h2 := Nat.mul_le_mul_left w hg
    have h3 := Nat.mul_le_mul_right (w*w) h1
    rw [Nat.add_one_mul] at h3
    omega
  have hl : d < (w+1)*c := by rw [Nat.add_one_mul]; omega
  exact ⟨ht,hl,hl.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

theorem localWindow {n a p b k d : ℕ} (hv : Pivot n a p b k d) (u : ℕ)
    (hr : let w := 20*n+20; (w*w)*(w*w) < D (k+1)) (hw : D (d-1) ≤ finish n u) :
    let c := finish a u
    let w := 20*n+20
    w*w < c ∧ D (k+1) < (2+4*countFactors (p-1))*c ∧ D (k+1) < c*c := by
  have hm := Nat.le_mul_of_pos_left (p*b) hv.2.1
  rw [← hv.1] at hm
  have hp := hv.2.2.1
  have hpq := (Nat.le_mul_of_pos_right p hv.2.2.2.1).trans hm
  have hb := (Nat.le_mul_of_pos_left b hp.pos).trans hm
  let w := 20*n+20
  have hs : (w*w)*(w*w) < D (k+1) := hr
  have hn : 11*b+5 < D (k+1) := by
    have ht : 0 < w := by unfold w; omega
    have hl := Nat.le_mul_of_pos_left w ht
    have h4 := Nat.le_mul_of_pos_left (w*w) (Nat.mul_pos ht ht)
    exact (show 11*b+5 < w by unfold w; omega).trans_le (hl.trans (h4.trans hs.le))
  have hx := pivotFloor hv u hn hw
  have hu := squeeze (by unfold w; omega : 2 ≤ w) hs (hx.trans (compressCost hp hpq hb))
  refine ⟨hu.1,?_,hu.2.2⟩
  have he := compressCost (c:=0) hp hpq hb
  have hh : (1+4*countFactors (p-1))*(p-1)+5+10*b < finish a u := by
    dsimp only [cost] at he
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add] at he
    exact he.trans_lt hu.1
  rw [cost,Nat.mul_add] at hx
  rw [show 2+4*countFactors (p-1) = (1+4*countFactors (p-1))+1 by omega,Nat.add_one_mul]
  omega

theorem pivotWindow {a p b k : ℕ} (hv : Pivot rest a p b k (graham 1))
    (hk : 3 ≤ k) (hw : graham 2 ≤ after 52969 1) :
    let c := finish a 130
    let w := 20*rest+20
    w*w < c ∧ D (k+1) < (2+4*countFactors (p-1))*c ∧ D (k+1) < c*c := by
  have ht : D (graham 1-1) ≤ finish rest 130 := (dGraham 0).le.trans (hw.trans second130.le)
  exact localWindow hv 130 (fourthRoom.trans_le (dMono.monotone (by omega : 4 ≤ k+1))) ht

/-! ## All occurrences at the top predecessor height -/

noncomputable def topCount (k n : ℕ) := ((word n).filter (fun h => decide (k+2 ≤ h))).length

theorem topPower {a : ℕ} (ha : 0 < a) (k t : ℕ) :
    topCount k (a^t) = t*topCount k a := by
  induction t with
  | zero => simp [topCount,word]
  | succ t ih =>
    rw [pow_succ,Nat.succ_mul,← ih]
    have h := (((Nat.perm_primeFactorsList_mul (Nat.pow_pos (n:=t) ha).ne' ha.ne').map height).filter
      (fun h => decide (k+2 ≤ h))).length_eq
    rw [List.map_append,List.filter_append,List.length_append] at h
    exact h

theorem topCopies (k n i c : ℕ) (hn : 0 < n) (hc : 2*A (k+1) i ≤ c) :
    2*A (k+1) (i+topCount k n) ≤ finish n c := by
  induction n using Nat.strong_induction_on generalizing i c with
  | ind n ih =>
    by_cases he : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hq := Nat.div_pos (Nat.minFac_le hn) hp.pos
      have hl := Nat.div_lt_self hn hp.one_lt
      rw [consume he,topCount,wordStep he]
      by_cases ht : k+2 ≤ height n.minFac
      · rw [List.filter_cons_of_pos (by simpa using ht),List.length_cons,← Nat.add_assoc,Nat.add_right_comm _ _ 1]
        refine ih _ hl _ _ hq ?_
        obtain ⟨q,hq',hd,h⟩ := tallBelow hp (k+2) ht
        rw [← (hp.dvd_iff_eq hq'.ne_one).mp hd] at h
        rw [aStep]
        exact (Nat.mul_le_mul_left 2 ((aMono k).monotone (Nat.le_succ _))).trans
          (chainPrime hp k h _ _ hc)
      · rw [List.filter_cons_of_neg (by simpa using ht)]
        exact ih _ hl _ _ hq (hc.trans (noDecrease _ _ hp.pos))
    · rw [show n = 1 by omega,finish.eq_1 1,dite_eq_right (by decide)]
      simpa [topCount,word] using hc

theorem allTop {p : ℕ} (hp : p.Prime) (k c : ℕ) (hc : 1 ≤ c) :
    2*A (k+1) (topCount k (p-1)*(c+(p-1))) ≤ finish p c := by
  let t := c+(p-1)
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  have h0 : 2*A (k+1) 0 ≤ t := by rw [A,hyperoperation_ge_three_eq_one]; unfold t; omega
  have ht := topCopies k _ 0 t (Nat.pow_pos (n:=t) h1) h0
  rw [Nat.zero_add,topPower h1,Nat.mul_comm t] at ht
  rw [prime hp]; exact ht

theorem topCeiling {n a p b k d : ℕ} (hv : Pivot n a p b k d) (hd : 2 ≤ d)
    {u : ℕ} (hu : 1 ≤ u) (hf : finish n u < 2*D (d-1)) :
    topCount k (p-1)*(finish a u+(p-1)) < D (k+1) := by
  rw [pivotRun hv] at hf
  obtain ⟨_,ha,hp,hb,_,_,_,ht⟩ := hv
  by_contra! h
  apply not_le_of_gt hf
  refine suffixLower b _ _ (k+3) hb hd (by omega) ht.le ?_
  change 2*D (k+2) ≤ _
  rw [dStep (k+1)]
  exact (Nat.mul_le_mul_left 2 ((aMono _).monotone h)).trans
    (allTop hp k _ (hu.trans (noDecrease _ _ ha)))

theorem bandNecessary (hf : graham 64 ≤ F 52969) (hs : after 52969 1 < 2*graham 2)
    (k : ℕ) (hk : 3 ≤ k) (hd : k+3 ≤ graham 1) :
    ∃ a p b : ℕ, Pivot rest a p b k (graham 1) ∧
      let c := finish a 130
      c+(p-1) < D (k+1) ∧ topCount k (p-1)*(c+(p-1)) < D (k+1) ∧
      D (k+1) < (2+4*countFactors (p-1))*c ∧ D (k+1) < c*c := by
  have hw : graham 2 < after 52969 1 := by
    by_contra! h
    have hh := cannotCatch (i:=1) (r:=62) (by decide) h
    have hg : after 52969 (62+1) < graham (62+2) := by
      rw [afterNext]; exact missing (r:=62) (afterPos _) hh
    exact not_le_of_gt hg hf
  have hn : need (word rest) (graham 1) ≤ 5 := le_of_not_gt fun h => not_le_of_gt (restFail h) hf
  have he : after 52969 1 = finish rest 130 := second130
  rw [he,← show D (graham 1-1) = graham 2 from dGraham 0] at hs
  obtain ⟨a,p,b,hv,hc⟩ := gate rest 130 _ k restPos hd (by omega) hs
  exact ⟨a,p,b,hv,hc.1,topCeiling hv (by omega) (by decide) hs,(pivotWindow hv hk hw.le).2⟩

/-! ## Every exchange, including the final comparison -/

def InBand (p k c : ℕ) :=
  c+(p-1) < D (k+1) ∧ topCount k (p-1)*(c+(p-1)) < D (k+1) ∧
  D (k+1) < (2+4*countFactors (p-1))*c ∧ D (k+1) < c*c

theorem roundBand (i k : ℕ) (hl : seed i < k+3) (hd : k+3 ≤ graham (i+1))
    (hw : graham (i+2) ≤ after 52969 (i+1)) (hf : after 52969 (i+1) < 2*graham (i+2)) :
    ∃ a p b : ℕ, Pivot (after 52969 i) a p b k (graham (i+1)) ∧ InBand p k (finish a 1) := by
  have hn : required i ≤ seed i := le_of_not_gt fun h => not_le_of_gt (missAt i h) hw
  rw [afterNext,← dGraham i] at hw hf
  obtain ⟨a,p,b,hv,hc⟩ := gate (after 52969 i) 1 _ k (afterPos i) hd (hn.trans_lt hl) hf
  have hr := (seedFourth i).trans_le (dMono.monotone (by omega : seed i-1 ≤ k+1))
  exact ⟨a,p,b,hv,hc.1,topCeiling hv (by omega) le_rfl hf,(localWindow hv 1 hr hw).2⟩

theorem finalBand (hw : graham 64 ≤ F 52969) (hf : F 52969 < 2*graham 64)
    (k : ℕ) (hl : seed 62 < k+3) (hd : k+3 ≤ graham 63) :
    ∃ a p b : ℕ, Pivot (after 52969 62) a p b k (graham 63) ∧ InBand p k (finish a 1) :=
  roundBand 62 k hl hd hw hf

theorem lastLow {a p b k : ℕ} (hv : Pivot (after 52969 62) a p b k (graham 63))
    (hl : seed 62 < k+3)
    (hc : (2+4*countFactors (p-1))*finish a 1 ≤ D (k+1) ∨ finish a 1*finish a 1 ≤ D (k+1)) :
    F 52969 < graham 64 := by
  by_contra! h
  have hw : D (graham 63-1) ≤ finish (after 52969 62) 1 :=
    (dGraham 62).le.trans (h.trans (afterNext 52969 62).le)
  have hr := (seedFourth 62).trans_le (dMono.monotone (by omega : seed 62-1 ≤ k+1))
  have hh := (localWindow hv 1 hr hw).2
  exact hc.elim (not_le_of_gt hh.1) (not_le_of_gt hh.2)

theorem lastHigh {a p b k : ℕ} (hv : Pivot (after 52969 62) a p b k (graham 63))
    (hc : D (k+1) ≤ topCount k (p-1)*(finish a 1+(p-1))) : 2*graham 64 ≤ F 52969 := by
  have hd : 2 ≤ graham 63 := le_trans (by decide) (grahamLarge 63).1
  have hw : 2*D (graham 63-1) ≤ finish (after 52969 62) 1 :=
    le_of_not_gt fun h => not_le_of_gt (topCeiling hv hd le_rfl h) hc
  rw [show D (graham 63-1) = graham 64 from dGraham 62,← afterNext] at hw
  exact hw

/-! ## Exact transfer of the 3-adic order at an arbitrary cut -/

def depth := (34*rest+1).factorization 3

theorem depthSpec : 9 ≤ depth ∧ 34*rest+1 = (depth+4)*3^depth := by
  obtain ⟨z,_,he,hv⟩ := tailIdentity
  have hm : 17*rest = M := Nat.mul_div_cancel' hit17
  have h : 34*rest+1 = 2*M+1 := by omega
  unfold depth
  rw [h,hv,he,show z+9+4 = z+13 by omega]
  exact ⟨by omega,rfl⟩

theorem cutDvd {a b : ℕ} (h : rest = a*b) (hb : 1 < b) (j : ℕ) (hj : j ≤ depth) :
    3^j ∣ 34*a+1 ↔ 3^j ∣ b-1 := by
  have hd : 3^j ∣ 34*rest+1 := by
    rw [depthSpec.2]; exact dvd_mul_of_dvd_right (pow_dvd_pow 3 hj) _
  rw [h,← Nat.mul_assoc] at hd
  constructor
  · intro ha
    apply (Nat.dvd_add_iff_right hd).mpr
    rw [Nat.add_assoc, Nat.add_sub_of_le (by omega : 1 ≤ b), ← Nat.add_one_mul]
    exact dvd_mul_of_dvd_left ha _
  · intro hv
    have hm := dvd_mul_of_dvd_right hv (34*a)
    apply (Nat.dvd_add_iff_left hm).mpr
    rw [Nat.add_right_comm,Nat.add_comm (34*a),← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    exact hd

theorem cutDepth {a b : ℕ} (h : rest = a*b) (hb : 1 < b) :
    (34*a+1).factorization 3 = (b-1).factorization 3 ∧ (b-1).factorization 3 < depth := by
  have eq (j : ℕ) (hj : j ≤ depth) :
      j ≤ (34*a+1).factorization 3 ↔ j ≤ (b-1).factorization 3 := by
    rw [← Nat.prime_three.pow_dvd_iff_le_factorization (by omega : 34*a+1 ≠ 0),
        ← Nat.prime_three.pow_dvd_iff_le_factorization (by omega : b-1 ≠ 0)]
    exact cutDvd h hb j hj
  have hlt : (b-1).factorization 3 < depth := by
    by_contra! hg
    have ha := (eq _ le_rfl).mpr hg
    have h1 := Nat.le_of_dvd (by omega : 0 < 34*a+1)
      ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr ha)
    have h2 := Nat.le_of_dvd (by omega : 0 < b-1)
      ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr hg)
    have hs : depth+depth < 3^depth := doubleExp _
    have h9 := depthSpec.1
    have hu := Nat.mul_le_mul (show depth+4 ≤ 34*a by omega) (show 3^depth ≤ b by omega)
    rw [Nat.mul_assoc,← h,← depthSpec.2] at hu
    omega
  have hal : (34*a+1).factorization 3 < depth := by
    exact lt_of_not_ge fun hv => not_le_of_gt hlt ((eq _ le_rfl).mp hv)
  exact ⟨le_antisymm ((eq _ hal.le).mp le_rfl) ((eq _ hlt.le).mpr le_rfl),hlt⟩

/-- If both factors are close to the prescribed residues, one has to be far larger. -/
theorem gapProduct {a b j m : ℕ} (h : rest = a*b) (hb : 1 < b)
    (hx : 3^j ∣ 34*a+1) (hy : 3^j ∣ b-1) (hm : m ≤ depth) (hm' : m ≤ j+j) :
    3^(j+m) ≤ 34*rest+1 := by
  let x := 34*a+1
  let y := b-1
  have hr : 17*rest = M := Nat.mul_div_cancel' hit17
  have ho := residue360
  have hb' : b%2 = 1 := by
    by_contra h0
    have he : 2 ∣ b := by omega
    have hv : 2 ∣ rest := h.symm ▸ dvd_mul_of_dvd_right he a
    omega
  have hne : x ≠ y := by unfold x y; omega
  have ht : x*y+x = (34*rest+1)+y := by
    unfold x y
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b),
      Nat.add_one_mul,h,← Nat.mul_assoc]; omega
  have hd : 3^m ∣ x*y := dvd_trans (pow_dvd_pow 3 hm') (by
    rw [pow_add]; exact Nat.mul_dvd_mul hx hy)
  have hn : 3^m ∣ 34*rest+1 := by
    rw [depthSpec.2]; exact dvd_mul_of_dvd_right (pow_dvd_pow 3 hm) _
  have he : 3^m ∣ x-y := by
    rw [show x-y = 34*rest+1-x*y by omega]; exact Nat.dvd_sub hn hd
  have hg : 3^m ∣ y-x := by
    rw [show y-x = x*y-(34*rest+1) by omega]; exact Nat.dvd_sub hd hn
  have h1 : 3^j ≤ x := Nat.le_of_dvd (by unfold x; omega) hx
  have h2 : 3^j ≤ y := Nat.le_of_dvd (by unfold y; omega) hy
  have h3 : 3^m ≤ 3^j*3^j := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hm'
  rw [pow_add]
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hg
    have hl := Nat.mul_le_mul (Nat.sub_le_sub_right h1 1) (by omega : 3^j+3^m ≤ y)
    have hp : 0 < 3^j := Nat.pow_pos (by decide)
    have hp' : 0 < x := by omega
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.sub_mul,Nat.one_mul] at hl
    have hn' := Nat.le_mul_of_pos_left y hp'
    omega
  · have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hyx) he
    have hl := Nat.mul_le_mul (by omega : 3^m ≤ x) h2
    rw [Nat.mul_comm (3^m)] at hl
    omega

theorem cutCube {a b : ℕ} (h : rest = a*b) (hb : 1 < b) :
    let j := (b-1).factorization 3
    j+j < depth ∧ 3^(3*j) < 34*rest+1 := by
  let j := (b-1).factorization 3
  have hc := cutDepth h hb
  have hx : 3^j ∣ 34*a+1 := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr hc.1.ge
  have hy : 3^j ∣ b-1 := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hs := depthSpec.1
  have hu : j+j < depth := by
    by_contra! hg
    have hl := gapProduct h hb hx hy le_rfl hg
    rw [depthSpec.2, pow_add] at hl
    have ht := Nat.le_of_mul_le_mul_right hl (by exact Nat.pow_pos (by decide))
    have he : 6*j+6 ≤ 3^j := by
      have ha := aQuant 0 j (by omega)
      rw [A,hyperoperation_three] at ha
      exact ha
    omega
  have hv := gapProduct h hb hx hy hu.le le_rfl
  rw [show j+(j+j) = 3*j by omega] at hv
  refine ⟨hu,lt_of_le_of_ne hv ?_⟩
  intro he
  have hd : depth = 3*j := by
    unfold depth
    rw [← he,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
        Nat.prime_three.factorization_self,Nat.mul_one]
  rw [← hd,depthSpec.2] at he
  have ht := Nat.mul_lt_mul_of_pos_right (by omega : 1 < depth+4) (by exact Nat.pow_pos (n:=depth) (by decide : 0 < 3))
  rw [Nat.one_mul] at ht
  exact (ne_of_lt ht) he

theorem model27 (r : ℕ) : (2*modelM r+1)%27 = 18 := by
  have hm : modelM r%27 = 22 := by
    rw [modelM, pow_add, pow_mul, show 17*((251^60)^r*251^2)*401*541 =
      (251^60)^r*(17*251^2*401*541) by
        rw [← Nat.mul_assoc 17, Nat.mul_comm 17, Nat.mul_assoc ((251^60)^r),
          Nat.mul_assoc ((251^60)^r), Nat.mul_assoc ((251^60)^r)], Nat.mul_mod, Nat.pow_mod (251^60),
      show 251^60%27 = 1 by decide, one_pow]
    decide
  omega

theorem excludeModel (r : ℕ) : M ≠ modelM r := by
  intro he
  have hd : 3^3 ∣ 34*rest+1 := by
    rw [depthSpec.2]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (le_trans (by decide) depthSpec.1)) _
  have hm : 17*rest = M := Nat.mul_div_cancel' hit17
  have := model27 r
  omega

/-! ## Necessary conditions on one and the same second-round cut -/

theorem cutCount {a b : ℕ} (h : rest = a*b) (hb : 1 < b) :
    (b-1).factorization 3 + 124 ≤ finish a 130 := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (h ▸ restPos : 0 < a*b)
  have hv := (cutDepth h hb).1
  let j := (b-1).factorization 3
  have hp : 3^j ∣ 34*a+1 := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr hv.ge
  have he := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j).trans (Nat.le_of_dvd (by omega) hp)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  calc
    _ ≤ (a*2^6)*2^124 := Nat.mul_le_mul_right _ (by change 2^j ≤ a*64; omega)
    _ = a*2^130 := by rw [Nat.mul_assoc,← pow_add]
    _ ≤ _ := logBound _ _

theorem restGate (k : ℕ) (hd : k+3 ≤ graham 1)
    (hn : need (word rest) (graham 1) < k+3) (hf : after 52969 1 < 2*graham 2) :
    ∃ a p b : ℕ, Pivot rest a p b k (graham 1) ∧ Blocked p k (finish a 130) ∧
      (34*a+1).factorization 3 = (p*b-1).factorization 3 ∧
      3^(3*((p*b-1).factorization 3)) < 34*rest+1 ∧
      (p*b-1).factorization 3 + 124 ≤ finish a 130 := by
  have he : after 52969 1 = finish rest 130 := second130
  rw [he,← show D (graham 1-1) = graham 2 from dGraham 0] at hf
  obtain ⟨a,p,b,hv,hw⟩ := gate rest 130 _ k restPos hd hn hf
  have hb := hv.2.2.1.one_lt.trans_le (Nat.le_mul_of_pos_right p hv.2.2.2.1)
  exact ⟨a,p,b,hv,hw,(cutDepth hv.1 hb).1,(cutCube hv.1 hb).2,cutCount hv.1 hb⟩

end Googology.PFR
