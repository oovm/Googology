module
public import GoogologyProofs.PFR.Transfer

@[expose] public section

namespace Googology.PFR

/-! # Charging only the highest predecessors, with an additive remainder -/

def Slack (k n c r : ℕ) :=
  ∃ x : ℕ, n+5 ≤ x ∧ x+10*n < A (k+2) r ∧ c ≤ A (k+1) x

theorem slackStay {p n c k r : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n)
    (hl : height p < k+3) (hc : Slack k n c r) : Slack k (n/p) (finish p c) r := by
  obtain ⟨x,hx,hu,hc⟩ := hc
  have hpn := Nat.le_of_dvd hn hd
  have hq := Nat.div_lt_self hn hp.one_lt
  have h2 := Nat.mul_le_mul_right (n/p) hp.two_le
  rw [Nat.mul_div_cancel' hd] at h2
  classical
  have hs : ¬ Tall (k+3) p := by
    intro h
    have hh : k+3 ≤ height p := Nat.le_findGreatest (P:=fun j => Tall j p)
      (by have := tallSize hp.pos h; omega) h
    omega
  exact ⟨x+5*p,by omega,by omega,blockCap k (sharpBound k) p _ _ hp.pos hs (by omega) hc⟩

theorem slackJump {p n c k r : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n)
    (hl : height p ≤ k+3) (hc : Slack k n c r) : Slack k (n/p) (finish p c) (r+1) := by
  obtain ⟨x,hx,hu,hc⟩ := hc
  have hpn := Nat.le_of_dvd hn hd
  have hq := Nat.div_lt_self hn hp.one_lt
  let y := A (k+1) (x+1)
  let t := c+(p-1)
  have hy : A (k+1) x + A (k+1) x < y := by
    unfold y; rw [aStep]; exact aTwice k _
  have he := aSelf (k+1) x
  have ht := childRoom k (p-1) t y (by omega) (by unfold t; omega) (by omega)
  have hh : A k (A k y) = A (k+1) (x+3) := by unfold y; rw [← aStep,← aStep]
  refine ⟨A (k+1) (x+3),by have := aSelf (k+1) (x+3); omega,?_,?_⟩
  · rw [aStep (k+1) r, show k+1+1 = k+2 by omega]
    exact (grows (aMono (k+1)) _ _).trans_lt ((aMono (k+1)) (by omega))
  · have h1 := Nat.sub_pos_of_lt hp.one_lt
    rw [prime hp]
    exact (sharpBound (k+1) _ _ (Nat.pow_pos h1) (boundPower _ _ h1 t (heightCeil hp hl))).trans
      ((aMono _).monotone (ht.trans_eq hh))

theorem slackBound (k n c r : ℕ) (hn : 0 < n) (hs : ¬ Tall (k+4) n)
    (hc : Slack k n c r) : finish n c < A (k+2) (r+topCount (k+1) n+1) := by
  classical
  induction n using Nat.strong_induction_on generalizing c r with
  | ind n ih =>
    by_cases he : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hd := Nat.minFac_dvd n
      have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      have hl := Nat.div_lt_self hn hp.one_lt
      have hu := shallowDiv _ _ _ (Nat.div_dvd_of_dvd hd) hn hs
      have hm : height n.minFac ≤ k+3 := by
        by_contra! hg
        obtain ⟨q,hq',hv,h⟩ := tallBelow hp (k+4) hg
        rw [← (hp.dvd_iff_eq hq'.ne_one).mp hv] at h
        exact hs ⟨_,hp,hd,h⟩
      rw [consume he,topCount,wordStep he]
      by_cases ht : k+1+2 ≤ height n.minFac
      · rw [List.filter_cons_of_pos (by simpa using ht),List.length_cons,
            ← Nat.add_assoc r _ 1,Nat.add_right_comm r _ 1]
        exact ih _ hl _ _ hq hu (slackJump hp hn hd hm hc)
      · rw [List.filter_cons_of_neg (by simpa using ht)]
        exact ih _ hl _ _ hq hu (slackStay hp hn hd (by omega) hc)
    · obtain ⟨x,_,hl,hc⟩ := hc
      rw [finish,dite_eq_right he,aStep (k+1)]
      exact hc.trans_lt ((aMono _) ((by omega : x < A (k+2) r).trans_le
        ((aMono (k+2)).monotone (Nat.le_add_right _ _))))

theorem entrySlack {p : ℕ} (hp : p.Prime) (k t : ℕ) (ht : t < D (k+2)) (hl : p-1 ≤ t) :
    Slack k ((p-1)^t) t 5 := by
  let y := D (k+2)
  let n := (p-1)^t
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  have hy : 5 ≤ y := by
    have hh := dMono.monotone (Nat.zero_le (k+2))
    rw [show D 0 = 27 from hyperoperation_three 3 3] at hh
    exact le_trans (by decide) hh
  have h0 : n ≤ 3^(y*y) := by
    rw [Nat.pow_mul]
    exact (Nat.pow_le_pow_left ((hl.trans ht.le).trans (Nat.lt_pow_self (by decide : 1 < 3)).le) _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) ht.le)
  have h2 : t+5 ≤ 3^(y*y) := by
    have hx := Nat.mul_le_mul_right y hy
    have hz := Nat.lt_pow_self (n:=y*y) (by decide : 1 < 3)
    change t < y at ht
    omega
  refine ⟨n+t+5,by omega,?_,(by omega : t ≤ n+t+5).trans (aSelf _ _).le⟩
  change n+t+5+10*n < A (k+2) 5
  calc
    _ < 3^(y*y)*3^3 := by rw [show 3^3 = 27 by decide]; omega
    _ = 3^(y*y+3) := (Nat.pow_add _ _ _).symm
    _ ≤ E (A (k+1) y) := exp_m.monotone ((show y*y+3 ≤ y*y+y+5 by omega).trans
        ((squareRoom y hy).trans (aExp _ _)))
    _ ≤ A (k+1) (A (k+1) y) := aExp _ _
    _ = A (k+2) 5 := by rw [aStep (k+1) 4,aStep (k+1) 3]; rfl

theorem topCost {p : ℕ} (hp : p.Prime) (k c : ℕ) (hi : height p ≤ k+4)
    (ht : c+(p-1) < D (k+2)) :
    finish p c < A (k+2) (topCount (k+1) (p-1)*(c+(p-1))+6) := by
  let t := c+(p-1)
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  have hl := slackBound k _ _ _ (Nat.pow_pos (n:=t) h1) (boundPower _ _ h1 t (heightCeil hp hi))
    (entrySlack hp k t ht (by unfold t; omega))
  rw [topPower h1,Nat.mul_comm t,Nat.add_comm 5, Nat.add_assoc] at hl
  rw [prime hp]; exact hl

open Classical

def FineUpper (s n c : ℕ) := ∃ x : ℕ, n+5 ≤ x ∧ x+4*countFactors n < D (s-1) ∧ c ≤ A (s-1) x

theorem fineStay {p n c s : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) (hp0 : p = n.minFac)
    (hs : 2 ≤ s) (ht : height p ≤ s) (hc : FineUpper s n c) :
    FineUpper s (n/p) (finish p c) := by
  obtain ⟨x,hx,hl,hc⟩ := hc
  have hpn := Nat.le_of_dvd hn hd
  have hq := Nat.div_lt_self hn hp.one_lt
  have heq : countFactors n = countFactors (n/p)+1 := by rw [hp0]; exact countStep (hp.one_lt.trans_le hpn)
  rw [heq] at hl
  have h2 := Nat.mul_le_mul_right (n/p) hp.two_le
  rw [Nat.mul_div_cancel' hd] at h2
  refine ⟨x+4, by omega, by omega, ?_⟩
  let j := s-2
  have ht' : ¬ Tall (j+3) p := by
    intro he
    have hle : j+3 ≤ height p := Nat.le_findGreatest (P:=fun k => Tall k p)
      (by have := tallSize hp.pos he; omega) he
    unfold j at *
    omega
  rw [show s-1 = j+1 by unfold j; omega] at hc ⊢
  have hv := fourPerPrime j _ _ _ hp.pos ht' (by omega : 5 ≤ x)
    (fun q _ h => (Nat.le_of_dvd hp.pos h).trans (by omega)) hc
  have h1 : countFactors p = 1 := by rw [countFactors,Nat.primeFactorsList_prime hp]; rfl
  rw [h1,Nat.mul_one] at hv
  exact hv

theorem fineJump {p n c s r : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) (hp0 : p = n.minFac)
    (hs : 2 ≤ s) (hr : s < r) (ht : height p ≤ r+1) (hc : FineUpper s n c) :
    FineUpper r (n/p) (finish p c) := by
  obtain ⟨x,hx,hl,hc⟩ := hc
  have hpn := Nat.le_of_dvd hn hd
  have hq := Nat.div_lt_self hn hp.one_lt
  have heq : countFactors n = countFactors (n/p)+1 := by rw [hp0]; exact countStep (hp.one_lt.trans_le hpn)
  rw [heq] at hl
  let j := s-2
  have he : s-1 = j+1 := by unfold j; omega
  let y := A (s-1) (x+1)
  let t := c+(p-1)
  have h1 : A (s-1) x + A (s-1) x < y := by
    unfold y; rw [he]; exact (aTwice j _).trans_eq (aStep j x).symm
  have h2 := aSelf (s-1) x
  have hy := childRoom j (p-1) t y (by omega) (by unfold t; omega) (by omega)
  have hu : A j (A j y) = A (s-1) (x+3) := by
    unfold y; rw [he, ← aStep, ← aStep]
  refine ⟨A (s-1) (x+3), by have := aSelf (s-1) (x+3); omega, ?_, ?_⟩
  · have h3 : x+3+4*countFactors (n/p) < D (s-1) := by omega
    exact (grows (aMono (s-1)) _ _).trans_lt (((aMono (s-1)) h3).trans_le
      ((dStep (s-1)).symm.le.trans (dMono.monotone (by omega))))
  · have hp1 := Nat.sub_pos_of_lt hp.one_lt
    have hst : ¬ Tall (r-1+2) (p-1) := heightCeil hp (by omega)
    rw [prime hp]
    exact (sharpBound (r-1) _ _ (Nat.pow_pos hp1) (boundPower _ _ hp1 t hst)).trans
      ((aMono _).monotone (hy.trans_eq hu))

theorem fineScan (n c s : ℕ) (hn : 0 < n) (hs : 2 ≤ s) (hc : FineUpper s n c) :
    finish n c < D (scan s (word n)) := by
  induction n using Nat.strong_induction_on generalizing c s with
  | ind n ih =>
    by_cases h : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hd := Nat.minFac_dvd n
      rw [wordStep h, consume h]
      have hm := moveGe s (height n.minFac)
      refine ih _ (Nat.div_lt_self hn hp.one_lt) _ (move s (height n.minFac))
        (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos) (hs.trans hm) ?_
      by_cases ht : height n.minFac ≤ s
      · rw [move, ite_eq_left ht]; exact fineStay hp hn hd rfl hs ht hc
      · apply fineJump hp hn hd rfl hs _ _ hc <;> unfold move <;> split_ifs <;> omega
    · rw [finish, dite_eq_right h, show n = 1 by omega, word, Nat.primeFactorsList_one]
      change c < D s
      obtain ⟨x,_,hl,hc⟩ := hc
      exact hc.trans_lt (((aMono _) (by omega : x < D (s-1))).trans_eq
        ((dStep (s-1)).symm.trans (by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)])))

theorem fineFloor {n a p b k d : ℕ} (hv : Pivot n a p b (k+1) d) (u : ℕ)
    (hs : 11*b+5 < D (k+2)) (hw : D (d-1) ≤ finish n u)
    (ht : finish a u+(p-1) < D (k+2)) :
    D (k+2) ≤ topCount (k+1) (p-1)*(finish a u+(p-1))+6+4*countFactors b := by
  rw [pivotRun hv] at hw
  obtain ⟨_,_,hp,hb,_,_,hi,hn⟩ := hv
  by_contra! h
  let v := topCount (k+1) (p-1)*(finish a u+(p-1))+6
  let x := max (b+5) v
  have hu : FineUpper (k+3) b (finish p (finish a u)) := by
    refine ⟨x,le_max_left _ _,?_,?_⟩
    · change x+4*countFactors b < D (k+2)
      have := factorCountLe hb
      unfold x v; omega
    · exact (topCost hp k _ hi.le ht).le.trans ((aMono _).monotone (le_max_right _ _))
  have hh := mt (needIff (word b) d (k+3) (by omega)).mpr (by omega)
  exact not_le_of_gt ((fineScan b _ _ hb (by omega) hu).trans_le (dMono.monotone (by omega))) hw

def Narrow (p k c b : ℕ) :=
  let v := topCount (k+1) (p-1)*(c+(p-1))
  v < D (k+2) ∧ D (k+2) ≤ v+6+4*countFactors b

theorem narrowAt {n a p b k d u : ℕ} (hv : Pivot n a p b (k+1) d) (hd : 2 ≤ d)
    (hs : 11*b+5 < D (k+2)) (hu : 1 ≤ u)
    (hw : D (d-1) ≤ finish n u) (hf : finish n u < 2*D (d-1)) :
    Narrow p k (finish a u) b := by
  have ht := topCeiling hv hd hu hf
  have he := hf
  rw [pivotRun hv] at he
  have h := blockedStep _ (k+1) _ _ _ hv.2.2.1 hv.2.2.2.1 hd
    hv.2.2.2.2.2.2.1.ge hv.2.2.2.2.2.2.2.le he
  exact ⟨ht,fineFloor hv u hs hw h.1⟩

theorem oddD (k : ℕ) : D k%2 = 1 := by
  suffices ∀ n : ℕ, A k n%2 = 1 from this 3
  induction k with
  | zero =>
    intro n
    rw [A,hyperoperation_three,Nat.pow_mod,show 3%2 = 1 by decide,one_pow]; rfl
  | succ k ih =>
    intro n
    cases n with
    | zero => rw [A,hyperoperation_ge_three_eq_one]
    | succ n => rw [aStep]; exact ih _

theorem evenWeight {a p b k d : ℕ} (hv : Pivot rest a p b (k+1) d) :
    (topCount (k+1) (p-1)*(finish a 130+(p-1)))%2 = 0 := by
  have hm : 17*rest = M := Nat.mul_div_cancel' hit17
  have he := residue360
  have hr : ¬2 ∣ rest := by omega
  have ha : ¬2 ∣ a := fun h => hr (hv.1.symm ▸ dvd_mul_of_dvd_left h (p*b))
  have hp : ¬2 ∣ p := fun h => hr (hv.1.symm ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h b) a)
  have h0 : finish a 130%2 = 0 := evenRun _ _ hv.2.1 (by
    rw [Nat.factorization_eq_zero_of_not_dvd ha])
  exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (by omega : 2 ∣ finish a 130+(p-1)) _)

theorem lastFive {n a p k d u : ℕ} (hv : Pivot n a p 1 (k+1) d) (hd : 2 ≤ d) (hu : 1 ≤ u)
    (hw : D (d-1) ≤ finish n u) (hf : finish n u < 2*D (d-1)) :
    let v := topCount (k+1) (p-1)*(finish a u+(p-1))
    v < D (k+2) ∧ D (k+2) < v+6 := by
  have h := topCeiling hv hd hu hf
  rw [pivotRun hv,finish.eq_1 1,dite_eq_right (by decide)] at hw hf
  obtain ⟨_,_,hp,_,_,_,hi,hn⟩ := hv
  rw [word,Nat.primeFactorsList_one,List.map_nil,need] at hn
  have he : d-1 = k+3 := by omega
  rw [he,dStep (k+2)] at hw hf
  have ht : finish a u+(p-1) < D (k+2) := by
    by_contra! hg
    have hx := trigger hp (k+1) (finish a u) hi.ge hg
    rw [dStep (k+2)] at hx
    exact not_le_of_gt hf hx
  exact ⟨h,(aMono (k+2)).lt_iff_lt.mp (hw.trans_lt (topCost hp k _ hi.le ht))⟩

theorem lastThree {a p k : ℕ} (hv : Pivot rest a p 1 (k+1) (graham 1))
    (hw : graham 2 ≤ after 52969 1) (hf : after 52969 1 < 2*graham 2) :
    let v := topCount (k+1) (p-1)*(finish a 130+(p-1))
    D (k+2) = v+1 ∨ D (k+2) = v+3 ∨ D (k+2) = v+5 := by
  have he : after 52969 1 = finish rest 130 := second130
  rw [he,← show D (graham 1-1) = graham 2 from dGraham 0] at hw hf
  obtain ⟨h1,h2⟩ := lastFive hv (le_trans (by decide) (grahamLarge 1).1) (by decide) hw hf
  have := oddD (k+2)
  have := evenWeight hv
  dsimp only; omega

theorem tailSpace {i k a p b : ℕ} (hv : Pivot (after 52969 i) a p b (k+1) (graham (i+1)))
    (hl : seed i < k+4) : 11*b+5 < D (k+2) := by
  have hb := (Nat.le_mul_of_pos_left b hv.2.2.1.pos).trans (Nat.le_mul_of_pos_left (p*b) hv.2.1)
  rw [← hv.1] at hb
  exact (show 11*b+5 ≤ 11*after 52969 i+5 by omega).trans_lt
    ((seedSpace i).2.2.trans_le (dMono.monotone (by omega : seed i-1 ≤ k+2)))

theorem roundNarrow (i k : ℕ) (hl : seed i < k+4) (hd : k+4 ≤ graham (i+1))
    (hw : graham (i+2) ≤ after 52969 (i+1)) (hf : after 52969 (i+1) < 2*graham (i+2)) :
    ∃ a p b : ℕ, Pivot (after 52969 i) a p b (k+1) (graham (i+1)) ∧ Narrow p k (finish a 1) b := by
  obtain ⟨a,p,b,hv,_⟩ := roundBand i (k+1) hl hd hw hf
  rw [afterNext,← dGraham i] at hw hf
  exact ⟨a,p,b,hv,narrowAt hv (by omega) (tailSpace hv hl) le_rfl hw hf⟩

theorem finalNarrow (hw : graham 64 ≤ F 52969) (hf : F 52969 < 2*graham 64)
    (k : ℕ) (hl : seed 62 < k+4) (hd : k+4 ≤ graham 63) :
    ∃ a p b : ℕ, Pivot (after 52969 62) a p b (k+1) (graham 63) ∧ Narrow p k (finish a 1) b :=
  roundNarrow 62 k hl hd hw hf

theorem fineLoss {a p b k : ℕ} (hv : Pivot (after 52969 62) a p b (k+1) (graham 63))
    (hl : seed 62 < k+4) (ht : finish a 1+(p-1) < D (k+2))
    (hc : topCount (k+1) (p-1)*(finish a 1+(p-1))+6+4*countFactors b < D (k+2)) :
    F 52969 < graham 64 := by
  by_contra! h
  have hw : D (graham 63-1) ≤ finish (after 52969 62) 1 :=
    (dGraham 62).le.trans (h.trans (afterNext 52969 62).le)
  exact not_le_of_gt hc (fineFloor hv 1 (tailSpace hv hl) hw ht)

end Googology.PFR
