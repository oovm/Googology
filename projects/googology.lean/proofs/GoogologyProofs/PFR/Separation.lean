module
public import GoogologyProofs.PFR.Fine

@[expose] public section

namespace Googology.PFR

/-! # The two initial steps contributed by the actual prefix -/

theorem warmTop {p : ℕ} (hp : p.Prime) (k c : ℕ) (hc : 2*D k ≤ c) :
    2*A (k+1) (topCount k (p-1)*(c+(p-1))+2) ≤ finish p c := by
  let t := c+(p-1)
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  have h0 : 2*A (k+1) 2 ≤ t := by
    rw [show A (k+1) 2 = D k from hyperTwo k]; unfold t; omega
  have ht := topCopies k _ 2 t (Nat.pow_pos (n:=t) h1) h0
  rw [topPower h1,Nat.mul_comm t,Nat.add_comm 2] at ht
  rw [prime hp]; exact ht

theorem warmSquare (k c : ℕ) (hc : D (k+1) < c*c) : 2*D k ≤ c := by
  have h5 : 5 ≤ D k := (by decide : 5 ≤ 27).trans
    ((show 27 = D 0 from (hyperoperation_three 3 3).symm).le.trans (dMono.monotone (Nat.zero_le k)))
  have h4 : 4*(D k*D k) ≤ 3^(D k) := by
    suffices ∀ n : ℕ, 5 ≤ n → 4*(n*n) ≤ 3^n from this _ h5
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      have h := Nat.mul_le_mul_right n hn
      rw [pow_succ,Nat.add_mul,Nat.mul_add n n,Nat.one_mul,Nat.mul_one]; omega
  rw [dStep] at hc
  have hs := (h4.trans (aExp k _)).trans_lt hc
  by_contra! hg
  have ht := Nat.mul_le_mul hg.le hg.le
  rw [Nat.mul_mul_mul_comm,show 2*2 = 4 by decide] at ht
  exact not_le_of_gt hs ht

theorem extraRoom (k y : ℕ) (hy : 27 ≤ y) : 3^(y*y+y+3) ≤ A (k+1) y := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y by omega)
  have he : y = i+1 := by omega
  have hv : y*y+y+3 ≤ 3^i := by
    rw [he]
    have : 6 ≤ i := by omega
    clear hi he hy
    induction i, this using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      rw [Nat.pow_succ]
      have hh := Nat.mul_le_mul_right (n+1) (show 6 ≤ n+1 by omega)
      rw [Nat.add_mul (n+1) 1,Nat.mul_add (n+1) (n+1),Nat.one_mul,Nat.mul_one]; omega
  conv => rhs; rw [he,aStep]
  exact (exp_m.monotone (hv.trans (aExp (k+1) i))).trans (aExp k _)

theorem jointEntry {p : ℕ} (k t g : ℕ)
    (ht : t < D (k+2)) (hl : p-1 ≤ t) (hg : g ≤ D (k+2)) :
    Slack k ((p-1)^t*g) t 4 := by
  let y := D (k+2)
  let n := (p-1)^t*g
  have hy : 27 ≤ y := (show 27 = D 0 from (hyperoperation_three 3 3).symm).le.trans
    (dMono.monotone (Nat.zero_le _))
  have h0 : n ≤ 3^(y*y+y) := by
    rw [pow_add,Nat.pow_mul]
    have h := Nat.lt_pow_self (n:=y) (by decide : 1 < 3)
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left ((hl.trans ht.le).trans h.le) _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) ht.le)) (hg.trans h.le)
  have h2 : t+5 ≤ 3^(y*y+y) := by
    have hx := Nat.mul_le_mul_right y hy
    have hz := Nat.lt_pow_self (n:=y*y+y) (by decide : 1 < 3)
    change t < y at ht
    omega
  refine ⟨n+t+5,by omega,?_,(by omega : t ≤ n+t+5).trans (aSelf _ _).le⟩
  change n+t+5+10*n < A (k+2) 4
  calc
    _ < 3^(y*y+y)*3^3 := by rw [show 3^3 = 27 by decide]; omega
    _ = 3^(y*y+y+3) := (Nat.pow_add _ _ _).symm
    _ ≤ A (k+1) y := extraRoom _ y hy
    _ = A (k+2) 4 := (aStep (k+1) 3).symm

theorem carrySlack (k n c r b : ℕ) (hn : 0 < n) (hb : 0 < b) (hs : ¬ Tall (k+4) n)
    (hc : Slack k (n*b) c r) : Slack k b (finish n c) (r+topCount (k+1) n) := by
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
        have hv := slackJump hp (Nat.mul_pos hn hb) (dvd_mul_of_dvd_left hd b) hm hc
        rw [Nat.mul_div_right_comm hd] at hv
        exact ih _ hl _ _ hq hu hv
      · rw [List.filter_cons_of_neg (by simpa using ht)]
        have hv := slackStay hp (Nat.mul_pos hn hb) (dvd_mul_of_dvd_left hd b) (by omega) hc
        rw [Nat.mul_div_right_comm hd] at hv
        exact ih _ hl _ _ hq hu hv
    · rw [show n = 1 by omega, Nat.one_mul] at hc
      rw [show n = 1 by omega, finish.eq_1 1, dite_eq_right (by decide)]
      simpa [topCount,word] using hc

theorem pivotSlack {p : ℕ} (hp : p.Prime) (k c b : ℕ) (hi : height p ≤ k+4)
    (ht : c+(p-1) < D (k+2)) (hb : 0 < b) (hu : b ≤ D (k+2)) :
    Slack k b (finish p c) (topCount (k+1) (p-1)*(c+(p-1))+4) := by
  let t := c+(p-1)
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  have hl := carrySlack k _ _ _ _ (Nat.pow_pos (n:=t) h1) hb
    (boundPower _ _ h1 t (heightCeil hp hi)) (jointEntry k t b ht (by unfold t; omega) hu)
  rw [topPower h1,Nat.mul_comm t,Nat.add_comm 4] at hl
  rw [prime hp]; exact hl

/-! ## Reaching the next required prime or the end -/

noncomputable def between (k b : ℕ) :=
  (((word b).takeWhile (fun h => decide (h < k+4))).filter (fun h => decide (k+3 ≤ h))).length

theorem ceilingSquare {k b c r : ℕ} (hb : 0 < b) (hl : Slack k b c r)
    (hr : r < D (k+2)) : c*c < D (k+3) := by
  obtain ⟨x,hx,ht,hc⟩ := hl
  have hu : A (k+1) x * A (k+1) x < A (k+1) (x+1) := by
    rw [aStep k x]
    have h := (squareRoom _ (by have := aSelf (k+1) x; omega : 5 ≤ A (k+1) x)).trans (aExp k _)
    omega
  rw [dStep (k+2)]
  have hv : x+1 ≤ A (k+2) r := by omega
  have hs := (aMono (k+2)).monotone hr
  rw [Nat.succ_eq_add_one, aStep (k+1) r,show k+1+1=k+2 by omega] at hs
  exact (Nat.mul_le_mul hc hc).trans_lt (hu.trans_le (((aMono _).monotone hv).trans hs))

theorem nextSquare {b c k d : ℕ} (hb : 1 < b) (hu : b ≤ D (k+2))
    (ht : need (word b) d = k+4) (hi : k+4 ≤ height b.minFac)
    (hw : D (d-1) ≤ finish b c) : D (k+3) < c*c := by
  have hp := Nat.minFac_prime (show b ≠ 1 by omega)
  have hv := Nat.minFac_dvd b
  rw [wordStep hb,need] at ht
  have he : height b.minFac = k+5 ∧ need (word (b/b.minFac)) d = k+5 := by
    unfold back at ht; split_ifs at ht <;> omega
  have h : Pivot b 1 b.minFac (b/b.minFac) (k+2) d := by
    refine ⟨by rw [Nat.one_mul,Nat.mul_div_cancel' hv],by decide,hp,
      Nat.div_pos (Nat.minFac_le (by omega)) hp.pos,?_,?_,he⟩
    · intro q _ hq
      exact (Nat.le_of_dvd (by decide) hq).trans hp.pos
    · intro q hq hq'
      exact Nat.minFac_le_of_dvd hq.two_le (dvd_trans hq' (Nat.div_dvd_of_dvd hv))
  have h7 : 7 < D (k+2) := (by decide : 7 < 27).trans_le
    ((show 27 = D 0 from (hyperoperation_three 3 3).symm).le.trans (dMono.monotone (Nat.zero_le _)))
  have hr := fourSlots (k+1) b 3 (by exact (show 5 ≤ D (k+2) by omega)) hu h7
  have hh := (localWindow h c hr hw).2.2
  rw [finish.eq_1 1,dite_eq_right (by decide)] at hh
  exact hh

theorem passage (b c k d r : ℕ) (hb : 0 < b) (hu : b ≤ D (k+2))
    (ht : need (word b) d = k+4) (hd : 2 ≤ d)
    (hl : Slack k b c (r+4)) (hh : 2*A (k+2) (r+2) ≤ c) :
    (finish b c < 2*D (d-1) → r+between k b+2 < D (k+2)) ∧
    (D (d-1) ≤ finish b c → D (k+2) ≤ r+between k b+4) := by
  induction b using Nat.strong_induction_on generalizing c r with
  | ind b ih =>
    have stop (hs : between k b = 0) (hc : D (d-1) ≤ finish b c → D (k+3) ≤ c*c) :
        (finish b c < 2*D (d-1) → r+between k b+2 < D (k+2)) ∧
        (D (d-1) ≤ finish b c → D (k+2) ≤ r+between k b+4) := by
      rw [hs,Nat.add_zero]
      refine ⟨?_,fun hw => le_of_not_gt fun h => not_le_of_gt (ceilingSquare hb hl h) (hc hw)⟩
      intro hf
      by_contra! hg
      apply not_le_of_gt hf
      refine suffixLower b c d (k+4) hb hd (by omega) ht.le ?_
      change 2*D (k+3) ≤ c
      rw [dStep (k+2)]
      exact (Nat.mul_le_mul_left 2 ((aMono _).monotone hg)).trans hh
    by_cases he : 1 < b
    · have hp := Nat.minFac_prime (show b ≠ 1 by omega)
      have hv := Nat.minFac_dvd b
      have hq := Nat.div_pos (Nat.minFac_le hb) hp.pos
      have hlt := Nat.div_lt_self hb hp.one_lt
      by_cases hi : height b.minFac < k+4
      · rw [wordStep he,need] at ht
        have ht' : need (word (b/b.minFac)) d = k+4 := by
          unfold back at ht; split_ifs at ht <;> omega
        rw [consume he]
        rw [between,wordStep he,List.takeWhile_cons_of_pos (by simpa using hi)]
        by_cases hj : k+3 ≤ height b.minFac
        · rw [List.filter_cons_of_pos (by simpa using hj),List.length_cons,
            ← Nat.add_assoc r _ 1,Nat.add_right_comm r _ 1]
          have h := slackJump hp hb hv (by omega : height b.minFac ≤ k+3) hl
          have ha : 2*A (k+2) (r+1+2) ≤ finish b.minFac c := by
            obtain ⟨q,hq',hq'',heq⟩ := tallBelow hp (k+3) hj
            rw [← (hp.dvd_iff_eq hq'.ne_one).mp hq''] at heq
            rw [show r+1+2 = r+2+1 by omega,aStep (k+1)]
            exact (Nat.mul_le_mul_left 2 ((aMono _).monotone (Nat.le_succ _))).trans
              (chainPrime hp (k+1) heq _ _ hh)
          exact ih _ hlt _ (r+1) hq (hlt.le.trans hu) ht' h ha
        · rw [List.filter_cons_of_neg (by simpa using hj)]
          have h := slackStay hp hb hv (by omega : height b.minFac < k+3) hl
          exact ih _ hlt _ r hq (hlt.le.trans hu) ht' h (hh.trans (noDecrease _ _ hp.pos))
      · apply stop _ (fun hw => (nextSquare he hu ht (le_of_not_gt hi) hw).le)
        rw [between,wordStep he,List.takeWhile_cons_of_neg (by simpa using hi)]; rfl
    · have h1 : b = 1 := by omega
      apply stop (by simp [between,h1,word])
      intro hw
      rw [h1,word,Nat.primeFactorsList_one,List.map_nil,need] at ht
      rw [h1,finish.eq_1 1,dite_eq_right (by decide),show d-1 = k+3 by omega] at hw
      exact hw.trans (Nat.le_mul_of_pos_left _ (by have := aSelf (k+2) (r+2); omega))

theorem topRange {p : ℕ} (hp : p.Prime) (k : ℕ) (hi : height p = k+4) :
    1 ≤ topCount (k+1) (p-1) ∧ topCount (k+1) (p-1) ≤ p-1 := by
  classical
  have h1 := Nat.sub_pos_of_lt hp.one_lt
  obtain ⟨x,hx,hxp,h⟩ := tallBelow hp (k+4) hi.ge
  rw [← (hp.dvd_iff_eq hx.ne_one).mp hxp] at h
  obtain ⟨q,hq,hd,ht⟩ := h
  have ht' : Tall (k+3) q := ⟨q,hq,dvd_refl q,ht⟩
  have hq' : k+3 ≤ height q := Nat.le_findGreatest (P:=fun j => Tall j q)
    (by have := tallSize hq.pos ht'; omega) ht'
  have hmem : height q ∈ word (p-1) := List.mem_map_of_mem
    ((Nat.mem_primeFactorsList h1.ne').mpr ⟨hq,hd⟩)
  unfold topCount
  constructor
  · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem,by simpa using hq'⟩)
  · apply List.length_filter_le _ _ |>.trans
    rw [word,List.length_map]; exact factorCountLe h1

theorem betweenLe {b : ℕ} (k : ℕ) (hb : 0 < b) : between k b ≤ b := by
  unfold between
  apply List.length_filter_le _ _ |>.trans
  apply (List.takeWhile_prefix _).length_le.trans
  rw [word,List.length_map]; exact factorCountLe hb

theorem forceLarge {p b n k c : ℕ} (hp : p.Prime) (hi : height p = k+4)
    (hpq : p ≤ n) (hb : 0 < b) (hbq : b ≤ n)
    (hr : let w := 20*n+20; (w*w)*(w*w) < D (k+2))
    (ht : D (k+2) ≤ topCount (k+1) (p-1)*(c+(p-1))+between k b+2) :
    D (k+2) < c*c := by
  have h1 := (topRange hp k hi).2
  have h2 := betweenLe k hb
  let w := 20*n+20
  have h4 := Nat.mul_le_mul_right c (by unfold w; omega : topCount (k+1) (p-1) ≤ w)
  have h5 := Nat.mul_le_mul (by unfold w; omega : topCount (k+1) (p-1) ≤ w)
    (by omega : p-1 ≤ n)
  rw [Nat.mul_add] at ht
  have h6 : w*n + b + 2 ≤ w*w := by
    have h7 := Nat.mul_le_mul_left w (show n+1 ≤ w by unfold w; omega)
    rw [Nat.mul_add,Nat.mul_one] at h7
    have h8 : b+2 ≤ w := by unfold w; omega
    omega
  exact (squeeze (w:=w) (by unfold w; omega) hr (by omega : D (k+2) ≤ w*c+w*w)).2.2

noncomputable def weight (k p b c : ℕ) :=
  topCount (k+1) (p-1)*(c+(p-1))+between k b

theorem twoSides {n a p b k d : ℕ} (hv : Pivot n a p b (k+1) d)
    (hd : 2 ≤ d) (hr : let w := 20*n+20; (w*w)*(w*w) < D (k+2)) (u : ℕ) :
    let y := weight k p b (finish a u)
    (finish n u < 2*D (d-1) → y+2 < D (k+2)) ∧
    (D (d-1) ≤ finish n u → D (k+2) ≤ y+4) := by
  have hp := hv.2.2.1
  have hb := hv.2.2.2.1
  have hi : height p = k+4 := hv.2.2.2.2.2.2.1
  have ht : need (word b) d = k+4 := hv.2.2.2.2.2.2.2
  have hm := Nat.le_mul_of_pos_left (p*b) hv.2.1
  rw [← hv.1] at hm
  have hpq := (Nat.le_mul_of_pos_right p hb).trans hm
  have hbq := (Nat.le_mul_of_pos_left b hp.pos).trans hm
  have hu : b ≤ D (k+2) := by
    let w := 20*n+20
    have h1 : 0 < w := by unfold w; omega
    exact (show b ≤ w by unfold w; omega).trans ((Nat.le_mul_of_pos_left w h1).trans
      ((Nat.le_mul_of_pos_left (w*w) (Nat.mul_pos h1 h1)).trans hr.le))
  have he := pivotRun hv u
  have hboth (h1 : D (k+2) < finish a u*finish a u) (h2 : finish a u+(p-1) < D (k+2)) :=
    passage b (finish p (finish a u)) k d (topCount (k+1) (p-1)*(finish a u+(p-1))) hb hu ht hd
      (pivotSlack hp k _ _ hi.le h2 hb hu) (warmTop hp (k+1) _ (warmSquare _ _ h1))
  dsimp only [weight]
  constructor
  · intro hf
    have hf' := he.symm.trans_lt hf
    have h2 := (blockedStep _ (k+1) _ _ _ hp hb hd hi.ge ht.le hf').1
    by_contra! hg
    exact not_le_of_gt ((hboth (forceLarge hp hi hpq hb hbq hr hg) h2).1 hf') hg
  · intro hw
    have h1 := (localWindow hv u hr hw).2.2
    have hm' := Nat.mul_le_mul_right (finish a u+(p-1)) (topRange hp _ hi).1
    rw [Nat.one_mul] at hm'
    by_contra! hg
    exact not_le_of_gt hg ((hboth h1 (by omega)).2 (hw.trans he.le))

/-! ## Per-round certificates and the final comparison -/

theorem roundSides {i a p b k : ℕ} (hv : Pivot (after 52969 i) a p b (k+1) (graham (i+1)))
    (hs : seed i < k+4) :
    let y := weight k p b (finish a 1)
    (D (k+2) ≤ y+2 → 2*graham (i+2) ≤ after 52969 (i+1)) ∧
    (y+4 < D (k+2) → after 52969 (i+1) < graham (i+2)) := by
  have hr := (seedFourth i).trans_le (dMono.monotone (by omega : seed i-1 ≤ k+2))
  have ht := twoSides hv (le_trans (by decide) (grahamLarge (i+1)).1) hr 1
  rw [afterNext,← dGraham i]
  exact ⟨fun h => le_of_not_gt fun he => not_le_of_gt (ht.1 he) h,
    fun h => lt_of_not_ge fun he => not_le_of_gt h (ht.2 he)⟩

theorem finalSides {a p b k : ℕ} (hv : Pivot (after 52969 62) a p b (k+1) (graham 63))
    (hs : seed 62 < k+4) :
    let y := weight k p b (finish a 1)
    (D (k+2) ≤ y+2 → 2*graham 64 ≤ F 52969) ∧ (y+4 < D (k+2) → F 52969 < graham 64) :=
  roundSides hv hs

theorem roundPair (i k : ℕ) (hs : seed i < k+4) (hd : k+4 ≤ graham (i+1))
    (hw : graham (i+2) ≤ after 52969 (i+1)) (hf : after 52969 (i+1) < 2*graham (i+2)) :
    ∃ a p b : ℕ, Pivot (after 52969 i) a p b (k+1) (graham (i+1)) ∧
      let y := weight k p b (finish a 1)
      D (k+2) = y+3 ∨ D (k+2) = y+4 := by
  obtain ⟨a,p,b,hv,_⟩ := roundNarrow i k hs hd hw hf
  have ht := roundSides hv hs
  have h1 := mt ht.1 (not_le_of_gt hf)
  have h2 := mt ht.2 (not_lt_of_ge hw)
  exact ⟨a,p,b,hv,by dsimp only; omega⟩

theorem secondExact {a p b k : ℕ} (hv : Pivot rest a p b (k+1) (graham 1)) (hk : 2 ≤ k)
    (hw : graham 2 ≤ after 52969 1) (hf : after 52969 1 < 2*graham 2) :
    D (k+2) = weight k p b (finish a 130)+3+between k b%2 := by
  have he : after 52969 1 = finish rest 130 := second130
  rw [he,← show D (graham 1-1) = graham 2 from dGraham 0] at hw hf
  have hr := fourthRoom.trans_le (dMono.monotone (by omega : 4 ≤ k+2))
  have ht := twoSides hv (le_trans (by decide) (grahamLarge 1).1) hr 130
  have h1 := ht.1 hf
  have h2 := ht.2 hw
  have := evenWeight hv
  have := oddD (k+2)
  unfold weight at *
  omega

theorem D144 (k : ℕ) : D k%144 = 27 := by
  have pow3 (n : ℕ) (hn : n%4 = 3) : 3^n%144 = 27 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases he : 4 ≤ n
      · have h := ih (n-4) (by omega) (by omega)
        rw [show n = n-4+4 by omega,pow_add,Nat.mul_mod,h]; decide
      · rw [show n = 3 by omega]; decide
  suffices ∀ n : ℕ, n%4 = 3 → A k n%144 = 27 from this 3 rfl
  induction k with
  | zero =>
    intro n hn
    rw [A,hyperoperation_three]; exact pow3 n hn
  | succ k ih =>
    have h : ∀ n : ℕ, A (k+1) (n+1)%4 = 3 := by
      intro n
      induction n with
      | zero => rw [A,hyperOne]
      | succ n hn =>
        rw [aStep k (n+1)]
        have := ih _ hn; omega
    intro n hn
    rw [show n = n-2+1+1 by omega, aStep k (n-2+1)]
    exact ih _ (h _)

theorem emptyBetween {a p b k : ℕ} (hv : Pivot rest a p b (k+1) (graham 1)) (hk : 2 ≤ k)
    (h0 : between k b = 0) (hw : graham 2 ≤ after 52969 1) (hf : after 52969 1 < 2*graham 2) :
    let v := topCount (k+1) (p-1)*(finish a 130+(p-1))
    D (k+2) = v+3 ∧ v%144 = 24 ∧ 8 ∣ v ∧ ¬16 ∣ v ∧ 3 ∣ v ∧ ¬9 ∣ v := by
  have he := secondExact hv hk hw hf
  rw [weight,h0] at he
  have hm := D144 (k+2)
  dsimp only
  omega

end Googology.PFR
