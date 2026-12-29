module
public import GoogologyProofs.PFR.Staircase
public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace Googology.PFR

/-! ## Certifying the actual small prime prefix -/

def red11 (m z : ℕ) := ((2*z+26)*3^(z+10)+(m-6))%m

theorem red11Spec (m : ℕ) (hm : 6 ≤ m) (hp : 3^(10+m)%m = 3^10%m)
    (x : ℕ) : finish 11 x%m = red11 m (x%m) := by
  have shift (u : ℕ) : 3^(u+m+10)%m = 3^(u+10)%m := by
    rw [show u+m+10 = u+(10+m) by omega, pow_add, Nat.mul_mod, hp, ← Nat.mul_mod, ← pow_add]
  have hr (r k : ℕ) : 3^(r+m*k+10)%m = 3^(r+10)%m := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc,shift,ih]
  have e := hr (x%m) (x/m)
  rw [Nat.mod_add_div] at e
  have h := eleven x
  rw [show 2*(x+10)+6 = 2*x+26 by omega] at h
  unfold red11
  calc
    _ = (finish 11 x + m)%m := (Nat.add_mod_right _ _).symm
    _ = ((2*x+26)*3^(x+10)+(m-6))%m := by rw [← h]; congr 1; omega
    _ = _ := by
      have he : (2*x+26)%m = (2*(x%m)+26)%m := by
        rw [Nat.add_mod, Nat.add_mod (2*(x%m)), Nat.mul_mod 2 x m, Nat.mul_mod 2 (x%m) m, Nat.mod_mod]
      rw [Nat.add_mod, Nat.add_mod ((2*(x%m)+26)*_), Nat.mul_mod, Nat.mul_mod (2*(x%m)+26), he, e]

theorem iterPeriod {α : Type} (f : α → α) (z : α) (b t k : ℕ)
    (h : f^[t] (f^[b] z) = f^[b] z) : f^[b+t*k] z = f^[b] z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, show b+(t*k+t) = t+(b+t*k) by omega,
      Function.iterate_add_apply, ih,h]

def red23 (m t z : ℕ) := (red11 m)^[z%t+22] (2*(z+22)%m)

def ok23 (m t z : ℕ) := decide ((red11 m)^[t] (red23 m t z) = red23 m t z)

theorem red23Spec (m t : ℕ) (hm : 6 ≤ m) (hp : 3^(10+m)%m = 3^10%m) (hd : t ∣ m)
    (x z : ℕ) (he : x%m = z) (hok : ok23 m t z = true) : finish 23 x%m = red23 m t z := by
  have hit (k y : ℕ) : (finish 11)^[k] y%m = (red11 m)^[k] (y%m) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',red11Spec m hm hp,ih,Function.iterate_succ_apply']
  have h1 : 2*(x+22)%m = 2*(z+22)%m := by
    rw [← he, Nat.mul_mod, Nat.mul_mod 2 (x%m+22), Nat.add_mod x, Nat.add_mod (x%m) 22, Nat.mod_mod]
  have h2 : x%t = z%t := by rw [← he,Nat.mod_mod_of_dvd _ hd]
  have e := Nat.mod_add_div x t
  rw [h2] at e
  rw [high p23 Nat.prime_eleven (by decide),hit,h1,
    show x+22 = z%t+22+t*(x/t) by omega]
  exact iterPeriod _ _ _ _ _ (of_decide_eq_true hok)

def track (m t z : ℕ) : ℕ → ℕ
  | 0 => z
  | n+1 => red23 m t (track m t z n)

def valid (m t z : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => valid m t z n && ok23 m t (track m t z n)

theorem trackSpec (m t : ℕ) (hm : 6 ≤ m) (hp : 3^(10+m)%m = 3^10%m) (hd : t ∣ m)
    (x z n : ℕ) (he : x%m = z) (hv : valid m t z n = true) :
    (finish 23)^[n] x%m = track m t z n := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [valid, Bool.and_eq_true] at hv
    rw [Function.iterate_succ_apply', track]
    exact red23Spec m t hm hp hd _ _ (ih hv.1) hv.2

theorem lockIter (f : ℕ → ℕ) (m y t z k : ℕ)
    (h : ∀ x : ℕ, x%m = z → f^[t] x%m = z) (hy : y%m = z) : f^[t*k] y%m = z := by
  induction k with
  | zero => simpa using hy
  | succ k ih => rw [Nat.mul_succ,Nat.add_comm,Function.iterate_add_apply]; exact h _ ih

theorem seedResidue (m t b u y r z : ℕ) (hm : 6 ≤ m) (hp : 3^(10+m)%m = 3^10%m)
    (hd : t ∣ m) (hb : finish 7 (finish 7 0)%m = b) (hok : ok23 m t b = true)
    (hu : red23 m t b = u) (hy : 2*(u+46)%m = y) (hr : u%t+46 = r)
    (hv : valid m t y r = true) (hz : track m t y r = z)
    (hv' : valid m t z t = true) (hz' : track m t z t = z) : finish 52969 0%m = z := by
  have hU : U%m = u := (red23Spec m t hm hp hd _ b hb hok).trans hu
  have hY : 2*(U+46)%m = y := by
    rw [← hy, ← hU, Nat.mul_mod, Nat.mul_mod 2 (U%m+46), Nat.add_mod U, Nat.add_mod (U%m) 46, Nat.mod_mod]
  have hk : U+46 = t*(U/t)+r := by
    have e := Nat.mod_add_div U t
    rw [← hU, Nat.mod_mod_of_dvd _ hd] at hr
    omega
  have step : ∀ x : ℕ, x%m = z → (finish 23)^[t] x%m = z :=
    fun x hx => (trackSpec m t hm hp hd x z t hx hv').trans hz'
  rw [orbitEnd, orbit, show (finish 23)^[U+46] = (finish 23)^[t*(U/t)+r] by rw [hk],
    Function.iterate_add_apply]
  exact lockIter _ _ _ _ _ _ step ((trackSpec m t hm hp hd _ y r hY hv).trans hz)

set_option exponentiation.threshold 1200 in
theorem baseResidues : finish 7 (finish 7 0)%42 = 36 ∧ finish 7 (finish 7 0)%156 = 72 ∧
    finish 7 (finish 7 0)%220 = 20 := by
  have h : finish 7 0 = 1020 := by have := seven 0; omega
  have ht : finish 7 1020 = 2056 * 2^1026 - 4 := Nat.eq_sub_of_add_eq (seven 1020)
  rw [h, ht]; decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem smallResidues : finish 52969 0%42 = 18 ∧ finish 52969 0%156 = 36 ∧
    finish 52969 0%220 = 64 := by
  refine ⟨?_,?_,?_⟩
  · apply seedResidue 42 3 36 0 8 46 18 _ _ _ baseResidues.1 <;> decide +kernel
  · apply seedResidue 156 12 72 72 80 46 36 _ _ _ baseResidues.2.1 <;> decide +kernel
  · apply seedResidue 220 20 20 108 88 54 64 _ _ _ baseResidues.2.2 <;> decide +kernel

theorem min17Aux (n a : ℕ) (hm : n%360 = 157) (h0 : a = 12*n)
    (h7 : a%42 = 18) (h13 : a%156 = 36) (h11 : a%220 = 64) (hd17 : 17 ∣ n) :
    n.minFac = 17 := by
  have hm2 : n ≠ 1 := by intro he; rw [he] at hm; exact (by decide : ¬ 1%360 = 157) hm
  have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 17) hd17
  have hp := Nat.minFac_prime hm2
  have hd := Nat.minFac_dvd n
  have choices : ∀ p : Fin 18, Nat.Prime p.val → p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨
      p.val = 7 ∨ p.val = 11 ∨ p.val = 13 ∨ p.val = 17 := by
    simp only [Nat.prime_def_lt]
    decide
  have hs := choices ⟨n.minFac,Nat.lt_succ_of_le hle⟩ hp
  change n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 5 ∨ n.minFac = 7 ∨ n.minFac = 11 ∨
    n.minFac = 13 ∨ n.minFac = 17 at hs
  have h2 : ¬ 2 ∣ n := by clear * - hm; omega
  have h3 : ¬ 3 ∣ n := by clear * - hm; omega
  have h5 : ¬ 5 ∣ n := by clear * - hm; omega
  have h7' : ¬ 7 ∣ n := by clear * - h7 h0; omega
  have h11' : ¬ 11 ∣ n := by clear * - h11 h0; omega
  have h13' : ¬ 13 ∣ n := by clear * - h13 h0; omega
  rcases hs with e|e|e|e|e|e|e <;> rw [e] at hd <;> first | exact e | contradiction

theorem prefix17 : M.minFac = 17 := by
  have h0 : finish 52969 0 = 12*M := by unfold M; have := firstMod; omega
  exact min17Aux M _ residue360 h0 smallResidues.1 smallResidues.2.1 smallResidues.2.2 hit17

theorem second130 : after 52969 1 = finish (M/17) 130 := by
  have hm := residue360
  change finish (finish 52969 0) 1 = _
  rw [second]
  change finish M 10 = _
  have ht : 1 < M := by have h := Nat.mod_le M 360; omega
  rw [consume ht,prefix17,action17]

/-! ## A warm start at height two -/

/-- In order, select occurrences of heights at least s+1 through d. -/
inductive Climb (d : ℕ) : ℕ → List ℕ → Prop
  | done {s w} : d ≤ s → Climb d s w
  | skip {s h w} : Climb d s w → Climb d s (h::w)
  | take {s h w} : s < h → Climb d (s+1) w → Climb d s (h::w)

theorem tallBelow {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k ≤ height p) : Tall k p := by
  suffices ∀ j : ℕ, k ≤ j → Tall j p → Tall k p from this _ hk (heightSpec hp)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact id
  | succ j _ ih => exact fun ht => ih (tallPred j p hp.pos ht)

theorem climbLower (d n s c : ℕ) (hn : 0 < n) (hs : 1 ≤ s) (hc : 2*D (s-1) ≤ c)
    (h : Climb d s (word n)) : 2*D (d-1) ≤ finish n c := by
  induction n using Nat.strong_induction_on generalizing s c with
  | ind n ih =>
    have endNow (he : d ≤ s) : 2*D (d-1) ≤ finish n c :=
      (Nat.mul_le_mul_left _ (dMono.monotone (by omega : d-1 ≤ s-1))).trans
        (hc.trans (noDecrease _ _ hn))
    by_cases he : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hq := Nat.div_pos (Nat.le_of_dvd hn (Nat.minFac_dvd n)) hp.pos
      have dr := Nat.div_lt_self hn hp.one_lt
      rw [wordStep he] at h
      cases h with
      | done hv => exact endNow hv
      | skip hw =>
        rw [consume he]
        exact ih _ dr s _ hq hs (hc.trans (noDecrease _ _ hp.pos)) hw
      | take ht hw =>
        rw [consume he]
        have ht' := tallBelow hp (s-1+2) (by omega)
        have hh := warmRise (s-1) n.minFac c hp.pos ht' hc
        rw [Nat.sub_add_cancel hs] at hh
        exact ih _ dr (s+1) _ hq (by omega) hh.le hw
    · rw [show n = 1 by omega, word, Nat.primeFactorsList_one, List.map_nil] at h
      cases h with
      | done hv => exact endNow hv

theorem stairsClimb (s d : ℕ) (w : List ℕ) (h : (stairs s (d-s)).Sublist w) : Climb d s w := by
  induction w generalizing s with
  | nil =>
    have hl := h.length_le
    rw [(stairsInfo _ _).2.1,List.length_nil] at hl
    exact .done (by omega)
  | cons x w ih =>
    by_cases he : d ≤ s
    · exact .done he
    · rw [show d-s = d-(s+1)+1 by omega,stairs] at h
      cases h with
      | cons _ ht =>
        apply Climb.skip
        apply ih
        rw [show d-s = d-(s+1)+1 by omega,stairs]
        exact ht
      | cons_cons _ ht => exact .take (by omega) (ih (s+1) ht)

def rest := M/17

theorem restPos : 0 < rest := by
  have hm := Nat.mod_le M 360
  rw [residue360] at hm
  exact Nat.div_pos (by omega : 17 ≤ M) (by decide)

theorem restSpace : Upper 5 rest 130 := by
  have h0 : finish 52969 0 = 12*M := by unfold M; have := firstMod; omega
  have hm := Nat.mod_le M 360
  rw [residue360] at hm
  have hs : 11*finish 52969 0+5 < D (5-1) := firstSpace
  have hl := Nat.div_le_self M 17
  refine ⟨rest+130,by omega,?_,(by omega : 130 ≤ rest+130).trans (aSelf _ _).le⟩
  unfold rest; omega

theorem restClimb (h : Climb (graham 1) 1 (word rest)) : 2*graham 2 ≤ after 52969 1 := by
  have hb : 2*D (1-1) ≤ 130 := by
    rw [show D (1-1) = 27 from hyperoperation_three 3 3]; decide
  rw [second130, ← show D (graham 1-1) = graham 2 from dGraham 0]
  exact climbLower _ _ _ _ restPos le_rfl hb h

theorem restFail (h : 5 < need (word rest) (graham 1)) : F 52969 < graham 64 := by
  have hx := cold rest 130 (graham 1) 5 restPos (by decide) restSpace h
  rw [show D (graham 1-1) = graham 2 from dGraham 0] at hx
  have hm : after 52969 1 < graham 2 := second130.trans_lt hx
  have ht := cannotCatch (i:=1) (r:=62) (by decide) hm.le
  exact (show after 52969 (62+1) < graham (62+2) by
    rw [afterNext]; exact missing (r:=62) (afterPos _) ht)

theorem restFork (h : ¬ 2*graham 2 ≤ after 52969 1) (hf : ¬ F 52969 < graham 64) :
    (stairs 5 (graham 1-5)).Sublist (word rest) ∧ ¬ Climb (graham 1) 1 (word rest) := by
  have h0 : 2 ≤ graham 1 := le_trans (by decide) (grahamLarge 1).1
  have hl : 1 < need (word rest) (graham 1) := by
    by_contra hr
    have ht := hot _ 130 _ restPos h0 (le_of_not_gt hr)
    rw [show D (graham 1-1) = graham 2 from dGraham 0] at ht
    exact h (by rw [second130]; exact ht)
  exact ⟨hasStairs _ _ _ (by omega) (by decide) hl (le_of_not_gt (mt restFail hf)), mt restClimb h⟩

theorem excludeFoil (r : ℕ) : finish 52969 0 ≠ foil r := by
  intro h
  have hd : 13 ∣ finish 52969 0 := by
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 13 (by decide : 4 ≠ 0)) _) _
  have he := smallResidues.2.1
  omega

theorem jointMod : M%360360 = 343957 := by
  have h0 : finish 52969 0 = 12*M := by unfold M; have := firstMod; omega
  have h7 : M%7 = 5 := by have := smallResidues.1; omega
  have h11 : M%11 = 9 := by have := smallResidues.2.2; clear h7; omega
  have h13 : M%13 = 3 := by have := smallResidues.2.1; clear h7 h11; omega
  have merge (x y : ℕ) (a b : ℕ) (hc : a.Coprime b) (ha : x%a = y%a) (hb : x%b = y%b) :
      x%(a*b) = y%(a*b) := (Nat.modEq_and_modEq_iff_modEq_mul (a:=x) (b:=y) hc).mp ⟨ha,hb⟩
  exact merge M 343957 (360*7*11) 13 (by decide)
    (merge M 343957 (360*7) 11 (by decide) (merge M 343957 360 7 (by decide) residue360 h7) h11) h13

/-! ## One simultaneous short-chain control -/

def modelM (r : ℕ) := 17*251^(60*r+2)*401*541

theorem modelMod (r : ℕ) : modelM r%360360 = 343957 := by
  rw [modelM, pow_add, pow_mul, show 17*((251^60)^r*251^2)*401*541 =
    (251^60)^r*(17*251^2*401*541) by
      rw [← Nat.mul_assoc 17, Nat.mul_comm 17, Nat.mul_assoc ((251^60)^r),
        Nat.mul_assoc ((251^60)^r), Nat.mul_assoc ((251^60)^r)], Nat.mul_mod, Nat.pow_mod (251^60),
    show 251^60%360360 = 1 by decide, one_pow]
  decide

theorem modelObs (r : ℕ) :
    (12*modelM r)%4320 = 1884 ∧ 17 ∣ modelM r ∧ (12*modelM r)%42 = 18 ∧
    (12*modelM r)%156 = 36 ∧ (12*modelM r)%220 = 64 ∧ (modelM r).minFac = 17 := by
  have step (m : ℕ) (hd : m ∣ 12*360360) : (12*modelM r)%m = (12*343957)%m := by
    rw [← Nat.mod_mod_of_dvd _ hd, Nat.mul_mod_mul_left, modelMod]
  have h0 : modelM r%360 = 157 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 360 ∣ 360360),modelMod]
  have h17 : 17 ∣ modelM r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have h7 : (12*modelM r)%42 = 18 := step _ (by decide)
  have h13 : (12*modelM r)%156 = 36 := step _ (by decide)
  have h11 : (12*modelM r)%220 = 64 := step _ (by decide)
  exact ⟨step _ (by decide),h17,h7,h13,h11,min17Aux _ _ h0 rfl h7 h13 h11 h17⟩

theorem modelShort (r : ℕ) : ¬ Tall 3 (12*modelM r) := by
  rintro ⟨p,hp,hd,q,hq,hqp,v,hv,hvq,h⟩
  change 1 < v-1 at h
  have he : p-1 ∣ 2^4*3^3*5^3 := by
    rcases hp.dvd_mul.mp hd with a|a
    · have hl : p ≤ 12 := Nat.le_of_dvd (by decide) a
      have hp2 := hp.two_le
      have hd' : ∀ z : Fin 13, 2 ≤ z.val → z.val ∣ 12 → z.val-1 ∣ 2^4*3^3*5^3 ∨ z.val = 12 := by decide
      rcases hd' ⟨p,Nat.lt_succ_of_le hl⟩ hp2 a with e|e
      · exact e
      · change p = 12 at e; rw [e] at hp; exact False.elim ((by decide : ¬Nat.Prime 12) hp)
    · have h251 : Nat.Prime 251 := Nat.prime_def_lt.mpr (by decide +kernel)
      have h401 : Nat.Prime 401 := Nat.prime_def_lt.mpr (by decide +kernel)
      have h541 : Nat.Prime 541 := Nat.prime_def_lt.mpr (by decide +kernel)
      rcases hp.dvd_mul.mp a with b|b
      · rcases hp.dvd_mul.mp b with c|c
        · rcases hp.dvd_mul.mp c with d|d
          · rw [← (p17.dvd_iff_eq hp.ne_one).mp d]; decide
          · rw [← (h251.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow d)]; decide
        · rw [← (h401.dvd_iff_eq hp.ne_one).mp c]; decide
      · rw [← (h541.dvd_iff_eq hp.ne_one).mp b]; decide
  have hh : q-1 ∣ 2^2 := by
    rcases hq.dvd_mul.mp (dvd_trans hqp he) with a|a
    · rcases hq.dvd_mul.mp a with b|b
      · rw [← (Nat.prime_two.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow b)]; decide
      · rw [← (Nat.prime_three.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow b)]; decide
    · rw [← (Nat.prime_five.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow a)]; decide
  have := Nat.le_of_dvd (by decide : 0 < 2) (hv.dvd_of_dvd_pow (dvd_trans hvq hh))
  omega

theorem modelWindow (r : ℕ) (hr : 9 ≤ r) : r < 12*modelM r ∧ 12*modelM r < T r := by
  have hu : 360*r+36 < E r := by
    induction r, hr using Nat.le_induction with
    | base => exact (show 360*9+36 < 3^9 by decide)
    | succ r h ih => unfold E at *; rw [Nat.pow_succ]; omega
  have ht : E r ≤ T (r-1) := by
    have hh := doubleExp (r-2)
    have h2 := te (r-2)
    rw [show r-1 = r-2+1 by omega, Tstep]
    exact exp_m.monotone (by omega)
  have he : 12*modelM r = 251^(60*r)*(12*17*251^2*401*541) := by
    unfold modelM
    rw [pow_add, ← Nat.mul_assoc 17, Nat.mul_comm 17, Nat.mul_assoc (251^(60*r)),
        Nat.mul_assoc (251^(60*r)), Nat.mul_assoc (251^(60*r)), ← Nat.mul_assoc 12,
        Nat.mul_comm 12 (251^(60*r))]
    simp only [Nat.mul_assoc]
  rw [he]
  constructor
  · exact lt_of_le_of_lt (by omega : r ≤ 60*r) ((Nat.lt_pow_self (by decide : 1 < 251)).trans_le
      (Nat.le_mul_of_pos_right _ (by decide)))
  calc
    _ ≤ (3^6)^(60*r)*3^36 := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide : 251 ≤ 3^6) _) (by decide)
    _ = E (360*r+36) := by rw [← Nat.pow_mul, ← Nat.pow_add, show 6*(60*r) = 360*r by omega]; rfl
    _ < E (T (r-1)) := exp_m (hu.trans_le ht)
    _ = T r := by rw [← Tstep,Nat.sub_add_cancel (by omega : 1 ≤ r)]

theorem matchedPrefix :
    let r := P (U+49)
    let a := 12*modelM r
    r < a ∧ a < P (U+50) ∧ modelM r%360360 = 343957 ∧ (modelM r).minFac = 17 ∧ ¬ Tall 3 a ∧ finish a 1 < graham 2 := by
  intro r a
  have hr : 9 ≤ r := le_trans (by omega : 9 ≤ U+49) (pm.id_le _)
  obtain ⟨hl,hu⟩ := modelWindow r hr
  have hw : a < P (U+50) := hu.trans_eq (Pstep (U+49)).symm
  refine ⟨hl,hw,modelMod r,(modelObs r).2.2.2.2.2,modelShort r,?_⟩
  have h0 := capC _ capB
  have hh : a < P (P 4) := hw.trans (pm (by change 4*(U+46) < P 4 at h0; omega))
  have h := hh.trans startSpace
  have hq : 1+6*a+5 < A 5 3 := by
    have hq := aQuant 4 (A 4 3) (by omega)
    rw [show A 5 3 = A 4 (A 4 3) by rw [aStep 4 2,show A (4+1) 2 = A 4 3 from hyperTwo 4]]
    omega
  have hg : 130 < graham 1 := (grahamLarge 0).2
  have hb := sharpBound 1 a 1 (by omega) (modelShort r)
  rw [grahamNext 1, show graham 1+2 = graham 1-1+3 by omega]
  refine (hb.trans_lt (aMono 1 hq)).trans_le ((aLevel (by decide : 1 ≤ 5) _).trans ?_)
  rw [show A 5 (A 5 3) = A 6 3 by rw [aStep 5 2,show A (5+1) 2 = A 5 3 from hyperTwo 5]]
  exact aLevel (by omega : 6 ≤ graham 1-1) _

end Googology.PFR
