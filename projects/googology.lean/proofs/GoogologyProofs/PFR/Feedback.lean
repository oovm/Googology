module
public import GoogologyProofs.PFR.Basic

@[expose] public section

/-! # Prime-Factor Feedback Rewriting: feedback and sharp growth bounds -/

namespace Googology.PFR

/-! ## Exact modular action of the nested 11, 23 and 47 steps -/

theorem step17 (x : ℕ) (e : x%16 = 4 ∨ x%16 = 12) :
    finish 11 x %16 = 12 ∧
    (x%16 = 4 → finish 11 x%17 = (4*x+12)%17) ∧
    (x%16 = 12 → finish 11 x%17 = (13*x+10)%17) := by
  have hx := mod32step x (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · intro he
    have h3 : 3^(x+10)%17 = 2 := by
      rw [show x+10 = 16*(x/16)+14 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
          show 3^16%17 = 1 by decide, one_pow]; decide
    have ht := congrArg (fun v : ℕ => v%17) (eleven x)
    change (finish 11 x + 6)%17 = _ at ht
    simp only [Nat.mul_mod (2*(x+10)+6) (3^(x+10)), h3] at ht
    omega
  · intro he
    have h3 : 3^(x+10)%17 = 15 := by
      rw [show x+10 = 16*(x/16)+22 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
          show 3^16%17 = 1 by decide, one_pow]; decide
    have ht := congrArg (fun v : ℕ => v%17) (eleven x)
    change (finish 11 x + 6)%17 = _ at ht
    simp only [Nat.mul_mod (2*(x+10)+6) (3^(x+10)), h3] at ht
    omega

/-- Tracking a translated coordinate turns an affine update into multiplication. -/
theorem shiftIter (f : ℕ → ℕ) (a b m : ℕ) (S : ℕ → Prop)
    (step : ∀ x, S x → S (f x) ∧ (f x+b)%m = (a*(x+b))%m)
    (n y : ℕ) (hy : S y) : S (f^[n] y) ∧ (f^[n] y+b)%m = (a^n*(y+b))%m := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    obtain ⟨hs, he⟩ := step _ ih.1
    rw [Function.iterate_succ_apply']
    refine ⟨hs, ?_⟩
    rw [he, Nat.pow_succ', Nat.mul_assoc, Nat.mul_mod a, ih.2, ← Nat.mul_mod]

theorem step23mod (x : ℕ) (hx : x%8 = 4) :
    finish 23 x%8 = 4 ∧ finish 23 x%17 = (2*x+6)%17 := by
  refine ⟨(res23 _).1, ?_⟩
  let y := 2*(x+22)
  have hy : y%16 = 4 := by unfold y; omega
  have h1 := step17 _ (Or.inl hy)
  have hh := shiftIter (finish 11) 13 15 17 (fun z => z%16 = 12) (by
    intro w hw
    obtain ⟨ha, _, ht⟩ := step17 w (Or.inr hw)
    have := ht hw
    exact ⟨ha, by omega⟩) (x+21) _ h1.1
  have hp : 13^(x+21)%17 = 13 := by
    rw [show x+21 = 4*(x/4+5)+1 by omega, Nat.pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod,
      show 13^4%17 = 1 by decide, one_pow]; decide
  have hu := hh.2
  rw [Nat.mul_mod (13^_), hp] at hu
  have hv := h1.2.1 hy
  rw [high p23 Nat.prime_eleven (by decide), Function.iterate_succ_apply]
  change (finish 11)^[x+21] (finish 11 y)%17 = _
  have e : y = 2*(x+22) := rfl
  omega

set_option exponentiation.threshold 1200 in
theorem start17 : finish 7 (finish 7 0)%17 = 9 ∧ finish 7 (finish 7 0)%8 = 4 := by
  have h : finish 7 0 = 1020 := by have := seven 0; omega
  have ht : finish 7 1020 = 2056 * 2^1026 - 4 := Nat.eq_sub_of_add_eq (seven 1020)
  rw [h, ht]; decide

theorem hit17 : 17 ∣ M := by
  have h0 : U%8 = 4 ∧ U%17 = 7 := by
    have ht := step23mod _ start17.2
    exact ⟨ht.1, by unfold U; rw [ht.2, Nat.add_mod, Nat.mul_mod, start17.1]⟩
  let y := 2*(U+46)
  have hy : y%8 = 4 := by have := h0.1; unfold y; omega
  have h := (shiftIter (finish 23) 2 6 17 (fun x => x%8 = 4) (by
    intro x hx
    have hh := step23mod x hx
    exact ⟨hh.1, by omega⟩) (U+46) y hy).2
  have hp : 2^(U+46)%17 = 4 := by
    have := h0.1
    rw [show U+46 = 8*(U/8+6)+2 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
      show 2^8%17 = 1 by decide, one_pow]; decide
  rw [Nat.mul_mod (2^_), hp] at h
  have hm : finish 52969 0%17 = 0 := by
    rw [first, high p47 p23 (by decide)]
    change (finish 23)^[U+46] y%17 = 0
    have e : y = 2*(U+46) := rfl
    omega
  have hd : finish 52969 0 = 12*M := by unfold M; have := firstMod; omega
  have he : 17 ∣ 12*M := hd ▸ Nat.dvd_of_mod_eq_zero hm
  exact ((show Nat.Prime 17 from Nat.prime_def_lt.mpr (by decide)).dvd_mul.mp he).resolve_left (by decide)

theorem p17 : Nat.Prime 17 := Nat.prime_def_lt.mpr (by decide)

theorem different (r : ℕ) : M ≠ refinedControl r := by
  intro h
  have ht := refinedPrimes r 17 p17 (h ▸ hit17)
  omega

theorem action17 (c : ℕ) : finish 17 c = 5*(c+16) := by
  rw [prime p17, show 17-1 = 2^4 by decide, ← pow_mul, power Nat.prime_two, two]
  omega

theorem twoWitnesses : ∃ p q : ℕ, p.Prime ∧ 17*p ∣ M ∧ p ≠ 17 ∧ q.Prime ∧ q ∣ p-1 ∧ 3 ≤ q := by
  obtain ⟨p,q,hp,hd,hq,hqp,h3⟩ := depthTwo
  have hne : p ≠ 17 := by
    intro h
    rw [h, show 17-1 = 2^4 by decide] at hqp
    have := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow hqp)
    omega
  obtain ⟨m, hm⟩ := hit17
  rw [hm] at hd ⊢
  have hpm : p ∣ m := (hp.dvd_mul.mp hd).resolve_left (fun h =>
    hne ((p17.dvd_iff_eq hp.ne_one).mp h).symm)
  exact ⟨p,q,hp,Nat.mul_dvd_mul_left _ hpm,hne,hq,hqp,h3⟩

/-! ## An adjacent pair of three-arrow bounds -/

def orbit (k : ℕ) := (finish 23)^[k] (2*(U+46))

theorem orbitEnd : finish 52969 0 = orbit (U+46) := by
  rw [first, high p47 p23 (by decide)]
  rfl

theorem orbitStep (k : ℕ) : orbit (k+1) = finish 23 (orbit k) :=
  Function.iterate_succ_apply' _ _ _

theorem highMargin (k : ℕ) : 4*(orbit k+22)+1 ≤ P (k+4) := by
  induction k with
  | zero =>
    change 4*(2*(U+46)+22)+1 ≤ P 4
    have ht := tm.monotone capB
    rw [Tstep] at ht
    let s := T (4*(finish 7 (finish 7 0)+22))
    have hs : U ≤ s := up23 _
    have h0 := U_lower
    have h8 (x : ℕ) (hx : 6 ≤ x) : 8*(x+46)+89 ≤ E x := by
      induction x, hx using Nat.le_induction with
      | base => exact (show 8*(6+46)+89 ≤ 3^6 by decide)
      | succ n h ih => unfold E at *; rw [Nat.pow_succ]; omega
    exact le_trans (by omega : 4*(2*(U+46)+22)+1 ≤ 8*(s+46)+89)
      ((h8 s (by omega)).trans (ht.trans_eq (Pstep 3).symm))
  | succ k ih =>
    rw [orbitStep, show k.succ+4 = (k+4)+1 by omega, Pstep]
    have h := tm.monotone ih
    rw [Tstep] at h
    have hs := up23 (orbit k)
    have he : 5 ≤ T (4*(orbit k+22)) := le_trans (by omega : 5 ≤ 4*(orbit k+22)) (tm.id_le _)
    exact le_trans (by omega : 4*(finish 23 (orbit k)+22)+1 ≤ 4*(T (4*(orbit k+22))+46)+1)
      ((upE _ he).trans_le h)

theorem lowMargin (k : ℕ) : 2*P (k+3)+64 ≤ orbit k := by
  induction k with
  | zero =>
    rw [show (0:ℕ)+3 = 3 by rfl, orbit, Function.iterate_zero_apply]
    have := U_lower
    omega
  | succ k ih =>
    rw [orbitStep, show k.succ+3 = (k+3)+1 by omega, Pstep]
    have hs := tm.monotone (by omega : P (k+3)+32+1 ≤ orbit k+22)
    rw [Tstep] at hs
    have ha := grows tm (P (k+3)) 32
    have he := doubleExp (T (P (k+3)+32))
    exact le_trans (by omega : 2*T (P (k+3))+64 ≤ E (T (P (k+3)+32))) (hs.trans (h23 _))

def longHorizon := P (U+48)

theorem tightReserve : T (2*longHorizon+86) ≤ finish 52969 0 := by
  rw [orbitEnd, show U+46 = (U+45)+1 by omega, orbitStep]
  have hl : 2*longHorizon+64 ≤ orbit (U+45) := lowMargin (U+45)
  exact (tm.monotone (by omega : 2*longHorizon+86 ≤ orbit (U+45)+22)).trans (h23 _)

theorem beyond (k : ℕ) (hk : k ≤ longHorizon+85) : P (U+49) < after 52969 k := by
  have lo := tm (Nat.lt_succ_self longHorizon)
  have he : P (U+49) = T longHorizon := Pstep (U+48)
  exact (he.trans_lt lo).trans_le (survive 52969 k _
    ((tm.monotone (by omega : longHorizon+1+k ≤ 2*longHorizon+86)).trans tightReserve))

theorem adjacent : P (U+49) < finish 52969 0 ∧ finish 52969 0 < P (U+50) := by
  refine ⟨beyond 0 (by omega), ?_⟩
  rw [orbitEnd]
  have hl : 4*(orbit (U+46)+22)+1 ≤ P (U+50) := highMargin (U+46)
  omega

theorem improved : P (U+49) < F 52969 := beyond 63 (by omega)

theorem finalTower : T (2*longHorizon+23) ≤ F 52969 := by
  exact survive 52969 63 _ tightReserve

/-! ## A uniform ceiling for inputs with short prime dependencies -/

/-- A positive input has a prime chain of at least k edges. For example,
47,23,11,5,2 is a four-edge chain. Zero is outside the input domain. -/
def Tall : ℕ → ℕ → Prop
  | 0, n => 1 < n
  | k+1, n => ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Tall k (p-1)

/-- A k uses k+1 arrows. -/
def A (k : ℕ) := hyperoperation (k+3) 3

theorem aMono (k : ℕ) : StrictMono (A k) := hyperMono k

theorem aStep (k x : ℕ) : A (k+1) (x+1) = A k (A (k+1) x) :=
  hyperoperation_recursion (k+3) 3 x

theorem aSelf (k x : ℕ) : x < A k x := by
  have h := grows (aMono k) 0 x
  have h0 : A k 0 = 1 := hyperoperation_ge_three_eq_one k _
  rw [h0,Nat.zero_add,Nat.add_comm] at h
  exact h

theorem aHigher (k x : ℕ) : A k x ≤ A (k+1) x := by
  cases x with
  | zero => exact le_of_eq ((hyperoperation_ge_three_eq_one k _).trans
      (hyperoperation_ge_three_eq_one (k+1) _).symm)
  | succ n => rw [aStep]; exact (aMono k).monotone (aSelf _ _)

theorem aLevel {k j : ℕ} (h : k ≤ j) (x : ℕ) : A k x ≤ A j x := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (aHigher j x)

theorem aExp (k x : ℕ) : E x ≤ A k x :=
  (hyperoperation_three 3 x).symm.le.trans (aLevel (Nat.zero_le k) x)

theorem aTwice (k x : ℕ) : x+x < A k x := (doubleExp x).trans_le (aExp k x)

theorem squareRoom (x : ℕ) (h : 5 ≤ x) : x*x + x + 5 ≤ E x := by
  induction x, h using Nat.le_induction with
  | base => exact (show 5*5+5+5 ≤ 3^5 by decide)
  | succ x h ih =>
    unfold E at *
    rw [Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

theorem childRoom (k p t y : ℕ) (hp : p ≤ y) (ht : t ≤ y) (hy : 5 ≤ y) :
    t + 6*p^t + 5 ≤ A k (A k y) := by
  have h0 : p^t ≤ 3^(y*y) := by
    rw [Nat.pow_mul]
    exact (Nat.pow_le_pow_left (hp.trans (Nat.lt_pow_self (by decide : 1 < 3)).le) _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) ht)
  have h1 : y+5 ≤ 3^(y*y) := by
    have hx : 5*y ≤ y*y := Nat.mul_le_mul_right _ hy
    have he := Nat.lt_pow_self (n:=y*y) (by decide : 1 < 3)
    omega
  calc
    _ ≤ 3^(y*y)*3^2 := by rw [show 3^2 = 9 by decide]; omega
    _ = 3^(y*y+2) := (Nat.pow_add _ _ _).symm
    _ ≤ E (A k y) := exp_m.monotone ((show y*y+2 ≤ y*y+y+5 by omega).trans
        ((squareRoom y hy).trans (aExp k y)))
    _ ≤ _ := aExp _ _

theorem boundPower (k n : ℕ) (hn : 0 < n) (e : ℕ)
    (h : ¬ Tall k n) : ¬ Tall k (n^e) := by
  cases k with
  | zero =>
    change ¬ 1 < n at h
    rw [show n = 1 by omega, one_pow]
    exact fun h => (by exact Nat.lt_irrefl 1 : ¬ 1 < 1) h
  | succ k =>
    rintro ⟨p,hp,hd,ht⟩
    exact h ⟨p,hp,hp.dvd_of_dvd_pow hd,ht⟩

theorem shallowDiv (k n d : ℕ) (hd : d ∣ n) (hn : 0 < n)
    (h : ¬ Tall k n) : ¬ Tall k d := by
  cases k with
  | zero => exact fun e => h (lt_of_lt_of_le (show 1 < d from e) (Nat.le_of_dvd hn hd))
  | succ k =>
    rintro ⟨p,hp,hp',ht⟩
    exact h ⟨p,hp,dvd_trans hp' hd,ht⟩

/-! ## Starting the upper estimate two levels lower -/

theorem binaryOnly (n : ℕ) (hn : 0 < n) (hs : ¬ Tall 1 n) : ∃ e : ℕ, n = 2^e := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hd := Nat.minFac_dvd n
      have hu : ¬ 1 < n.minFac-1 := fun h => hs ⟨_,hp,hd,h⟩
      have ht := hp.two_le
      rw [show n.minFac = 2 by omega] at hd
      obtain ⟨e,h⟩ := ih (n/2) (Nat.div_lt_self hn (by decide)) (by omega)
        (shallowDiv _ _ _ (Nat.div_dvd_of_dvd hd) hn hs)
      exact ⟨e+1, by rw [Nat.pow_succ', ← h, Nat.mul_div_cancel' hd]⟩
    · exact ⟨0,by rw [pow_zero]; omega⟩

theorem linearPrime {p : ℕ} (hp : p.Prime) (hs : ¬ Tall 1 (p-1)) (c : ℕ) :
    finish p c ≤ p*(c+(p-1)) := by
  obtain ⟨e,h⟩ := binaryOnly _ (Nat.sub_pos_of_lt hp.one_lt) hs
  have hle := Nat.lt_pow_self (n:=e) (by decide : 1 < 2)
  rw [prime hp, h, ← pow_mul, power Nat.prime_two, two, ← one_add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem linearBlocks (n c : ℕ) (hn : 0 < n) (hs : ¬ Tall 2 n) :
    finish n c ≤ n*(c+n) := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases he : 1 < n
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
      have hd : p ∣ n := Nat.minFac_dvd n
      have hpn : p ≤ n := Nat.le_of_dvd hn hd
      have hq := Nat.div_pos hpn hp.pos
      have ht := linearPrime hp (fun t => hs ⟨p,hp,hd,t⟩) c
      have hf : n/p ≤ p*(n-(p-1)) := by
        have hl : n/p + (p-1) ≤ n := by
          have h := Nat.mul_le_mul_right (n/p-1) hp.one_lt.le
          rw [Nat.one_mul, Nat.mul_sub, Nat.mul_div_cancel' hd, Nat.mul_one] at h
          have hu : n/p ≤ n-p+1 := Nat.sub_le_iff_le_add.mp h
          have hz := hp.two_le
          omega
        exact (by omega : n/p ≤ n-(p-1)).trans (Nat.le_mul_of_pos_left _ hp.pos)
      rw [consume he]
      refine (ih (n/p) (Nat.div_lt_self hn hp.one_lt) _ hq
        (shallowDiv _ _ _ (Nat.div_dvd_of_dvd hd) hn hs)).trans ?_
      have hh := Nat.add_le_add ht hf
      rw [← Nat.mul_add, Nat.add_assoc, Nat.add_sub_of_le (by omega : p-1 ≤ n)] at hh
      exact (Nat.mul_le_mul_left (n/p) hh).trans_eq (by rw [← Nat.mul_assoc,Nat.div_mul_cancel hd])
    · rw [finish, dite_eq_right he, show n = 1 by omega,Nat.one_mul]; omega

theorem blockCap (k : ℕ) (ih : ∀ n c : ℕ, 0 < n → ¬ Tall (k+2) n →
    finish n c ≤ A k (c+6*n+5)) (b d x : ℕ) (hb : 0 < b) (hs : ¬ Tall (k+3) b)
    (hx : b+5 ≤ x) (hd : d ≤ A (k+1) x) : finish b d ≤ A (k+1) (x+5*b) := by
  revert d x hb hs
  induction b using Nat.strong_induction_on with
  | ind b recB =>
    intro d x hb hb' hx hd
    by_cases he : 1 < b
    · let p := b.minFac
      let t := d+(p-1)
      have hp : p.Prime := Nat.minFac_prime (by omega : b ≠ 1)
      have dv : p ∣ b := Nat.minFac_dvd b
      have hr := Nat.sub_pos_of_lt hp.one_lt
      have hq := Nat.div_pos (Nat.le_of_dvd hb dv) hp.pos
      have hlt := Nat.div_lt_self hb hp.one_lt
      have hu : ¬ Tall (k+2) (p-1) := fun e => hb' ⟨p,hp,dv,e⟩
      have hw := ih ((p-1)^t) t (Nat.pow_pos hr) (boundPower (k+2) _ hr _ hu)
      have hy := aSelf (k+1) x
      have h1 := aTwice k (A (k+1) x)
      rw [← aStep] at h1
      have hp1 : p ≤ b := Nat.le_of_dvd hb dv
      have ht : t ≤ A (k+1) (x+1) := by unfold t; omega
      have h2 := childRoom k (p-1) t (A (k+1) (x+1)) (by omega) ht (by omega)
      rw [← aStep, ← aStep] at h2
      have h3 := hw.trans ((aMono k).monotone h2)
      rw [← aStep] at h3
      have hz : finish p d ≤ A (k+1) (x+4) := by rw [prime hp]; exact h3
      rw [consume he]
      have hv := recB (b/p) hlt (finish p d) (x+4) hq
        (shallowDiv _ _ _ (Nat.div_dvd_of_dvd dv) hb hb') (by omega) hz
      exact hv.trans ((aMono _).monotone (by omega))
    · rw [finish, dite_eq_right he]
      exact hd.trans ((aMono _).monotone (by omega))


theorem sharpBound (k n c : ℕ) (hn : 0 < n) (h : ¬ Tall (k+2) n) :
    finish n c ≤ A k (c+6*n+5) := by
  induction k generalizing n c with
  | zero =>
    have hy := squareRoom (c+6*n+5) (by omega)
    have hh := Nat.mul_le_mul (show n ≤ c+6*n+5 by omega) (show c+n ≤ c+6*n+5 by omega)
    exact (linearBlocks n c hn h).trans ((hh.trans (by omega : _ ≤ E (c+6*n+5))).trans (aExp _ _))
  | succ k ih =>
    rw [show c+6*n+5 = c+n+5+5*n by omega]
    exact blockCap k ih n c (c+n+5) hn h (by omega) ((by omega : c ≤ c+n+5).trans (aSelf _ _).le)

theorem tallPred (k n : ℕ) (hn : 0 < n) (h : Tall (k+1) n) : Tall k n := by
  induction k generalizing n with
  | zero =>
    obtain ⟨p,hp,hd,_⟩ := h
    exact hp.one_lt.trans_le (Nat.le_of_dvd hn hd)
  | succ k ih =>
    obtain ⟨p,hp,hd,ht⟩ := h
    exact ⟨p,hp,hd,ih _ (Nat.sub_pos_of_lt hp.one_lt) ht⟩

theorem shallowBound (k n c : ℕ) (hn : 0 < n) (h : ¬ Tall k n) :
    finish n c ≤ A k (c+6*n+5) :=
  sharpBound k n c hn (fun t => h (tallPred k n hn (tallPred (k+1) n hn t)))

/-! ## Composing the ceiling across the exchanges -/

theorem aSmall : 130 < A 1 3 := by
  rw [show A 1 3 = T 3 from h4 3]
  exact (show 130 < 3^27 by decide)

theorem aQuant (k y : ℕ) (h : 5 ≤ y) : 6*y+6 ≤ A k y := by
  apply le_trans _ (aExp k _)
  induction y, h using Nat.le_induction with
  | base => exact (show 6 * 5 + 6 ≤ 3^5 by decide)
  | succ y h ih => unfold E at *; rw [Nat.pow_succ]; omega

theorem afterNext (a j : ℕ) : after a (j+1) = finish (after a j) 1 :=
  Function.iterate_succ_apply' _ _ _

theorem afterPos (j : ℕ) : 0 < after 52969 j := by
  induction j with
  | zero =>
    change 0 < finish 52969 0
    have := feedback1440
    omega
  | succ j ih => rw [afterNext]; exact noDecrease _ _ ih

theorem startSpace : P (P 4) < A 4 3 := by
  have e : 4 < P 3 := by
    rw [threeP]
    exact lt_of_lt_of_le (by exact (show 4 < 3^27 by decide) : 4 < T 3) (tm.id_le _)
  have e2 : P 4 < graham 1 := by rw [g1]; exact pm e
  have e3 := lt_trans e (lt_trans (pm (by decide : 3 < 4)) e2)
  have h4' : hyperoperation 6 3 4 = P (graham 1) := by
    rw [hyperoperation_recursion 5 3 3, h5]; rfl
  have h5' : A 4 3 = hyperoperation 6 3 (graham 1) := by
    rw [aStep 3 2, show A (3+1) 2 = A 3 3 from hyperTwo 3]; rfl
  exact (pm e2).trans (h4'.symm.trans_lt ((hyperMono 3 e3).trans_eq h5'.symm))

theorem startCap {k : ℕ} (hk : 4 ≤ k) : finish 52969 0 < A k 3 :=
  (upper.trans startSpace).trans_le (aLevel hk _)

theorem carryCap {k : ℕ} (hk : 4 ≤ k) (r : ℕ)
    (h : ∀ j < r, ¬ Tall k (after 52969 j)) : after 52969 r ≤ A (k+1) (2+2*r) := by
  induction r with
  | zero => exact (startCap hk).le.trans_eq (hyperTwo k).symm
  | succ r ih =>
    let y := A (k+1) (2+2*r)
    have hy : after 52969 r ≤ y := ih (fun j hj => h j (by omega))
    have hh : 5 ≤ y := by
      have hs : A k 3 ≤ y := (hyperTwo k).symm.le.trans
        ((aMono (k+1)).monotone (Nat.le_add_right 2 (2*r)))
      exact (le_trans (by decide : 5 ≤ 130) aSmall.le).trans ((aLevel (by omega : 1 ≤ k) _).trans hs)
    rw [afterNext, show 2+2*r.succ = 2+2*r+1+1 by omega, aStep, aStep]
    exact (shallowBound _ _ _ (afterPos _) (h r (by omega))).trans ((aMono k).monotone
      ((by omega : 1+6*after 52969 r+5 ≤ 6*y+6).trans (aQuant k y hh)))

theorem universalCap {k r : ℕ} (hk : 4 ≤ k) (hr : r ≤ 63)
    (h : ∀ j < r, ¬ Tall k (after 52969 j)) : after 52969 r < A (k+2) 3 := by
  have hg := aSmall.trans_le (aLevel (by omega : 1 ≤ k+1) _)
  have hh : 2+2*r < A (k+2) 2 := by
    rw [show A (k+2) 2 = A (k+1) 3 from hyperTwo (k+1)]
    exact lt_trans (by omega : 2+2*r < 130) hg
  exact (carryCap hk r h).trans_lt (((aMono _ ) hh).trans_eq (aStep (k+1) 2).symm)

/-- Indexing convention: G₀ is the initial arrow count 4. -/
theorem grahamNext (r : ℕ) : graham (r+1) = hyperoperation (graham r+2) 3 3 :=
  Function.iterate_succ_apply' _ _ _

theorem grahamLarge (r : ℕ) : 4 ≤ graham r ∧ 130 < graham (r+1) := by
  induction r with
  | zero => exact ⟨le_rfl, aSmall.trans_le (aLevel (by decide : 1 ≤ 3) _)⟩
  | succ r ih =>
    have hr := ih.2
    refine ⟨by omega, ?_⟩
    rw [grahamNext (r+1), show graham (r+1)+2 = (graham (r+1)-1)+3 by omega]
    exact aSmall.trans_le (aLevel (by omega : 1 ≤ graham (r+1)-1) _)

theorem necessary (r m : ℕ) (hr : r ≤ 63) (h : graham (m+2) ≤ after 52969 r) :
    ∃ j < r, Tall (graham (m+1)-3) (after 52969 j) := by
  have hG := (grahamLarge m).2
  by_contra hnone
  have u := universalCap (by omega : 4 ≤ graham (m+1)-3) hr (fun j hj e => hnone ⟨j,hj,e⟩)
  have e : A (graham (m+1)-3+2) 3 = graham (m+2) := by
    rw [grahamNext (m+1), A, show graham (m+1)-3+2+3 = graham (m+1)+2 by omega]
  exact not_lt_of_ge h (u.trans_eq e)

theorem necessary64 (h : graham 64 ≤ F 52969) :
    ∃ j < 63, Tall (graham 63-3) (after 52969 j) := necessary 63 62 le_rfl h

theorem necessary2 (h : graham 2 ≤ after 52969 1) :
    Tall (graham 1-3) (finish 52969 0) := by
  obtain ⟨j,hj,t⟩ := necessary 1 0 (by decide) h
  rw [show j = 0 by omega] at t
  exact t

/-! ## Lower bounds along a witnessed chain -/

/-- A chosen block of copies can be retained for a lower estimate even when
other primes are processed first. The comparison only needs one-step bounds. -/
theorem copies {p : ℕ} (hp : p.Prime) (L : ℕ → ℕ)
    (hL : ∀ i c, L i ≤ c → L (i+1) ≤ finish p c)
    (n t c : ℕ) (hn : 0 < n) (hd : p^t ∣ n) (hc : L 0 ≤ c) : L t ≤ finish n c := by
  suffices gen : ∀ a j k x : ℕ, 0 < a → p^k ∣ a → L j ≤ x → L (j+k) ≤ finish a x by
    simpa only [Nat.zero_add] using gen n 0 t c hn hd hc
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro j k x ha he hx
    cases k with
    | zero => exact hx.trans (noDecrease _ _ ha)
    | succ k =>
      have ht := Nat.one_lt_pow (by omega : k+1 ≠ 0) hp.one_lt
      have ha1 := ht.trans_le (Nat.le_of_dvd ha he)
      have hm := Nat.minFac_prime (show a ≠ 1 by omega)
      have dv := Nat.minFac_dvd a
      have hq := Nat.div_pos (Nat.le_of_dvd ha dv) hm.pos
      have dr := Nat.div_lt_self ha hm.one_lt
      rw [consume ha1]
      by_cases eq : a.minFac = p
      · have hh : p^k ∣ a/a.minFac := by
          apply Nat.dvd_of_mul_dvd_mul_left hm.pos
          rw [Nat.mul_div_cancel' dv, eq, ← Nat.pow_succ']
          exact he
        have h' : L (j+1) ≤ finish a.minFac x := by rw [eq]; exact hL j x hx
        rw [show j+k.succ = j+1+k by omega]
        exact ih _ dr _ _ _ hq hh h'
      · have hcp : p.Coprime a.minFac := hp.coprime_iff_not_dvd.mpr
          (fun h => eq ((hm.dvd_iff_eq hp.ne_one).mp h))
        have hh : p^(k+1) ∣ a/a.minFac := (hcp.pow_left _).dvd_of_dvd_mul_left
          (by rw [Nat.mul_div_cancel' dv]; exact he)
        exact ih _ dr _ _ _ hq hh (hx.trans (noDecrease _ _ hm.pos))

theorem chainPrime {p : ℕ} (hp : p.Prime) (k : ℕ) (ht : Tall (k+1) (p-1))
    (x c : ℕ) (hc : 2*x ≤ c) : 2*A k (x+1) ≤ finish p c := by
  induction k generalizing p x c with
  | zero =>
    obtain ⟨q,hq,hd,hu⟩ := ht
    change 1 < q-1 at hu
    have ho : q%2 = 1 := by have := hq.eq_two_or_odd; omega
    have hq3 : 3 ≤ q := by omega
    have h2 := hp.two_le
    have hv := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    let t := c+(p-1)
    have h3 : 2*(x+1)+1 ≤ t := by unfold t; omega
    rw [prime hp]
    have hh := copies hq (fun i => 2^i) (by
      intro i z hz
      rw [Nat.pow_succ]
      exact (by omega : 2^i*2 ≤ 2*(z+(q-1))).trans (oddPrimeDouble hq ho z))
      ((p-1)^t) t t (Nat.pow_pos (by omega)) (pow_dvd_pow_of_dvd hd _) (by rw [pow_zero]; omega)
    rw [A, hyperoperation_three]
    calc
      _ ≤ 2* (2^2)^(x+1) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
      _ = 2^(2*(x+1)+1) := by rw [← pow_mul, Nat.pow_succ']
      _ ≤ 2^t := Nat.pow_le_pow_right (by decide) h3
      _ ≤ _ := hh
  | succ k ih =>
    obtain ⟨q,hq,hd,hu⟩ := ht
    let t := c+(p-1)
    have h2 := hp.two_le
    have htq := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    have hq2 := hq.two_le
    have ht0 : x+1 ≤ t ∧ 2 ≤ t := by unfold t; omega
    rw [prime hp]
    have hh := copies hq (fun i => 2*A (k+1) i) (by
      intro i z hz
      rw [aStep]
      exact Nat.mul_le_mul_left 2 ((aMono k).monotone (Nat.le_succ _)) |>.trans (ih hq hu _ z hz))
      ((p-1)^t) t t (Nat.pow_pos (by omega)) (pow_dvd_pow_of_dvd hd _) (by
        rw [A, hyperoperation_ge_three_eq_one]; omega)
    exact (Nat.mul_le_mul_left _ ((aMono _).monotone ht0.1)).trans hh

theorem tallSize {n k : ℕ} (hn : 0 < n) (h : Tall k n) : k+2 ≤ n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    obtain ⟨p,hp,hd,hu⟩ := h
    have hq := ih (Nat.sub_pos_of_lt hp.one_lt) hu
    have hr := Nat.le_of_dvd hn hd
    omega

theorem tallRise {n k : ℕ} (hn : 0 < n) (h : Tall (k+3) n) (c : ℕ) :
    A (k+1) (k+4) ≤ finish n c := by
  obtain ⟨p,hp,hd,hu⟩ := h
  have hsize := tallSize (Nat.sub_pos_of_lt hp.one_lt) hu
  have ht : ∀ d : ℕ, A (k+1) (k+4) ≤ finish p d := by
    intro d
    obtain ⟨q,hq,hqp,hqq⟩ := hu
    let t := d+(p-1)
    have ht0 : k+4 ≤ t := by unfold t; omega
    rw [prime hp]
    have hh := copies hq (fun i => 2*A (k+1) i) (by
      intro i z hz
      rw [aStep]
      exact Nat.mul_le_mul_left 2 ((aMono k).monotone (Nat.le_succ _)) |>.trans
        (chainPrime hq k hqq _ z hz))
      ((p-1)^t) t t (Nat.pow_pos (by omega)) (pow_dvd_pow_of_dvd hqp _) (by
        rw [A, hyperoperation_ge_three_eq_one]; omega)
    exact ((aMono _).monotone ht0).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hh)
  exact copies hp (fun i => if i = 0 then 0 else A (k+1) (k+4)) (by
    intro i z _
    simpa only [Nat.succ_ne_zero, ite_false] using ht z)
    n 1 c hn (by rw [pow_one]; exact hd) (Nat.zero_le _)

theorem keepTower (n d j : ℕ) (h : T (n+d) ≤ after 52969 j) :
    T n ≤ after 52969 (j+d) := by
  induction d generalizing n with
  | zero => exact h
  | succ d ih =>
    rw [show n+d.succ = n+1+d by omega] at h
    have hh := ih (n+1) h
    rw [Tstep] at hh
    rw [← Nat.add_assoc, afterNext]
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (hh.trans
      ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 1)).trans (logBound _ _)))

theorem sufficient (m r j : ℕ) (hj : j < r) (hr : r ≤ 63)
    (h : Tall (graham (m+1)+1) (after 52969 j)) : graham (m+2) < after 52969 r := by
  let k := graham (m+1)-2
  have hh := (grahamLarge m).2
  have hk : 128 ≤ k := by unfold k; omega
  have hg : graham (m+2) = A (k+1) 3 := by
    rw [grahamNext (m+1), A, show k+1+3 = graham (m+1)+2 by unfold k; omega]
  rw [show graham (m+1)+1 = k+3 by unfold k; omega] at h
  have ht := tallRise (afterPos _) h 1
  have hb : T (graham (m+2)+64) ≤ after 52969 (j+1) := by
    rw [afterNext]
    have h4 : graham (m+2)+64 ≤ A (k+1) 4 := by
      have hc : 130 < graham (m+2) := (grahamLarge (m+1)).2
      have hx := aTwice k (graham (m+2))
      rw [show A (k+1) 4 = A k (graham (m+2)) by rw [hg]; exact aStep k 3]
      omega
    calc
      _ ≤ T (A (k+1) 4) := tm.monotone h4
      _ ≤ A k (A (k+1) 4) := (show A 1 (A (k+1) 4) = T (A (k+1) 4) from Googology.PFR.h4 _).symm.le.trans (aLevel (by omega : 1 ≤ k) _)
      _ = A (k+1) 5 := (aStep k 4).symm
      _ ≤ A (k+1) (k+4) := (aMono _).monotone (by omega)
      _ ≤ _ := ht
  have he : graham (m+2) < T (graham (m+2)) := (Nat.lt_pow_self (by decide : 1 < 3)).trans_le (te _)
  have hu := keepTower (graham (m+2)) (r-(j+1)) (j+1)
    ((tm.monotone (by omega : graham (m+2)+(r-(j+1)) ≤ graham (m+2)+64)).trans hb)
  rw [show j+1+(r-(j+1)) = r by omega] at hu
  exact he.trans_le hu

theorem sufficient64 (h : ∃ j < 63, Tall (graham 63+1) (after 52969 j)) : Question := by
  obtain ⟨j,hj,he⟩ := h
  exact sufficient 62 63 j hj le_rfl he

/-! ## A missed Graham milestone cannot be recovered -/

/-- Before the last edge, the next prime on the chain is odd and divides
the even predecessor p - 1, so it is at most half that predecessor. -/
theorem tallMass {k n : ℕ} (hn : 0 < n) (ht : Tall k n) : 2^k+1 ≤ n := by
  induction k generalizing n with
  | zero => exact ht
  | succ k ih =>
    obtain ⟨p,hp,hd,hh⟩ := ht
    have hpn := Nat.le_of_dvd hn hd
    have hp1 := Nat.sub_pos_of_lt hp.one_lt
    cases k with
    | zero =>
      change 1 < p-1 at hh
      omega
    | succ k =>
      obtain ⟨q,hq,hqp,hqq⟩ := hh
      have hlow := ih hq.pos (show Tall (k+1) q from ⟨q,hq,Nat.dvd_refl _,hqq⟩)
      have hu := Nat.le_of_dvd hp1 hqp
      have hnq : p-1 ≠ q := by
        have ho := hp.eq_two_or_odd
        have hoq := hq.eq_two_or_odd
        have hq3 : 3 ≤ q := by have := tallSize (Nat.sub_pos_of_lt hq.one_lt) hqq; omega
        omega
      obtain ⟨z,hz⟩ := hqp
      have hz2 : 2 ≤ z := by
        by_contra h
        have hs : z = 0 ∨ z = 1 := by omega
        rcases hs with h|h
        · rw [h, Nat.mul_zero] at hz; omega
        · rw [h, Nat.mul_one] at hz; omega
      have he := Nat.mul_le_mul_left q hz2
      rw [Nat.pow_succ]
      omega

theorem gapPow (k : ℕ) (hk : 6 ≤ k) : 6*(k+3)+6 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [Nat.pow_succ]; omega

theorem missing {r n : ℕ} (hn : 0 < n) (hu : n ≤ graham (r+1)) :
    finish n 1 < graham (r+2) := by
  let k := graham (r+1)-3
  have hG := (grahamLarge r).2
  have hk : 6 ≤ k := by unfold k; omega
  have he : k+3 = graham (r+1) := by unfold k; omega
  have hg := gapPow k hk
  have short : ¬ Tall k n := fun t => by have := tallMass hn t; omega
  have hb : 1+6*n+5 < A k 3 := by
    have h3 : 6*(k+3)+6 < A k 3 := by
      have h4 := grows hyperLevel 0 (k-1)
      change A 0 3 + (k-1) ≤ A (0+(k-1)) 3 at h4
      rw [Nat.zero_add, show A 0 3 = 27 from hyperoperation_three 3 3] at h4
      have hh : A k 3 = A (k-1) (A (k-1) 3) := by
        conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
        rw [aStep, show A (k-1+1) 2 = A (k-1) 3 from hyperTwo (k-1)]
      rw [hh]
      exact hg.trans_le ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
        ((exp_m.monotone (by omega : k ≤ A (k-1) 3)).trans (aExp _ _)))
    omega
  have eq : graham (r+2) = A (k+2) 3 := by
    rw [grahamNext (r+1), A, show k+2+3 = graham (r+1)+2 by omega]
  have htop : A k (A k 3) = A (k+1) 3 := by
    rw [show A (k+1) 3 = A k (A (k+1) 2) from aStep k 2,
      show A (k+1) 2 = A k 3 from hyperTwo k]
  rw [eq]
  exact (shallowBound k n 1 hn short).trans_lt
    (((aMono k hb).trans_eq htop).trans_le (aHigher (k+1) 3))

theorem cannotCatch {i r : ℕ} (hi : i ≤ r) (h : after 52969 i ≤ graham (i+1)) :
    after 52969 r ≤ graham (r+1) := by
  induction r, hi using Nat.le_induction with
  | base => exact h
  | succ r _ ih =>
    rw [afterNext]
    exact (missing (afterPos _) ih).le

theorem allMilestones (win : Question) (j : ℕ) (hj : j ≤ 63) :
    graham (j+1) < after 52969 j := by
  by_contra h
  exact not_le_of_gt win (cannotCatch hj (le_of_not_gt h))

theorem winIff : Question ↔ ∀ j ≤ 63, graham (j+1) < after 52969 j :=
  ⟨allMilestones, fun h => h 63 le_rfl⟩

theorem prefixPressure (win : Question) (i : ℕ) (hi : i < 63) :
    ∃ j ≤ i, Tall (graham (i+1)-3) (after 52969 j) := by
  obtain ⟨j,hj,t⟩ := necessary (i+1) i hi (allMilestones win (i+1) hi).le
  exact ⟨j,by omega,t⟩

theorem firstBarrier (win : Question) : Tall (graham 1-3) (finish 52969 0) :=
  necessary2 (allMilestones win 1 (by decide)).le

theorem oneChainEnough (h : Tall (graham 1+1) (finish 52969 0)) :
    graham 2 < after 52969 1 := sufficient 0 1 0 (by decide) (by decide) h

/-! ## Localizing the necessary chain to an individual round -/

theorem upperPath (j : ℕ) : after 52969 j < graham (j+2) := by
  induction j with
  | zero => exact upper.trans room
  | succ j ih => rw [afterNext]; exact missing (r:=j+1) (afterPos _) ih.le

theorem grahamMono : StrictMono graham := by
  apply strictMono_nat_of_lt_succ
  intro r
  have hg := (grahamLarge r).1
  have hv := grows hyperLevel 0 (graham r - 1)
  change A 0 3 + (graham r-1) ≤ A (0+(graham r-1)) 3 at hv
  rw [Nat.zero_add, show A 0 3 = 27 from hyperoperation_three 3 3] at hv
  rw [grahamNext r, show graham r + 2 = graham r-1+3 by omega]
  change graham r < A (graham r-1) 3
  omega

theorem deepCap (i : ℕ) (hi : i ≤ 63) : after 52969 i < A (graham (i+1)-5) 3 := by
  let k := graham (i+1)-7
  have hG := (grahamLarge i).2
  have hk : 6 ≤ k := by unfold k; omega
  rw [show graham (i+1)-5 = k+2 by unfold k; omega]
  apply universalCap (by omega) hi
  intro j hj t
  have a := (upperPath j).trans_le (grahamMono.monotone (by omega : j+2 ≤ i+1))
  have b := tallMass (afterPos j) t
  have c := gapPow k hk
  unfold k at *
  omega

theorem localCap (i : ℕ) (hi : i ≤ 63) : after 52969 i < A (graham (i+1)-3) 3 :=
  (deepCap i hi).trans_le (aLevel (by omega) _)

theorem localShort (i : ℕ) (hi : i < 63) (hs : ¬ Tall (graham (i+1)) (after 52969 i)) :
    after 52969 (i+1) < graham (i+2) := by
  let k := graham (i+1)-2
  have hg := (grahamLarge i).2
  have hk : 4 ≤ k := by unfold k; omega
  have he : k+2 = graham (i+1) := by unfold k; omega
  rw [← he] at hs
  have ht := localCap i (by omega)
  have hl : 5 ≤ A (graham (i+1)-3) 3 :=
    (le_trans (by decide : 5 ≤ 130) aSmall.le).trans (aLevel (by omega) _)
  have hb : 1+6*after 52969 i+5 < A k 3 := by
    have ht' := aQuant (graham (i+1)-3) _ hl
    rw [show k = graham (i+1)-3+1 by omega, aStep, show A (graham (i+1)-3+1) 2 = A (graham (i+1)-3) 3 from hyperTwo _]
    omega
  have eq : graham (i+2) = A (k+1) 3 := by
    rw [grahamNext (i+1), A, show k+1+3 = graham (i+1)+2 by omega]
  rw [afterNext, eq, aStep, show A (k+1) 2 = A k 3 from hyperTwo k]
  exact (sharpBound k _ _ (afterPos _) hs).trans_lt (aMono k hb)

theorem allChains (win : Question) (i : ℕ) (hi : i < 63) :
    Tall (graham (i+1)) (after 52969 i) := by
  by_contra h
  exact not_lt_of_ge (allMilestones win (i+1) hi).le (localShort i hi h)

theorem chainMass (win : Question) (i : ℕ) (hi : i < 63) :
    2^graham (i+1)+1 ≤ after 52969 i := tallMass (afterPos i) (allChains win i hi)

theorem lastThreshold :
    (Question → Tall (graham 63) (after 52969 62)) ∧
    (Tall (graham 63+1) (after 52969 62) → Question) :=
  ⟨fun h => allChains h 62 (by decide), sufficient 62 63 62 (by decide) le_rfl⟩

/-! ## Multiplicity at the critical height -/

/-- Two occurrences are counted with multiplicity; they can be equal. -/
def Twin (d n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q ∣ n ∧
  Tall (d-1) (p-1) ∧ Tall (d-1) (q-1)

theorem warmRise (k n c : ℕ) (hn : 0 < n) (ht : Tall (k+2) n)
    (hc : 2*A k 3 ≤ c) : 2*A (k+1) 3 < finish n c := by
  obtain ⟨p,hp,hd,hu⟩ := ht
  apply lt_of_lt_of_le (Nat.lt_succ_self _)
  refine copies hp (fun i => if i = 0 then 2*A k 3 else 2*A (k+1) 3 + 1) ?_
    n 1 c hn (by rw [pow_one]; exact hd) hc
  intro i x hx
  cases i with
  | zero =>
    have h := chainPrime hp k hu _ x hx
    simp only [Nat.succ_ne_zero, ite_false]
    rw [show A (k+1) 3 = A k (A (k+1) 2) from aStep k 2,
      show A (k+1) 2 = A k 3 from hyperTwo k]
    have hlt : A k (A k 3) < A k (A k 3 + 1) := aMono k (Nat.lt_succ_self _)
    omega
  | succ i =>
    simp only [Nat.succ_ne_zero, ite_false] at hx ⊢
    exact hx.trans (noDecrease _ _ hp.pos)

theorem twinRise (k n c : ℕ) (hn : 0 < n) (ht : Twin (k+3) n) :
    2*A (k+2) 3 < finish n c := by
  have step (p a z : ℕ) (hp : p.Prime) (hd : p ∣ a) (ha : 0 < a)
      (hh : Tall (k+2) (p-1)) (hz : 2*A (k+1) 3 ≤ z) : 2*A (k+2) 3 < finish a z := by
    exact warmRise (k+1) a z ha ⟨p,hp,hd,hh⟩ hz
  have first (p : ℕ) (hp : p.Prime) (hh : Tall (k+2) (p-1)) (z : ℕ) :
      2*A (k+1) 3 ≤ finish p z := by
    have h := tallRise hp.pos (k:=k) (show Tall (k+3) p from ⟨p,hp,dvd_refl _,hh⟩) z
    have h4 := aTwice k (A (k+1) 3)
    rw [← aStep, show (3:ℕ)+1 = 4 by rfl] at h4
    exact (by omega : 2*A (k+1) 3 ≤ A (k+1) 4).trans (((aMono _).monotone (by omega)).trans h)
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    obtain ⟨p,q,hp,hq,hd,htp,htq⟩ := ht
    have he := hp.one_lt.trans_le (Nat.le_of_dvd hn (dvd_trans (dvd_mul_right p q) hd))
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have dv := Nat.minFac_dvd n
    have ha := Nat.div_pos (Nat.le_of_dvd hn dv) hm.pos
    rw [consume he]
    by_cases h : n.minFac ∣ p*q
    · rcases hm.dvd_mul.mp h with l|r
      · have eq := (hp.dvd_iff_eq hm.ne_one).mp l
        refine step q _ _ hq ?_ ha htq (by rw [← eq]; exact first p hp htp _)
        apply Nat.dvd_of_mul_dvd_mul_left hm.pos
        rw [Nat.mul_div_cancel' dv, ← eq]; exact hd
      · have eq := (hq.dvd_iff_eq hm.ne_one).mp r
        refine step p _ _ hp ?_ ha htp (by rw [← eq]; exact first q hq htq _)
        apply Nat.dvd_of_mul_dvd_mul_left hm.pos
        rw [Nat.mul_div_cancel' dv, ← eq, Nat.mul_comm q p]; exact hd
    · refine ih _ (Nat.div_lt_self hn hm.one_lt) _ ha ⟨p,q,hp,hq,?_,htp,htq⟩
      exact (hm.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left
        (by rw [Nat.mul_div_cancel' dv]; exact hd)

theorem orderedRise (k a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ho : ∀ q : ℕ, q.Prime → q ∣ a → q ≤ b.minFac)
    (ht : Twin (k+3) a) (hs : Tall (k+4) b) :
    2*A (k+3) 3 < finish (a*b) c := by
  rw [split hb le_rfl _ _ ho ha]
  exact warmRise (k+2) _ _ hb hs (twinRise k a c ha ht).le

theorem twinNext (i : ℕ) (ht : Twin (graham (i+1)) (after 52969 i)) :
    graham (i+2) < after 52969 (i+1) := by
  have hg := (grahamLarge i).2
  let k := graham (i+1)-3
  have he : k+3 = graham (i+1) := by unfold k; omega
  rw [← he] at ht
  rw [afterNext, grahamNext (i+1), show graham (i+1)+2 = k+2+3 by omega]
  change A (k+2) 3 < finish (after 52969 i) 1
  have := twinRise k _ 1 (afterPos i) ht
  omega

theorem twinFinal (ht : Twin (graham 63) (after 52969 62)) : Question := twinNext 62 ht

theorem coldBound (k a p b : ℕ) (ha : 0 < a) (hp : p.Prime) (hb : 0 < b)
    (hs : ¬ Tall (k+2) a) (ht : ¬ Tall (k+3) (p-1)) (hu : ¬ Tall (k+3) b)
    (lim : 6*a+6*p+6*b+10 < A k 3) :
    finish b (finish p (finish a 1)) < A (k+2) 3 := by
  cases k with
  | zero =>
    rw [show A 0 3 = 27 from hyperoperation_three 3 3] at lim
    have := hp.two_le
    omega
  | succ j =>
    let k := j+1
    let x := 1+6*a+5
    let y := A k (x+1)
    let t := finish a 1+(p-1)
    have h1 : finish a 1 ≤ A k x := sharpBound k _ _ ha hs
    have h2 := aSelf k x
    have h3 : A k x + A k x < y := (aTwice j (A k x)).trans_eq (aStep j x).symm
    let z := y+p+b
    have hy : y+p+b ≤ A k (x+1+p+b) := by
      rw [Nat.add_assoc y, Nat.add_assoc (x+1)]; exact grows (aMono k) _ _
    have hx : 5 ≤ y := by
      have hx : 6 ≤ x := by unfold x; omega
      omega
    have ht0 : t ≤ z := by unfold t z; omega
    have ht1 := childRoom j (p-1) t z (by unfold z; omega) ht0 (by unfold z; omega)
    have h4 := (aMono j).monotone ((aMono j).monotone hy)
    rw [← aStep, ← aStep] at h4
    let v := A k (x+1+p+b+1+1)
    have hv : t+6*(p-1)^t+5 ≤ v := ht1.trans h4
    have hz : b+5 ≤ v := by
      have hh := aSelf k (x+1+p+b+1+1)
      unfold v
      omega
    have hm : finish p (finish a 1) ≤ A (k+1) v := by
      rw [prime hp]
      have hp1 := Nat.sub_pos_of_lt hp.one_lt
      exact (sharpBound (k+1) _ _ (Nat.pow_pos hp1) (boundPower _ _ hp1 _ ht)).trans
        ((aMono _).monotone hv)
    have hr := blockCap k (sharpBound k) _ _ _ hb hu hz hm
    have hl : v + 5*b < A (k+1) 3 := by
      rw [show A (k+1) 3 = A k (A (k+1) 2) from aStep k 2,
        show A (k+1) 2 = A k 3 from hyperTwo k]
      exact (grows (aMono k) _ _).trans_lt (aMono k (by unfold x k; omega))
    exact hr.trans_lt (((aMono (k+1)) hl).trans_eq (by
      rw [show A (j+1+2) 3 = A (k+1) (A (k+2) 2) from aStep (k+1) 2,
        show A (k+2) 2 = A (k+1) 3 from hyperTwo (k+1)]))

theorem coldNext (i a p b : ℕ) (hi : i < 63) (hp : p.Prime)
    (he : after 52969 i = a*(p*b))
    (ho : ∀ q : ℕ, q.Prime → q ∣ a → q ≤ p) (hb : b = 1 ∨ p ≤ b.minFac)
    (hs : ¬ Tall (graham (i+1)-1) a) (ht : ¬ Tall (graham (i+1)) (p-1))
    (hu : ¬ Tall (graham (i+1)) b) : after 52969 (i+1) < graham (i+2) := by
  have hn := afterPos i
  have ha : 0 < a := Nat.pos_of_dvd_of_pos (by rw [he]; exact dvd_mul_right _ _ : a ∣ after 52969 i) hn
  have h1 : a ≤ after 52969 i := Nat.le_of_dvd hn (by rw [he]; exact dvd_mul_right _ _)
  have h2 : p ≤ after 52969 i := Nat.le_of_dvd hn (by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_right p b) a)
  have db : b ∣ after 52969 i := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_left b p) a
  have h3 := Nat.le_of_dvd hn db
  have h4 := Nat.pos_of_dvd_of_pos db hn
  let k := graham (i+1)-3
  let u := graham (i+1)-5
  have hg := (grahamLarge i).2
  have hk : k+3 = graham (i+1) := by unfold k; omega
  have hm : 6*a+6*p+6*b+10 < A k 3 := by
    have hl : 5 ≤ A u 3 := (le_trans (by decide : 5 ≤ 130) aSmall.le).trans (aLevel (by unfold u; omega) _)
    have hc : after 52969 i < A u 3 := deepCap i (by omega)
    have hm := aQuant u _ hl
    rw [← show A (u+1) 3 = A u (A u 3) by rw [aStep u 2, show A (u+1) 2 = A u 3 from hyperTwo u]] at hm
    have hf := aQuant (u+1) (A (u+1) 3) (by omega)
    rw [show k = u+2 by unfold u; omega, aStep (u+1) 2, show A (u+2) 2 = A (u+1) 3 from hyperTwo (u+1)]
    omega
  have eq : finish (a*(p*b)) 1 = finish b (finish p (finish a 1)) := by
    rw [← Nat.mul_assoc]
    have hx : finish (a*p) 1 = finish p (finish a 1) := split hp.pos hp.minFac_eq.ge a 1 ho ha
    rcases hb with e|e
    · rw [e, Nat.mul_one, hx, finish.eq_1 1, dite_eq_right (by decide)]
    · rw [split h4 e _ _ _ (Nat.mul_pos ha hp.pos), hx]
      intro q hq hd
      rcases hq.dvd_mul.mp hd with h|h
      · exact ho q hq h
      · exact Nat.le_of_dvd hp.pos h
  rw [afterNext, he, eq, grahamNext (i+1), show graham (i+1)+2 = k+2+3 by omega]
  rw [← hk] at ht hu
  rw [show graham (i+1)-1 = k+2 by omega] at hs
  exact coldBound k a p b ha hp h4 hs ht hu hm

/-! ## A short-chain control in the new interval -/

def foil (r : ℕ) := 12*17^4*refinedControl r

theorem foilMod (r : ℕ) : foil r%4320 = 1884 ∧ 17 ∣ foil r := by
  refine ⟨?_, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 17 (by decide : 4 ≠ 0)) _) _⟩
  rw [foil, Nat.mul_assoc, show 4320 = 12*360 by rfl, Nat.mul_mod_mul_left,
    Nat.mul_mod, refinedResidue, show 17^4%360 = 1 by decide]

theorem foilHeight (r : ℕ) : ¬ Tall 3 (foil r) := by
  rintro ⟨p,hp,hd,q,hq,hqp,s,hs,hsq,h⟩
  change 1 < s-1 at h
  have eq : p = 2 ∨ p = 3 ∨ p = 13 ∨ p = 17 ∨ p = 37 := by
    rcases hp.dvd_mul.mp hd with l|l
    · rcases hp.dvd_mul.mp l with u|u
      · rw [show 12 = 2^2*3 by rfl] at u
        rcases hp.dvd_mul.mp u with v|v
        · exact Or.inl ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow v)).symm
        · exact Or.inr (Or.inl ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp v).symm)
      · have := (p17.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow u)
        omega
    · have := refinedPrimes r p hp l
      omega
  have he : p-1 ∣ 2^4*3^2 := by rcases eq with h|h|h|h|h <;> rw [h] <;> decide
  have hv : q ≤ 3 := by
    rcases hq.dvd_mul.mp (dvd_trans hqp he) with l|l
    · exact (Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow l)).trans (by decide)
    · exact Nat.le_of_dvd (by decide : 0 < 3) (hq.dvd_of_dvd_pow l)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hsq
  omega

theorem foilWindow (r : ℕ) (hr : 6 ≤ r) :
    r < foil r ∧ foil r < T r := by
  have h1 := (refinedWindow r (by omega)).1
  have u : 16*r+26 < E r := by
    clear h1
    induction r, hr using Nat.le_induction with
    | base => exact (show 16*6+26 < 3^6 by decide)
    | succ r h ih => unfold E at *; rw [Nat.pow_succ]; omega
  refine ⟨h1.trans_le (Nat.mul_le_mul_right _ (by decide : 12 ≤ 12*17^4)), ?_⟩
  have ht : E r ≤ T (r-1) := by
    have hh := doubleExp (r-2)
    have h2 := te (r-2)
    rw [show r-1 = r-2+1 by omega, Tstep]
    exact exp_m.monotone (by omega)
  calc
    _ = (12*17^4*13^4)*37^(4*r+1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ 3^22 * (3^4)^(4*r+1) := Nat.mul_le_mul (by decide : 12*17^4*13^4 ≤ 3^22)
      (Nat.pow_le_pow_left (by decide : 37 ≤ 3^4) _)
    _ = E (16*r+26) := by rw [← Nat.pow_mul, ← Nat.pow_add, show 22+4*(4*r+1) = 16*r+26 by omega]; rfl
    _ < E (T (r-1)) := exp_m (u.trans_le ht)
    _ = T r := by rw [← Tstep, Nat.sub_add_cancel (by omega : 1 ≤ r)]

theorem sameNewWindow :
    let r := P (U+49)
    let a := foil r
    r < a ∧ a < P (U+50) ∧ a%4320 = 1884 ∧ 17 ∣ a ∧ ¬ Tall 3 a ∧ finish a 1 < graham 2 := by
  intro r a
  have hr : 6 ≤ r := le_trans (by omega : 6 ≤ U+49) (pm.id_le _)
  obtain ⟨hl,hu⟩ := foilWindow r hr
  have hw : a < P (U+50) := hu.trans_eq (Pstep (U+49)).symm
  refine ⟨hl,hw,(foilMod r).1,(foilMod r).2,foilHeight r,?_⟩
  have h0 := capC _ capB
  have hh : a < P (P 4) := hw.trans (pm (by change 4*(U+46) < P 4 at h0; omega))
  have h := hh.trans startSpace
  have hq : 1+6*a+5 < A 5 3 := by
    have hq := aQuant 4 (A 4 3) (by omega)
    rw [show A 5 3 = A 4 (A 4 3) by rw [aStep 4 2,show A (4+1) 2 = A 4 3 from hyperTwo 4]]
    omega
  have hg : 130 < graham 1 := (grahamLarge 0).2
  have hb := sharpBound 1 a 1 (by omega) (foilHeight r)
  rw [grahamNext 1, show graham 1+2 = graham 1-1+3 by omega]
  refine (hb.trans_lt (aMono 1 hq)).trans_le ((aLevel (by decide : 1 ≤ 5) _).trans ?_)
  rw [show A 5 (A 5 3) = A 6 3 by rw [aStep 5 2,show A (5+1) 2 = A 5 3 from hyperTwo 5]]
  exact aLevel (by omega : 6 ≤ graham 1-1) _

end Googology.PFR
