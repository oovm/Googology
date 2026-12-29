module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.Data.Nat.Hyperoperation

@[expose] public section

/-! # Prime-Factor Feedback Rewriting

One round starts with empty B and counters A = a and C = c. A successful
search through 2, ..., p adds p-1 to C. We extend the terminal convention
at 1 to 0 to give a total function on ℕ; the puzzle only uses positive A.
-/

namespace Googology.PFR

/-- The largest changed coordinate decreases, independently of the new exponent. -/
theorem drop {a p t : ℕ} (ha : 1 < a) (hp : p.Prime) (hd : p ∣ a) :
    toColex (a / p * (p - 1)^t).factorization < toColex a.factorization := by
  have hq := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have h2 := hp.two_le
  have h0 : 0 < p - 1 := by omega
  have he : 0 < a.factorization p := hp.factorization_pos_of_dvd (by omega) hd
  rw [Nat.factorization_mul hq.ne' (Nat.pow_pos h0).ne',
    Nat.factorization_div hd, hp.factorization, Nat.factorization_pow]
  refine ⟨p, ?_, ?_⟩
  · intro j hj
    change p < j at hj
    change (_ + _ : ℕ →₀ ℕ) j = a.factorization j
    simp [hj.ne',
      Nat.factorization_eq_zero_of_lt (show p-1 < j by omega)]
  · change (_ + _ : ℕ →₀ ℕ) p < a.factorization p
    simp [Nat.factorization_eq_zero_of_lt (show p-1 < p by omega)]
    omega

local instance : WellFoundedRelation (Colex (ℕ →₀ ℕ)) :=
  ⟨(· < ·), wellFounded_lt⟩

/-- One round. The recursive calls merge unsuccessful tests with the next hit. -/
def finish (a c : ℕ) : ℕ :=
  if h : 1 < a then
    let p := a.minFac
    let t := c + (p - 1)
    finish (a / p * (p - 1)^t) t
  else c
termination_by toColex a.factorization
decreasing_by exact drop h (Nat.minFac_prime (by omega)) (Nat.minFac_dvd a)

/-- Output after the first round and k further rounds. -/
def after (a k : ℕ) := (fun x => finish x 1)^[k] (finish a 0)

/-- The 64-round function, with exactly 63 exchanges. -/
def F (a : ℕ) := after a 63

/-- Index zero is the initial arrow count; index 64 is Graham's number. -/
def graham (n : ℕ) := (fun k => hyperoperation (k + 2) 3 3)^[n] 4

/-- A proposition, not an axiom or a theorem. -/
def Question : Prop := graham 64 < F 52969

/-! ## Ordered products and prime powers -/

theorem split {b d : ℕ} (hb : 0 < b) (hd : d ≤ b.minFac) (a c : ℕ)
    (h : ∀ q : ℕ, q.Prime → q ∣ a → q ≤ d) (ha : 0 < a) :
    finish (a * b) c = finish b (finish a c) := by
  induction a, c using finish.induct with
  | case2 a c e =>
    have : a = 1 := by omega
    subst a
    rw [Nat.one_mul, finish.eq_1 1, dite_eq_right (by decide)]
  | case1 a c e p t ih =>
    have hp : p.Prime := Nat.minFac_prime (by omega : a ≠ 1)
    have dv : p ∣ a := Nat.minFac_dvd a
    have pd := h p hp dv
    have ab : 1 < a*b := lt_of_lt_of_le e (Nat.le_mul_of_pos_right _ hb)
    have eq : (a*b).minFac = p := by
      apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_of_dvd_left dv b))
      have g := Nat.minFac_prime (show a*b ≠ 1 by omega)
      rcases g.dvd_mul.mp (Nat.minFac_dvd (a*b)) with f | f
      · exact Nat.minFac_le_of_dvd g.two_le f
      · exact pd.trans (hd.trans (Nat.minFac_le_of_dvd g.two_le f))
    have ok : ∀ q : ℕ, q.Prime → q ∣ a / p * (p-1)^t → q ≤ d := by
      intro q hq hq'
      rcases hq.dvd_mul.mp hq' with u | u
      · exact h q hq (dvd_trans u (Nat.div_dvd_of_dvd dv))
      · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hq.dvd_of_dvd_pow u)).trans
          (le_trans (Nat.sub_le _ _) pd)
    have nz := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd ha dv) hp.pos)
       (Nat.pow_pos (n := t) (Nat.sub_pos_of_lt hp.one_lt))
    rw [finish.eq_1 (a*b), dite_eq_left ab, eq, finish.eq_1 a, dite_eq_left e]
    change finish (a*b/p * (p-1)^t) t = finish b (finish (a/p * (p-1)^t) t)
    rw [Nat.mul_div_right_comm dv, Nat.mul_right_comm]
    exact ih ok nz

theorem power {p : ℕ} (hp : p.Prime) (k c : ℕ) :
    finish (p^k) c = (finish p)^[k] c := by
  induction k generalizing c with
  | zero => simp only [pow_zero, Function.iterate_zero_apply]; rw [finish.eq_1 1, dite_eq_right (by decide)]
  | succ k ih =>
    rw [Nat.pow_succ, split hp.pos (le_of_eq hp.minFac_eq.symm) _ _ (by
      intro q hq hq'
      exact Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hq')) (Nat.pow_pos hp.pos), ih,
      Function.iterate_succ_apply']


theorem pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≤ q) (k c : ℕ) :
    finish ((p*q)^k) c = (finish q)^[k] ((finish p)^[k] c) := by
  cases k with
  | zero => simp only [pow_zero, Function.iterate_zero_apply]; rw [finish.eq_1 1, dite_eq_right (by decide)]
  | succ k =>
    have eq : p ≤ (q^(k+1)).minFac := by
      have hq1 : 1 < q^(k+1) := Nat.one_lt_pow (by omega) hq.one_lt
      have v := Nat.minFac_prime (show q^(k+1) ≠ 1 by omega)
      exact h.trans (hq.minFac_eq.ge.trans (Nat.minFac_le_of_dvd v.two_le (v.dvd_of_dvd_pow (Nat.minFac_dvd _))))
    rw [Nat.mul_pow, split (Nat.pow_pos hq.pos) eq _ _ (by
      intro r hr hr'
      exact Nat.le_of_dvd hp.pos (hr.dvd_of_dvd_pow hr')) (Nat.pow_pos hp.pos),
      power hq, power hp]

theorem prime {p : ℕ} (hp : p.Prime) (c : ℕ) :
    finish p c = finish ((p-1)^(c+(p-1))) (c+(p-1)) := by
  rw [finish.eq_1 p, dite_eq_left hp.one_lt, hp.minFac_eq]
  simp only [Nat.div_self hp.pos, Nat.one_mul]


/-! ## Exact formulas for the primes in 52969 and their descendants -/

theorem two (k c : ℕ) : (finish 2)^[k] c = c + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, prime Nat.prime_two]
    simp only [show 2-1 = 1 by rfl, one_pow, finish.eq_1 1, dite_eq_right (by decide : ¬ 1 < 1)]
    omega

theorem low (c : ℕ) : finish 3 c = 2 * (c+2) ∧ finish 5 c = 3 * (c+4) := by
  constructor
  · rw [prime Nat.prime_three, power Nat.prime_two, two]; omega
  · rw [prime Nat.prime_five, show 5-1 = 2^2 by decide, ← pow_mul, power Nat.prime_two, two]; omega

theorem three (k c : ℕ) : (finish 3)^[k] c + 4 = (c + 4) * 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', (low _).1, pow_succ, ← Nat.mul_assoc, ← ih]; omega

theorem five (k c : ℕ) : (finish 5)^[k] c + 6 = (c + 6) * 3^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', (low _).2, pow_succ, ← Nat.mul_assoc, ← ih]; omega

theorem seven (c : ℕ) : finish 7 c + 4 = (2*(c+6)+4)*2^(c+6) := by
  rw [prime Nat.prime_seven, show 7-1 = 2*3 by decide, pair Nat.prime_two Nat.prime_three (by decide), two, three]
  simp only [Nat.two_mul]

theorem eleven (c : ℕ) : finish 11 c + 6 = (2*(c+10)+6)*3^(c+10) := by
  rw [prime Nat.prime_eleven, show 11-1 = 2*5 by decide, pair Nat.prime_two Nat.prime_five (by decide), two, five]
  simp only [Nat.two_mul]

theorem high {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (e : p-1 = 2*q) (c : ℕ) :
    finish p c = (finish q)^[c+(p-1)] (2*(c+(p-1))) := by
  rw [prime hp, e, pair Nat.prime_two hq hq.two_le, two]
  simp only [Nat.two_mul]

theorem p23 : Nat.Prime 23 := Nat.prime_def_lt.mpr (by decide)
theorem p47 : Nat.Prime 47 := Nat.prime_def_lt.mpr (by decide)

theorem first : finish 52969 0 = finish 47 (finish 23 (finish 7 (finish 7 0))) := by
  have hl : 7 ≤ (23*47 : ℕ).minFac := by
    have pp := Nat.minFac_prime (by decide : (23*47 : ℕ) ≠ 1)
    rcases pp.dvd_mul.mp (Nat.minFac_dvd (23*47)) with h | h
    · exact (show 7 ≤ 23 by decide).trans (p23.minFac_eq.ge.trans (Nat.minFac_le_of_dvd pp.two_le h))
    · exact (show 7 ≤ 47 by decide).trans (p47.minFac_eq.ge.trans (Nat.minFac_le_of_dvd pp.two_le h))
  rw [show 52969 = 7^2*(23*47) by decide,
    split (by decide : 0 < 23*47) hl _ _
      (fun q h hq => Nat.le_of_dvd (by decide : 0 < 7) (h.dvd_of_dvd_pow hq)) (by decide),
    power Nat.prime_seven, split (by decide : 0 < 47) ((show 23 ≤ 47 by decide).trans p47.minFac_eq.ge) _ _
      (fun q _ hq => Nat.le_of_dvd (by decide : 0 < 23) hq) (by decide)]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]


/-! ## The end of the first round and the start of the second -/

theorem stride (x : ℕ) (hx : x%2 = 0) : finish 11 x % 2 = 0 ∧ finish 11 x % 4 = 0 ∧
    (x%4 = 0 → finish 11 x % 8 = 4) ∧ finish 11 x % 9 = 3 := by
  have he := eleven x
  have hr : 3^(x+10)%8 = 1 := by
    have eq : x+10 = 2 * (x/2+5) := by omega
    rw [eq, pow_mul, Nat.pow_mod, show 3^2%8 = 1 by decide, one_pow, show 1%8=1 by decide]
  have h9 : (2*(x+10)+6)*3^(x+10)%9 = 0 := by
    rw [show x+10 = x+8+2 by omega, pow_add, ← Nat.mul_assoc]
    exact Nat.mul_mod_left _ 9
  have h8 := congrArg (fun k : ℕ => k%8) he
  change (finish 11 x+6)%8 = (2*(x+10)+6)*3^(x+10)%8 at h8
  rw [Nat.mul_mod, hr, Nat.mul_one, Nat.mod_mod] at h8
  rw [← he] at h9
  omega

theorem strideIter (k y : ℕ) (hy : y%2 = 0) :
    let z := (finish 11)^[k+2] y
    z%8 = 4 ∧ z%9 = 3 := by
  induction k with
  | zero =>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    obtain ⟨h, h', _⟩ := stride _ hy
    exact ⟨(stride _ h).2.2.1 h', (stride _ h).2.2.2⟩
  | succ k ih =>
    change (finish 11)^[k+2] y % 8 = 4 ∧ (finish 11)^[k+2] y % 9 = 3 at ih
    dsimp only
    rw [Function.iterate_succ_apply']
    have s := stride ((finish 11)^[k+2] y) (by omega)
    exact ⟨s.2.2.1 (by omega), s.2.2.2⟩

theorem res23 (x : ℕ) : finish 23 x % 8 = 4 ∧ finish 23 x % 9 = 3 := by
  rw [high p23 Nat.prime_eleven (by decide)]
  exact strideIter (x+20) (2*(x+22)) (by omega)

theorem res47 (x : ℕ) : finish 47 x % 8 = 4 ∧ finish 47 x % 9 = 3 := by
  rw [high p47 p23 (by decide), Function.iterate_succ_apply']
  exact res23 _

theorem firstMod : finish 52969 0 % 72 = 12 := by
  rw [first]
  have := res47 (finish 23 (finish 7 (finish 7 0)))
  omega


theorem pop2 (a c : ℕ) (e : a%2 = 0) (h : 1 < a) : finish a c = finish (a/2) (c+1) := by
  rw [finish.eq_1 a, dite_eq_left h, (Nat.minFac_eq_two_iff a).mpr (Nat.dvd_of_mod_eq_zero e)]
  simp only [show 2-1 = 1 by decide, one_pow, Nat.mul_one]

theorem secondAux (a : ℕ) (h : a%72 = 12) :
    a/12 % 6 = 1 ∧ finish a 1 = finish (a/12) 10 := by
  refine ⟨by omega, ?_⟩
  have e : (a/4).minFac = 3 := by
    have h3 := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (Nat.dvd_of_mod_eq_zero (show a/4%3 = 0 by omega))
    have h2 : (a/4).minFac ≠ 2 := fun he => by
      have := Nat.mod_eq_zero_of_dvd ((Nat.minFac_eq_two_iff _).mp he)
      omega
    have hh := (Nat.minFac_prime (show a/4 ≠ 1 by omega)).two_le
    omega
  rw [pop2 a _ (by omega) (by omega), pop2 (a/2) _ (by omega) (by omega), Nat.div_div_eq_div_mul,
    show 2*2 = 4 by rfl, finish.eq_1 (a/4), dite_eq_left (by omega : 1 < a/4), e]
  change finish (a/4/3*32) 5 = _
  rw [Nat.div_div_eq_div_mul, show 4*3=12 by rfl]
  have ht : a/12%6 = 1 := by omega
  generalize a/12 = v at *
  iterate 5 rw [pop2 _ _ (by omega) (by omega)]
  congr 1
  omega

theorem second : finish (finish 52969 0) 1 = finish (finish 52969 0 / 12) 10 :=
  (secondAux _ firstMod).2


/-! ## Comparison with base-three hyperoperations -/

def E (x : ℕ) := 3^x
def T (x : ℕ) := E^[x] 1
def P (x : ℕ) := T^[x] 1

theorem grow {f : ℕ → ℕ} (h : ∀ x, x < f x) : StrictMono (fun x => f^[x] 1) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simpa only [Function.iterate_succ_apply'] using h (f^[i] 1)

theorem grows {f : ℕ → ℕ} (h : StrictMono f) (x y : ℕ) : f x + y ≤ f (x + y) := by
  induction y with
  | zero => exact le_rfl
  | succ y ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h (Nat.lt_succ_self _)))

theorem exp_m : StrictMono E := fun _ _ h => Nat.pow_lt_pow_right (by decide) h
theorem tm : StrictMono T := grow (f := E) fun _ => Nat.lt_pow_self (by decide)
theorem te (x : ℕ) : E x ≤ T x := by
  cases x with
  | zero => exact le_rfl
  | succ x =>
    unfold T
    rw [Function.iterate_succ_apply']
    apply exp_m.monotone
    have g := grows tm 0 x
    rw [show T 0 = 1 by rfl, Nat.zero_add, Nat.add_comm] at g
    exact g

theorem pm : StrictMono P := grow (f := T) fun x => lt_of_lt_of_le (Nat.lt_pow_self (by decide)) (te x)

theorem h11 : E ≤ finish 11 := by
  intro x
  have ht := eleven x
  have hq : 3^(x+10) ≤ (2*(x+10)+6)*3^(x+10) := Nat.le_mul_of_pos_left _ (by omega)
  have hk : E x + 10 ≤ E (x+10) := grows exp_m x 10
  change 3^x ≤ finish 11 x
  unfold E at hk
  omega

theorem h23 (x : ℕ) : T (x+22) ≤ finish 23 x := by
  rw [high p23 Nat.prime_eleven (by decide)]
  exact le_trans ((exp_m.monotone.iterate _) (show 1 ≤ 2*(x+22) by omega))
    (exp_m.monotone.iterate_le_of_le h11 _ _)

theorem h47 (x : ℕ) : P (x+46) ≤ finish 47 x := by
  rw [high p47 p23 (by decide)]
  have h : T ≤ finish 23 := fun y => le_trans (tm.monotone (show y ≤ y+22 by omega)) (h23 y)
  exact le_trans ((tm.monotone.iterate _) (show 1 ≤ 2*(x+46) by omega))
    (tm.monotone.iterate_le_of_le h _ _)


/-! ## An estimate that survives arbitrarily many exchanges -/

theorem logBound (a c : ℕ) : a * 2^c ≤ 2^(finish a c) := by
  induction a, c using finish.induct with
  | case1 a c h p t ih =>
    rw [finish, dite_eq_left h]
    have hd : p ∣ a := Nat.minFac_dvd a
    have hp : 2 ≤ p := (Nat.minFac_prime (by omega : a ≠ 1)).two_le
    have hb : p ≤ 2 ^ (p - 1) := by have := Nat.lt_two_pow_self (n := p-1); omega
    calc
      _ = a / p * (2^c * p) := by rw [← Nat.mul_assoc, Nat.mul_right_comm, Nat.div_mul_cancel hd]
      _ ≤ a / p * (2^c * 2^(p-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = a / p * 2^t := by rw [← Nat.pow_add]
      _ ≤ a / p * (p-1)^t * 2^t := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
      _ ≤ _ := ih
  | case2 a c h =>
    rw [finish, dite_eq_right h]
    simpa using Nat.mul_le_mul_right (2^c) (show a ≤ 1 by omega)

theorem forward (n k : ℕ) : n ≤ (fun x : ℕ => 2^x)^[k] ((fun x => finish x 1)^[k] n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' (fun x : ℕ => 2^x), Function.iterate_succ_apply (fun x => finish x 1)]
    have b := logBound n 1
    exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 1)) b)
      (Nat.pow_le_pow_right (by decide) (ih (finish n 1)))

theorem preserve (m : ℕ)
    (h : (fun x : ℕ => 2^x)^[63] m < finish 52969 0) : m < F 52969 := by
  have H := forward (finish 52969 0) 63
  exact ((show StrictMono (fun x : ℕ => 2^x) from
    fun _ _ lt => Nat.pow_lt_pow_right (by decide) lt).iterate 63).lt_iff_lt.mp (lt_of_lt_of_le h H)


/-! ## Lower comparison with the first Graham term -/

theorem h4 (n : ℕ) : hyperoperation 4 3 n = T n := by
  induction n with
  | zero => exact hyperoperation_ge_three_eq_one 1 _
  | succ n ih => rw [hyperoperation_recursion 3, ih, hyperoperation_three]; exact (Function.iterate_succ_apply' E n 1).symm

theorem h5 (n : ℕ) : hyperoperation 5 3 n = P n := by
  induction n with
  | zero => exact hyperoperation_ge_three_eq_one 2 _
  | succ n ih => rw [hyperoperation_recursion 4, ih, h4]; exact (Function.iterate_succ_apply' T n 1).symm

theorem g1 : graham 1 = P (P 3) := by
  change hyperoperation 6 3 3 = _
  rw [hyperoperation_recursion 5 3 2, hyperoperation_recursion 5 3 1, hyperoperation_recursion 5 3 0,
      hyperoperation_ge_three_eq_one 3, h5, h5, h5]
  rfl

theorem threeP : P 3 = T (T 3) := by
  unfold P
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  rfl

set_option exponentiation.threshold 1200 in
theorem first2 : T 3 + 64 ≤ finish 7 (finish 7 0) := by
  have h0 : finish 7 0 = 1020 := by have := seven 0; omega
  rw [h0, show T 3 = 3^27 by rfl]
  have h1 := seven 1020
  have h2 : 2^64 ≤ 2^(1020+6) := Nat.pow_le_pow_right (by decide) (by decide)
  have h3 : 3^27 + 64 + 4 ≤ 2^64 := by decide
  have h4' := Nat.le_mul_of_pos_left (2^(1020+6)) (show 0 < 2*(1020+6)+4 by decide)
  exact Nat.le_of_add_le_add_right (h3.trans (h2.trans (h4'.trans_eq h1.symm)))

theorem ladder (x k : ℕ) : (fun n : ℕ => 2^n)^[k] (P x) ≤ P (x+k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      2 ^ _ ≤ 2 ^ P (x+k) := Nat.pow_le_pow_right (by decide) ih
      _ ≤ E (P (x+k)) := Nat.pow_le_pow_left (by decide : 2 ≤ 3) _
      _ ≤ T (P (x+k)) := te _
      _ = P (x+k.succ) := (Function.iterate_succ_apply' T (x+k) 1).symm

theorem lastStep (a b : ℕ) (h : a+64 ≤ b) : a+63 < b+46 := by omega

theorem g1_lt_last : graham 1 < F 52969 := by
  apply preserve
  rw [g1, first]
  apply lt_of_le_of_lt (ladder (P 3) 63)
  apply lt_of_lt_of_le _ (h47 _)
  apply pm
  rw [threeP]
  have hh := grows tm (T 3) 64
  have ho := tm.monotone (first2.trans (Nat.le_add_right _ 22))
  have hf := h23 (finish 7 (finish 7 0))
  exact lastStep _ _ (hh.trans (ho.trans hf))


/-! ## Upper comparison for the first round -/

theorem upE (x : ℕ) (h : 5 ≤ x) : 4*(x+46) < E x := by
  induction x, h using Nat.le_induction with
  | base => exact (show 4*(5+46) < 3^5 by decide)
  | succ k h ih => unfold E at *; rw [pow_succ]; omega

theorem up11 (x y : ℕ) (h : x ≤ y) (hy : 5 ≤ y) : finish 11 x ≤ E (E y) := by
  calc
    _ ≤ finish 11 x + 6 := Nat.le_add_right _ _
    _ = (2*(x+10)+6)*3^(x+10) := eleven x
    _ ≤ 3^(2*(x+10)+6)*3^(x+10) := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide)).le
    _ = E (2*(x+10)+6+(x+10)) := (Nat.pow_add _ _ _).symm
    _ ≤ E (E y) := exp_m.monotone (by have := upE y hy; omega)

theorem iterUp (f g : ℕ → ℕ) (hg : ∀ x, x < g x)
    (h : ∀ x y, x ≤ y → 5 ≤ y → f x ≤ g (g y)) (k : ℕ) (hk : 3 ≤ k) :
    f^[k] (2*k) ≤ g^[4*k] 1 := by
  have v (j : ℕ) : 1+j ≤ g^[j] 1 := by simpa using grows (grow hg) 0 j
  have u (i : ℕ) : f^[i] (2*k) ≤ g^[2*k+2*i] 1 := by
    induction i with
    | zero => simp; exact (Nat.le_add_left _ 1).trans (v _)
    | succ i ih =>
      rw [Function.iterate_succ_apply', show 2*k+2*i.succ = (2*k+2*i)+1+1 by omega,
        Function.iterate_succ_apply' g, Function.iterate_succ_apply' g]
      exact h _ _ ih (le_trans (by omega : 5 ≤ 1+(2*k+2*i)) (v _))
  rw [show 4*k = 2*k+2*k by omega]
  exact u k

theorem up23 (x : ℕ) : finish 23 x ≤ T (4*(x+22)) := by
  rw [high p23 Nat.prime_eleven (by decide)]
  exact iterUp _ E (fun _ => Nat.lt_pow_self (by decide)) up11 (x+22) (by omega)

theorem up47 (x : ℕ) : finish 47 x ≤ P (4*(x+46)) := by
  rw [high p47 p23 (by decide)]
  refine iterUp _ T (fun y => lt_of_lt_of_le (Nat.lt_pow_self (by decide)) (te y)) ?_ (x+46) (by omega)
  intro u v huv hv
  exact (up23 u).trans (tm.monotone (le_trans (by have := upE v hv; omega : 4*(u+22) ≤ E v) (te v)))


theorem Tstep (x : ℕ) : T (x+1) = E (T x) := Function.iterate_succ_apply' E x 1

theorem Pstep (x : ℕ) : P (x+1) = T (P x) := Function.iterate_succ_apply' T x 1

set_option exponentiation.threshold 1200 in
theorem capB : 4*(finish 7 (finish 7 0)+22)+1 ≤ P 3 := by
  have h0 : finish 7 0 = 1020 := by have := seven 0; omega
  have h1 : 4*(finish 7 1020 + 22)+1 ≤ 3^1100 := by
    have h7 := seven 1020
    have hc : 4*((2*(1020+6)+4)*2^(1020+6)+22)+1 ≤ 3^1100 := by decide
    omega
  rw [h0, threeP]
  exact h1.trans ((exp_m.monotone (show 1100 ≤ T 3 by rw [show T 3 = 3^27 by rfl]; decide)).trans (te _))

theorem capC (x : ℕ) (hx : 4*(x+22)+1 ≤ P 3) : 4*(finish 23 x + 46) < P 4 := by
  have h : 5 ≤ T (4*(x+22)) := le_trans (by omega : 5 ≤ 4*(x+22)) (tm.id_le _)
  have ht := tm.monotone hx
  rw [Tstep] at ht
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (up23 x) 46))
    (lt_of_lt_of_le (upE _ h) (ht.trans_eq (Pstep 3).symm))

theorem upper : finish 52969 0 < P (P 4) := by
  rw [first]
  exact lt_of_le_of_lt (up47 _) (pm (capC _ capB))

/-! ## Transfer through two nested iterations -/

theorem mod11four (x : ℕ) (hx : x%4 = 0) :
    finish 11 x%4 = 0 ∧ finish 11 x%5 = (3*x+3)%5 := by
  have hr : 3^(x+10)%5 = 4 := by
    rw [show x+10 = 4*(x/4+2)+2 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
        show 3^4%5 = 1 by decide, one_pow]
    decide
  have h := eleven x
  have hm := congrArg (fun n : ℕ => n%5) h
  change (finish 11 x+6)%5 = (2*(x+10)+6)*3^(x+10)%5 at hm
  rw [Nat.mul_mod, hr] at hm
  have := (stride x (by omega)).2.1
  omega

def Stable (f : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, x%4 = 0 → f x%4 = 0 ∧ f x%5 = (3*x+3)%5

theorem period4 {f : ℕ → ℕ} (hf : Stable f) (x : ℕ) (hx : x%4 = 0) :
    f^[4] x%4 = 0 ∧ f^[4] x%5 = x%5 := by
  have a := hf x hx
  have b := hf _ a.1
  have c := hf _ b.1
  have d := hf _ c.1
  change f (f (f (f x)))%4 = 0 ∧ f (f (f (f x)))%5 = x%5
  omega

theorem pairStep {f : ℕ → ℕ} (hf : Stable f) (x k : ℕ) (hx : x%4 = 0) :
    f^[4*k+2] x%4 = 0 ∧ f^[4*k+2] x%5 = (4*x+2)%5 := by
  induction k with
  | zero =>
    have a := hf x hx
    have b := hf _ a.1
    change f (f x)%4 = 0 ∧ f (f x)%5 = (4*x+2)%5
    omega
  | succ k ih =>
    rw [show 4*k.succ+2 = 4+(4*k+2) by omega, Function.iterate_add_apply]
    have h := period4 hf _ ih.1
    exact ⟨h.1, h.2.trans ih.2⟩

theorem mod23four : Stable (finish 23) := by
  intro x hx
  rw [high p23 Nat.prime_eleven (by decide)]
  change (finish 11)^[x+22] (2*(x+22))%4 = 0 ∧ (finish 11)^[x+22] (2*(x+22))%5 = _
  have h := pairStep (f := finish 11) mod11four (2*(x+22)) (x/4+5) (by omega)
  rw [show 4*(x/4+5)+2 = x+22 by omega] at h
  omega

theorem mod47four (x : ℕ) (hx : x%4 = 0) : finish 47 x%5 = (3*x)%5 := by
  rw [high p47 p23 (by decide)]
  change (finish 23)^[x+46] (2*(x+46))%5 = _
  have h := pairStep mod23four (2*(x+46)) (x/4+11) (by omega)
  rw [show 4*(x/4+11)+2 = x+46 by omega] at h
  omega

theorem mod32step (x : ℕ) (hx : x%4 = 0) : finish 11 x%32 = (2*x+4)%32 := by
  have hr : 3^(x+10)%16 = 9 := by
    rw [show x+10 = 4*(x/4+2)+2 by omega, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
        show 3^4%16 = 1 by decide, one_pow]
    decide
  have h := eleven x
  rw [show 2*(x+10)+6 = 2*(x+13) by omega, Nat.mul_assoc] at h
  have hm := Nat.mul_mod (x+13) (3^(x+10)) 16
  rw [hr] at hm
  omega

theorem lock32 (k y : ℕ) (hy : y%2 = 0) : (finish 11)^[k+4] y %32 = 28 := by
  induction k with
  | zero =>
    have a := (stride _ hy).2.1
    have b := mod11four _ a
    have s := mod32step _ a
    have t := mod32step _ b.1
    have u := mod32step _ (mod11four _ b.1).1
    change finish 11 (finish 11 (finish 11 (finish 11 y))) %32 = 28
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := mod32step ((finish 11)^[k+4] y) (by omega)
    omega

theorem mod32pair (x : ℕ) : finish 23 x %32 = 28 := by
  rw [high p23 Nat.prime_eleven (by decide)]
  exact lock32 (x+18) _ (by omega)

theorem mod32high (x : ℕ) : finish 47 x %32 = 28 := by
  rw [high p47 p23 (by decide), Function.iterate_succ_apply']
  exact mod32pair _

set_option exponentiation.threshold 1200 in
theorem initial20 : finish 7 (finish 7 0) %20 = 0 := by
  have h : finish 7 0 = 1020 := by have := seven 0; omega
  rw [h]
  have ht : finish 7 1020 = 2056 * 2^1026 - 4 := by
    exact Nat.eq_sub_of_add_eq (seven 1020)
  rw [ht]
  decide

theorem residueCombine (b u v : ℕ) (hb : b%20 = 0) (hu : u%5 = (3*b+3)%5)
    (hv : v%5 = (3*u)%5) (h32 : v%32 = 28) (h9 : v%9 = 3) : v%1440 = 444 := by
  have h5 : v%5 = 4 := by
    rw [hv, Nat.mul_mod, hu, Nat.add_mod, Nat.mul_mod 3 b, show b%5 = 0 by omega]
  have e5 := Nat.mod_add_div v 5
  rw [h5] at e5
  have e9 := Nat.mod_add_div v 9
  rw [h9] at e9
  have e32 := Nat.mod_add_div v 32
  rw [h32] at e32
  clear hu hv h32 h9 h5 hb
  have he : v + 1440*(3*(v/5)) = 444 + 1440*(5*(v/32)+4*(v/9)+3) := by omega
  have ht := congrArg (fun k : ℕ => k%1440) he
  simpa only [Nat.add_mul_mod_self_left, show 444%1440 = 444 by decide] using ht

theorem feedback1440 : finish 52969 0 % 1440 = 444 := by
  rw [first]
  have hh := mod23four (finish 7 (finish 7 0)) (by have := initial20; omega)
  exact residueCombine _ _ _ initial20 hh.2 (mod47four _ hh.1) (mod32high _) (res47 _).2

def M := finish 52969 0 / 12

theorem residueM : M % 120 = 37 := by
  unfold M
  have := feedback1440
  omega

/-- A product of primes congruent to 1 mod 8 is itself 1 mod 8. -/
theorem prodOne (n : ℕ) (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p%8 = 1) : n%8 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n = 1
    · rw [e]
    have hp := Nat.minFac_prime e
    have hd := Nat.minFac_dvd n
    have hs := ih (n/n.minFac) (Nat.div_lt_self hn hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)
      (fun q hq hq' => h q hq (dvd_trans hq' (Nat.div_dvd_of_dvd hd)))
    calc
      _ = (n/n.minFac * n.minFac)%8 := congrArg (· % 8) (Nat.div_mul_cancel hd).symm
      _ = 1 := by rw [Nat.mul_mod, hs, h _ hp hd]

theorem residueWitness : ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p%8 ≠ 1 ∧ 7 ≤ p := by
  have hm := residueM
  have he : ¬ (∀ p : ℕ, p.Prime → p ∣ M → p%8 = 1) := by
    intro h
    have := prodOne M (by omega) h
    omega
  obtain ⟨p, hp⟩ := not_forall.mp he
  have h1 : p.Prime := by by_contra t; exact hp fun a => False.elim (t a)
  have h2 : p ∣ M := by by_contra t; exact hp fun _ a => False.elim (t a)
  refine ⟨p, h1, h2, fun he => hp (fun _ _ => he), ?_⟩
  have h3 := h1.two_le
  have h4 := Nat.mod_eq_zero_of_dvd h2
  by_contra hlt
  have hor : p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
  rcases hor with a|a|a|a|a <;> subst p <;> omega

/-- Height at least two, witnessed by an odd prime divisor of the predecessor. -/
theorem depthTwo : ∃ p q : ℕ, p.Prime ∧ p ∣ M ∧ q.Prime ∧ q ∣ p-1 ∧ 3 ≤ q := by
  obtain ⟨p, hp, hd, he, h7⟩ := residueWitness
  obtain ⟨k, m, ho, eq⟩ := Nat.exists_eq_two_pow_mul_odd (show p-1 ≠ 0 by omega)
  have hk : k < 3 := by
    by_contra hh
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 3 ≤ k by omega)
    rw [hj, pow_add, Nat.mul_assoc, show 2^3 = 8 by decide] at eq
    omega
  have hm : m ≠ 1 := by
    intro h
    rw [h, Nat.mul_one] at eq
    have hl : k ≤ 2 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    omega
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm
  refine ⟨p, q, hp, hd, hq, eq.symm ▸ dvd_mul_of_dvd_right hqm (2^k), ?_⟩
  have := hq.two_le
  have ht := Nat.odd_iff.mp ho
  by_contra e
  have eq2 : q = 2 := by omega
  rw [eq2] at hqm
  have := Nat.mod_eq_zero_of_dvd hqm
  omega

/-! ## How many exchanges can a tower survive? -/

def U := finish 23 (finish 7 (finish 7 0))

theorem U_lower : P 3 + 64 ≤ U := by
  rw [threeP]
  exact (grows tm (T 3) 64).trans ((tm.monotone
    (first2.trans (Nat.le_add_right _ 22))).trans (h23 _))

/-- Losing at most one base-three exponential per exchange requires no
assumption on the prime factors of the later outputs. -/
theorem survive (a k n : ℕ) (h : T (n+k) ≤ finish a 0) : T n ≤ after a k := by
  have hpow : (fun x : ℕ => 2^x)^[k] (T n) ≤ T (n+k) := by
    clear h
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc, Tstep (n+k)]
      exact (Nat.pow_le_pow_right (by decide) ih).trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have hs : StrictMono (fun x : ℕ => 2^x) := fun _ _ lt => Nat.pow_lt_pow_right (by decide) lt
  exact (hs.iterate k).le_iff_le.mp (hpow.trans (h.trans (forward (finish a 0) k)))

theorem reserve (k n : ℕ) (h : n+k ≤ P (U+45)) : T n ≤ after 52969 k := by
  apply survive
  rw [first]
  exact (tm.monotone h).trans ((Pstep (U+45)).symm.le.trans (h47 U))

theorem doubleExp (n : ℕ) : n+n < E n := by
  induction n with
  | zero => exact (show 0 < 1 by decide)
  | succ n ih => unfold E at *; rw [Nat.pow_succ]; omega

def horizon := P (U+44)

theorem horizon_large : graham 1 < horizon := by
  rw [g1]
  exact pm (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 64))
    (U_lower.trans (Nat.le_add_right _ 44)))

theorem lasting (k : ℕ) (hk : k ≤ horizon) : P (U+45) < after 52969 k := by
  have ht : horizon+horizon < P (U+45) :=
    lt_of_lt_of_le (doubleExp _) ((te horizon).trans_eq (Pstep (U+44)).symm)
  have ha : horizon+1+k ≤ P (U+45) := by omega
  have hv : P (U+45) = T horizon := Pstep (U+44)
  exact lt_of_lt_of_le (hv.trans_lt (tm (Nat.lt_succ_self _))) (reserve k _ ha)

theorem final_lower : P (U+45) < F 52969 := by
  have h := pm.id_le (U+44)
  change U+44 ≤ horizon at h
  have := U_lower
  exact lasting 63 (by omega)

/-! ## A round with odd input -/

theorem noDecrease (n c : ℕ) (hn : 0 < n) : c ≤ finish n c := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_mul_of_pos_left _ hn).trans (logBound n c)

theorem oddPrimeDouble {p : ℕ} (hp : p.Prime) (ho : p%2 = 1) (c : ℕ) :
    2*(c+(p-1)) ≤ finish p c := by
  rw [prime hp]
  let t := c+(p-1)
  have ht : 2^t ≤ (p-1)^t := Nat.pow_le_pow_left (by have := hp.two_le; omega) _
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.two_mul, Nat.pow_add]
  exact (Nat.mul_le_mul_right (2^t) ht).trans (logBound _ t)

theorem consume {n : ℕ} (hn : 1 < n) (c : ℕ) :
    finish n c = finish (n/n.minFac) (finish n.minFac c) := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hd := Nat.minFac_dvd n
  have hq := Nat.div_pos (Nat.minFac_le (by omega : 0 < n)) hp.pos
  by_cases h : n/n.minFac = 1
  · have e := Nat.mul_div_cancel' hd
    rw [h, Nat.mul_one] at e
    rw [h, finish.eq_1 1, dite_eq_right (by decide), e]
  have ge : n.minFac ≤ (n/n.minFac).minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le
    (dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd hd))
  exact (congrArg (fun a => finish a c) (Nat.mul_div_cancel' hd).symm).trans
    (split hq ge _ _ (fun _ _ h' => Nat.le_of_dvd hp.pos h') hp.pos)

/-- The witness k is the number of prime factors with multiplicity. -/
theorem oddScale (n c : ℕ) (hn : n%2 = 1) :
    ∃ k : ℕ, n ≤ (finish n c)^k ∧ 2^k*c ≤ finish n c := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      exact ⟨0, by rw [pow_zero], by rw [pow_zero, Nat.one_mul]; exact noDecrease _ _ (by decide)⟩
    have h1 : 1 < n := by omega
    have hp := Nat.minFac_prime h
    have hd := Nat.minFac_dvd n
    have he := Nat.mul_div_cancel' hd
    have hodd : n.minFac%2 = 1 ∧ n/n.minFac%2 = 1 := by
      have hh := Nat.mul_mod n.minFac (n/n.minFac) 2
      rw [he] at hh
      have e : n.minFac%2 = 0 ∨ n.minFac%2 = 1 := by omega
      rcases e with e|e <;> rw [e] at hh <;> simp only [Nat.zero_mul, Nat.one_mul, Nat.mod_mod] at hh <;> omega
    obtain ⟨k, hk, ht⟩ := ih _ (Nat.div_lt_self (by omega) hp.one_lt) (finish n.minFac c) hodd.2
    have hq := oddPrimeDouble hp hodd.1 c
    have hx := noDecrease (n/n.minFac) (finish n.minFac c)
      (Nat.div_pos (Nat.minFac_le (by omega : 0 < n)) hp.pos)
    rw [consume h1]
    refine ⟨k+1, ?_, ?_⟩
    · rw [Nat.pow_succ, Nat.mul_comm]
      exact he.symm.le.trans (Nat.mul_le_mul (by have := hp.two_le; omega) hk)
    · rw [Nat.pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (by omega : 2*c ≤ finish n.minFac c)).trans ht

theorem oddLower (n c L : ℕ) (hn : n%2 = 1) (hc : 1 ≤ c) (hL : 2^(L*L) < n) :
    2^L < finish n c := by
  obtain ⟨k, hk, ht⟩ := oddScale n c hn
  by_contra hh
  have hx := Nat.le_of_not_gt hh
  have he : 2^k ≤ 2^L := (Nat.le_mul_of_pos_right _ hc).trans (ht.trans hx)
  have kle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  apply (not_le_of_gt hL)
  rw [Nat.pow_mul]
  exact hk.trans ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) kle))

theorem parityStep {n c : ℕ} (h : 1 < n) (he : (c+n.factorization 2)%2 = 0) :
    let p := n.minFac
    let t := c+(p-1)
    (t+(n/p*(p-1)^t).factorization 2)%2 = 0 := by
  intro p t
  have hn : 0 < n := by omega
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
  have hr := Nat.pow_pos (n:=t) (Nat.sub_pos_of_lt hp.one_lt)
  rw [Nat.factorization_mul hq.ne' hr.ne', Nat.factorization_div hd,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul]
  rcases hp.eq_two_or_odd with ha|ha
  · have hh := hp.factorization_pos_of_dvd hn.ne' hd
    have eq : t = c+1 := by change c+(p-1) = _; omega
    rw [ha] at hh ⊢
    rw [Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_lt (by decide : 2-1 < 2), Nat.mul_zero]
    omega
  · have h2 := hp.two_le
    have h3 : ¬ 2 ∣ n := fun h' => by
      have hh : p ≤ 2 := Nat.minFac_le_of_dvd (by decide) h'
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd h3] at he ⊢
    have te : t%2 = 0 := by change (c+(p-1))%2 = 0; omega
    rw [Nat.zero_sub, Nat.zero_add, Nat.add_mod, Nat.mul_mod, te, Nat.zero_mul]

/-- At an odd least divisor the new exponent is even. At 2 the increase of C
balances the removal of one copy of 2. -/
theorem evenRun (n c : ℕ) (hn : 0 < n) (he : (c+n.factorization 2)%2 = 0) :
    finish n c%2 = 0 := by
  induction n, c using finish.induct with
  | case2 n c h =>
    rw [finish, dite_eq_right h]
    rw [Nat.factorization_eq_zero_of_lt (show n < 2 by omega)] at he
    exact he
  | case1 n c h p t ih =>
    rw [finish, dite_eq_left h]
    have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have hd : p ∣ n := Nat.minFac_dvd n
    have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hr := Nat.pow_pos (n:=t) (Nat.sub_pos_of_lt hp.one_lt)
    exact ih (Nat.mul_pos hq hr) (parityStep h he)

theorem secondEven : after 52969 1 % 2 = 0 := by
  change finish (finish 52969 0) 1 % 2 = 0
  rw [second]
  have hm := residueM
  change finish M 10 % 2 = 0
  apply evenRun _ _ (by omega)
  rw [Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ M by omega)]

/-- Second round: a uniform bound that uses the odd cofactor. -/
theorem secondScale (L : ℕ) (hL : 12*2^(L*L) < finish 52969 0) :
    2^L < after 52969 1 := by
  change 2^L < finish (finish 52969 0) 1
  rw [second]
  apply oddLower M 10 L (by have := residueM; omega) (by decide)
  have h := feedback1440
  unfold M
  omega

/-! ## An odd divisor survives the second round -/

def HasOdd (b n : ℕ) : Prop := ∃ d : ℕ, b ≤ d ∧ d%2 = 1 ∧ d ∣ n

theorem fermatIndex (p k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (he : p-1 = 2^k) :
    2 ≤ k ∧ k%2 = 0 := by
  constructor
  · by_contra h
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show k < 2 by omega)
    omega
  · by_contra h
    have h2 : 2^k % 3 = 2 := by
      rw [show k = 2*(k/2)+1 by omega, Nat.pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod,
        show 2^2%3 = 1 by decide, one_pow]
      decide
    have hd : 3 ∣ p := by omega
    have := hp.eq_one_or_self_of_dvd 3 hd
    omega

theorem fermatOutput (p c k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (he : p-1 = 2^k) :
    HasOdd 3 (finish p c) := by
  obtain ⟨hk, heven⟩ := fermatIndex p k hp h5 he
  rw [prime hp, he, ← pow_mul, power Nat.prime_two, two]
  refine ⟨k+1, by omega, by omega, c+2^k, ?_⟩
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem oddSurvives (n c : ℕ) (hn : 0 < n) (he : (c+n.factorization 2)%2 = 0)
    (hw : HasOdd 5 n) : HasOdd 3 (finish n c) := by
  induction n, c using finish.induct with
  | case2 n c h =>
    obtain ⟨d, h5, _, hd⟩ := hw
    have := Nat.le_of_dvd hn hd
    omega
  | case1 n c h p t ih =>
    have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have hd : p ∣ n := Nat.minFac_dvd n
    have hq := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hr := Nat.pow_pos (n:=t) (Nat.sub_pos_of_lt hp.one_lt)
    have ee := parityStep h he
    have cont (hw' : HasOdd 5 (n/p*(p-1)^t)) : HasOdd 3 (finish n c) := by
      rw [finish, dite_eq_left h]
      exact ih (Nat.mul_pos hq hr) ee hw'
    by_cases h5 : 5 ≤ n/p
    · rcases hp.eq_two_or_odd with e|e
      · obtain ⟨d, h5d, hod, hdd⟩ := hw
        have dg : d ∣ n/p := by
          obtain ⟨z, hz⟩ := hdd
          have zz : 2 ∣ z := by
            have h2 := Nat.mod_eq_zero_of_dvd hd
            rw [e, hz, Nat.mul_mod, hod, Nat.one_mul, Nat.mod_mod] at h2
            exact Nat.dvd_of_mod_eq_zero h2
          rw [e, hz, Nat.mul_div_assoc _ zz]
          exact Nat.dvd_mul_right _ _
        exact cont ⟨d, h5d, hod, dvd_mul_of_dvd_left dg _⟩
      · have ho : n/p%2 = 1 := by
          by_contra t'
          have d2 : 2 ∣ n/p := by omega
          have e2 : p ≤ 2 := Nat.minFac_le_of_dvd (by decide) (dvd_trans d2 (Nat.div_dvd_of_dvd hd))
          have := hp.two_le
          omega
        exact cont ⟨n/p, h5, ho, Nat.dvd_mul_right _ _⟩
    obtain ⟨d, h5d, hod, hdd⟩ := hw
    have nd := Nat.le_of_dvd hn hdd
    have mul := Nat.mul_div_cancel' hd
    have h2 := hp.two_le
    have d3 : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
      have := hp.eq_two_or_odd; omega
    rcases d3 with e|e|e
    · rw [e] at mul h5
      obtain ⟨z, hz⟩ := hdd
      have hz1 : 1 ≤ z := by by_contra u; rw [show z = 0 by omega, Nat.mul_zero] at hz; omega
      have hz2 : z < 2 := by
        by_contra u
        have := Nat.mul_le_mul_left d (show 2 ≤ z by omega)
        omega
      rw [show z=1 by omega, Nat.mul_one] at hz
      omega
    · have h3 : n = 9 := by
        have hh : ¬2 ∣ n := fun he' => by
          have he2 : p ≤ 2 := Nat.minFac_le_of_dvd (by decide) he'; omega
        rw [e] at mul h5
        omega
      have hc : c%2 = 0 := by
        rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ n by omega)] at he
        exact he
      rw [h3, show 9 = 3^2 by rfl, power Nat.prime_three]
      have hy := three 2 c
      exact ⟨c+3, by omega, by omega, 4, by omega⟩
    · have eq : n/p = 1 := by
        by_contra u
        have hl : p ≤ n/p := Nat.minFac_le_of_dvd (by omega) (Nat.div_dvd_of_dvd hd)
        omega
      rw [eq, Nat.mul_one] at mul
      obtain ⟨k, m, ho, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show p-1 ≠ 0 by omega)
      by_cases m1 : m = 1
      · rw [m1, Nat.mul_one] at hm
        rw [← mul]
        exact fermatOutput _ _ k hp e hm
      have ht : 2 ≤ t := by change 2 ≤ c+(p-1); omega
      have hx := Nat.odd_iff.mp ho
      have hm3 : 3 ≤ m := by omega
      have hl := (Nat.pow_le_pow_left hm3 2).trans (Nat.pow_le_pow_right (by omega) ht)
      apply cont
      rw [hm, Nat.mul_pow]
      exact ⟨m^t, by omega, Nat.odd_iff.mp ho.pow, dvd_mul_of_dvd_right (Nat.dvd_mul_left _ _) _⟩

theorem secondOdd : HasOdd 3 (after 52969 1) := by
  change HasOdd 3 (finish (finish 52969 0) 1)
  rw [second]
  change HasOdd 3 (finish M 10)
  have hm := residueM
  apply oddSurvives M 10 (by omega)
  · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ M by omega)]
  · exact ⟨M, by omega, by omega, Nat.dvd_refl _⟩

theorem secondNotPow (k : ℕ) : after 52969 1 ≠ 2^k := by
  intro h
  obtain ⟨d, h3, ho, hd⟩ := secondOdd
  rw [h] at hd
  obtain ⟨i, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  cases i with
  | zero => rw [pow_zero] at he; omega
  | succ j => rw [pow_succ] at he; omega

/-- The first third-round test is a hit and at least one odd hit must follow. -/
theorem thirdDecomposition : ∃ k d : ℕ, 1 ≤ k ∧ 3 ≤ d ∧ d%2 = 1 ∧
    after 52969 1 = 2^k*d ∧ after 52969 2 = finish d (k+1) := by
  have hp : 0 < after 52969 1 := by
    by_contra h
    have hl := secondScale 0 (by have := feedback1440; rw [show 0*0 = 0 by rfl, pow_zero]; omega)
    omega
  obtain ⟨k, d, ho, eq⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have he := Nat.odd_iff.mp ho
  have hd : 3 ≤ d := by
    by_contra h
    rw [show d = 1 by omega, Nat.mul_one] at eq
    exact secondNotPow _ eq
  have hk : 1 ≤ k := by
    by_contra h
    rw [show k = 0 by omega, pow_zero, Nat.one_mul] at eq
    have := secondEven
    omega
  refine ⟨k, d, hk, hd, he, eq, ?_⟩
  change finish (after 52969 1) 1 = _
  rw [eq, split (by omega : 0 < d) (Nat.minFac_prime (by omega : d ≠ 1)).two_le _ _
     (fun q h hq => Nat.le_of_dvd (by decide : 0 < 2) (h.dvd_of_dvd_pow hq)) (Nat.two_pow_pos k),
     power Nat.prime_two, two, Nat.add_comm 1]

theorem sharpThree : finish 3 2 = 2^3 := (low 2).1

theorem sharpNine : finish 9 1 = 2^4 := by
  rw [show 9 = 3^2 by rfl, power Nat.prime_three]
  have := three 2 1
  omega

/-! ## Counterfamily for a residue-only argument -/

def control (r : ℕ) := 37^(4*r+1)

theorem controlResidue (r : ℕ) : control r %120 = 37 := by
  unfold control
  rw [Nat.pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, show 37^4%120 = 1 by decide, one_pow]
  decide

theorem controlLarge (r : ℕ) : r < control r := by
  exact lt_of_le_of_lt (by omega : r ≤ 4*r+1) (Nat.lt_pow_self (by decide : 1 < 37))

theorem controlPrime (r p : ℕ) (hp : p.Prime) (hd : p ∣ control r) : p = 37 := by
  have h37 : Nat.Prime 37 := Nat.prime_def_lt.mpr (by decide)
  have ht := hp.dvd_of_dvd_pow (show p ∣ 37^(4*r+1) from hd)
  exact ((h37.dvd_iff_eq hp.ne_one).mp ht).symm

theorem action37 (x : ℕ) :
    finish 37 x + 4 = (3*(x+36)+4)*2^(2*(x+36)) := by
  have h37 : Nat.Prime 37 := Nat.prime_def_lt.mpr (by decide)
  rw [prime h37, show 37-1 = (2*3)^2 by decide, ← pow_mul, pair Nat.prime_two Nat.prime_three (by decide), two, three]
  change (x+36+2*(x+36)+4)*2^(2*(x+36)) = _
  rw [show x+36+2*(x+36) = 3*(x+36) by omega]

/-- With only copies of 37, a tower whose height is linear in the
multiplicity bounds the entire second round. -/
theorem up37 (x y : ℕ) (h : x ≤ y) (hy : 10 ≤ y) : finish 37 x ≤ E (E y) := by
  have h1 : 5*(y+46) < E y := by
    clear h
    induction y, hy using Nat.le_induction with
    | base => exact (show 5*(10+46) < 3^10 by decide)
    | succ k h' ih =>
      unfold E at *
      rw [pow_succ]
      omega
  calc
    _ ≤ finish 37 x + 4 := Nat.le_add_right _ _
    _ = (3*(x+36)+4)*2^(2*(x+36)) := action37 x
    _ ≤ 3^(3*(x+36)+4)*3^(2*(x+36)) := Nat.mul_le_mul (Nat.lt_pow_self (by decide)).le
         (Nat.pow_le_pow_left (by decide) _)
    _ = E (3*(x+36)+4+2*(x+36)) := (Nat.pow_add _ _ _).symm
    _ ≤ E (E y) := exp_m.monotone (by omega)

theorem controlBound (r : ℕ) : finish (12*control r) 1 ≤ T (8*r+5) := by
  have h : (12*control r)%72 = 12 := by
    have := controlResidue r
    omega
  have hu (i : ℕ) : (finish 37)^[i] 10 ≤ T (2*i+3) := by
    induction i with
    | zero => exact (show 10 ≤ 3^27 by decide)
    | succ i ih =>
      rw [Function.iterate_succ_apply', show 2*i.succ+3 = 2*i+3+1+1 by omega, Tstep, Tstep]
      exact up37 _ _ ih (le_trans (by exact (show 10 ≤ 3^27 by decide) : 10 ≤ T 3)
        (tm.monotone (by omega)))
  rw [(secondAux _ h).2, Nat.mul_div_cancel_left _ (by decide : 0 < 12), control,
    power (show Nat.Prime 37 from Nat.prime_def_lt.mpr (by decide)), show 8*r+5 = 2*(4*r+1)+3 by omega]
  exact hu _

/-- Strict increase in the argument for hyperoperations at and above exponentiation. -/
theorem hyperMono (s : ℕ) : StrictMono (hyperoperation (s+3) 3) := by
  induction s with
  | zero =>
    change StrictMono (hyperoperation 3 3)
    intro x y h
    rw [hyperoperation_three, hyperoperation_three]
    exact Nat.pow_lt_pow_right (by decide) h
  | succ s ih =>
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hyperoperation_recursion (s+3)]
    have hh := grows ih 0 (hyperoperation (s+4) 3 n)
    rw [hyperoperation_ge_three_eq_one, Nat.zero_add, Nat.add_comm] at hh
    exact hh

theorem hyperOne (s : ℕ) : hyperoperation (s+3) 3 1 = 3 := by
  induction s with
  | zero => exact (hyperoperation_three _ _).trans (by decide)
  | succ s ih => rw [show s.succ+3 = s+3+1 by omega, hyperoperation_recursion, hyperoperation_ge_three_eq_one (s+1)]; exact ih

theorem hyperTwo (s : ℕ) : hyperoperation (s+4) 3 2 = hyperoperation (s+3) 3 3 := by
  rw [hyperoperation_recursion (s+3) 3 1, hyperOne (s+1)]

theorem hyperLevel : StrictMono (fun s => hyperoperation (s+3) 3 3) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change hyperoperation (n+3) 3 3 < hyperoperation (n+4) 3 3
  rw [← hyperTwo n]
  exact hyperMono (n+1) (by decide : 2 < 3)

theorem room : P (P 4) < graham 2 := by
  have e1 : 4 < P 3 := by
    rw [threeP]
    exact lt_of_lt_of_le (by exact (show 4 < 3^27 by decide) : 4 < T 3) (tm.id_le _)
  have e2 : P 4 < graham 1 := by rw [g1]; exact pm e1
  have e3 : 4 < graham 1 := lt_trans e1 (lt_trans (pm (by decide : 3 < 4)) e2)
  have h4' : hyperoperation 6 3 4 = P (graham 1) := by
    rw [hyperoperation_recursion 5 3 3, h5]; rfl
  have h5' : hyperoperation 7 3 3 = hyperoperation 6 3 (graham 1) := by
    rw [hyperoperation_recursion 6 3 2, hyperTwo 3]; rfl
  have h6 : hyperoperation 7 3 3 ≤ graham 2 := by
    have h := hyperLevel.monotone (by omega : 4 ≤ graham 1 - 1)
    change hyperoperation 7 3 3 ≤ hyperoperation (graham 1 - 1 + 3) 3 3 at h
    rw [show graham 1 - 1 + 3 = graham 1 + 2 by omega] at h
    exact h
  exact (pm e2).trans_le (h4'.symm.le.trans ((hyperMono 3 e3).le.trans (h5'.symm.le.trans h6)))

theorem controlWindow (r : ℕ) (hr : 5 ≤ r) :
    r < 12 * control r ∧ 12 * control r < T (T r) ∧ finish (12*control r) 1 < T (T r) := by
  have u : 16*r+7 < E r := by
    induction r, hr using Nat.le_induction with
    | base => exact (show 16*5+7 < 3^5 by decide)
    | succ r h ih => unfold E at *; rw [Nat.pow_succ]; omega
  have v : 16*r+7 < T r := u.trans_le (te r)
  refine ⟨(controlLarge r).trans_le (Nat.le_mul_of_pos_left _ (by decide : 0 < 12)), ?_,
    (controlBound r).trans_lt (tm (by omega))⟩
  calc
    _ ≤ 3^3 * (3^4)^(4*r+1) := Nat.mul_le_mul (by decide : 12 ≤ 3^3)
      (Nat.pow_le_pow_left (by decide : 37 ≤ 3^4) _)
    _ = E (16*r+7) := by rw [← Nat.pow_mul, ← Nat.pow_add, show 3+4*(4*r+1) = 16*r+7 by omega]; rfl
    _ < T (T r) := (exp_m v).trans_le (te _)

theorem sameWindow :
    let r := P (U+46)
    let w := P (4*(U+46))
    let a := 12 * control r
    graham 1 < r ∧ r ≤ finish 52969 0 ∧ finish 52969 0 ≤ w ∧
    r < a ∧ a < w ∧ a%1440 = 444 ∧ finish a 1 < w ∧ w < graham 2 := by
  intro r w a
  have rg : graham 1 < r := horizon_large.trans (pm (by omega : U+44 < U+46))
  have hw : w < graham 2 := (pm (capC _ capB)).trans room
  have hr : 5 ≤ r := le_trans (by omega : 5 ≤ U+46) (pm.id_le _)
  have ub : T (T r) < w := by
    change T (T (P (U+46))) < P (4*(U+46))
    rw [← Pstep, ← Pstep]
    exact pm (by omega)
  obtain ⟨h1, h2, h3⟩ := controlWindow r hr
  have eq : finish 52969 0 = finish 47 U := first
  have h4 : a%1440 = 444 := by
    change 12*control r %1440 = 444
    have := controlResidue r
    omega
  exact ⟨rg, (h47 U).trans_eq eq.symm, eq.le.trans (up47 U), h1, h2.trans ub, h4, h3.trans ub, hw⟩

/-! ## Information retained by the last two applications of the 11 action -/

theorem lastTwo : ∃ y : ℕ, finish 52969 0 = finish 11 (finish 11 y) ∧ y%2 = 0 := by
  rw [first, high p47 p23 (by decide), Function.iterate_succ_apply']
  suffices hh : ∀ a : ℕ, ∃ y : ℕ, finish 23 a = finish 11 (finish 11 y) ∧ y%2 = 0 from hh _
  intro a
  rw [high p23 Nat.prime_eleven (by decide)]
  refine ⟨(finish 11)^[a+20] (2*(a+22)), ?_, ?_⟩
  · exact (Function.iterate_succ_apply' (finish 11) (a+21) _).trans
      (congrArg (finish 11) (Function.iterate_succ_apply' (finish 11) (a+20) _))
  · have ht : (finish 11)^[a+20] (2*(a+22))%8 = 4 := (strideIter (a+18) (2*(a+22)) (by omega)).1
    omega

theorem tailIdentity : ∃ z : ℕ, z%9 = 3 ∧ 2*M+1 = (z+13)*3^(z+9) ∧
    (2*M+1).factorization 3 = z+9 := by
  obtain ⟨y, h, hy⟩ := lastTwo
  let z := finish 11 y
  have hz : z%9 = 3 := (stride y hy).2.2.2
  have hv : finish 52969 0 = 12*M := by
    unfold M
    have := firstMod
    omega
  have he : 2*M+1 = (z+13)*3^(z+9) := by
    have h11 := eleven z
    rw [show 2*(z+10)+6 = 2*(z+13) by omega, show z+10 = (z+9)+1 by omega,
      Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_assoc 2 (z+13)] at h11
    have h' : finish 52969 0 = finish 11 z := h
    omega
  refine ⟨z, hz, he, ?_⟩
  rw [he, Nat.factorization_mul (by omega : z+13 ≠ 0) (Nat.pow_pos (n:=z+9) (by decide : 0 < 3)).ne',
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ z+13 by omega),
      Nat.zero_add, Nat.mul_one]

theorem tailMod : M%9 = 4 := by
  obtain ⟨z, _, h, _⟩ := tailIdentity
  rw [show z+9 = z+7+2 by omega, pow_add, ← Nat.mul_assoc] at h
  omega

theorem residue360 : M%360 = 157 := by
  have ha := residueM
  have hb := tailMod
  have h1 := Nat.mod_add_div M 120
  have h2 := Nat.mod_add_div M 9
  rw [ha] at h1
  rw [hb] at h2
  clear ha hb
  have hx : M + 360*(2*(M/9)) = 157 + 360*(27*(M/120)+7) := by omega
  have he := congrArg (fun k : ℕ => k%360) hx
  simpa only [Nat.add_mul_mod_self_left, show 157%360 = 157 by decide] using he

theorem exclude37 (i : ℕ) : M ≠ 37^i := by
  intro h
  have hm := tailMod
  rw [h, Nat.pow_mod, show 37%9 = 1 by decide, one_pow] at hm
  exact (by decide : ¬ 1%9 = 4) hm

def refinedControl (r : ℕ) := 13^4*control r

theorem refinedResidue (r : ℕ) : refinedControl r %360 = 157 := by
  unfold refinedControl control
  rw [Nat.pow_succ 37, pow_mul, Nat.mul_mod, Nat.mul_mod _ 37, Nat.pow_mod (37^4),
    show 37^4%360 = 1 by decide, one_pow]
  decide

theorem refinedPrimes (r p : ℕ) (hp : p.Prime) (hd : p ∣ refinedControl r) : p = 13 ∨ p = 37 := by
  have h13 : Nat.Prime 13 := Nat.prime_def_lt.mpr (by decide)
  rcases hp.dvd_mul.mp (show p ∣ 13^4*control r from hd) with h|h
  · exact Or.inl ((h13.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow h)).symm
  · exact Or.inr (controlPrime r p hp h)

/-- Directly expose the residue of the complete first-round result. -/
theorem feedback4320 : finish 52969 0 % 4320 = 1884 := by
  have h : finish 52969 0 = 12*M := by unfold M; have := firstMod; omega
  rw [h]
  have hx := Nat.mod_add_div M 360
  rw [residue360] at hx
  rw [← hx, Nat.mul_add, ← Nat.mul_assoc, show 12*360 = 4320 by rfl, Nat.add_mul_mod_self_left]

/-! ## A single control meeting both the refined residue and size constraints -/

theorem p13 : Nat.Prime 13 := Nat.prime_def_lt.mpr (by decide)
theorem p37 : Nat.Prime 37 := Nat.prime_def_lt.mpr (by decide)

theorem action13 (x : ℕ) : finish 13 x + 4 = (3*(x+12)+4)*2^(x+12) := by
  rw [prime p13, show 13-1 = 2^2 * 3 by decide, Nat.mul_pow, ← pow_mul]
  let n := x+12
  have h : 2 ≤ (3^n).minFac := (Nat.minFac_prime
    (Nat.one_lt_pow (by unfold n; omega : n ≠ 0) (by decide : 1 < 3)).ne').two_le
  change finish (2^(2*n)*3^n) n + 4 = (3*n+4)*2^n
  rw [split (Nat.pow_pos (by decide : 0 < 3)) h _ _
    (fun _ hq hq' => Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow hq'))
    (Nat.two_pow_pos _), power Nat.prime_two, power Nat.prime_three, two, three,
    show n+2*n = 3*n by omega]

theorem stepControl (x y : ℕ) (h : x ≤ y) : finish 13 x ≤ finish 37 y := by
  suffices hh : finish 13 x + 4 ≤ finish 37 y + 4 from Nat.le_of_add_le_add_right hh
  rw [action13, action37]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem mono37 : Monotone (finish 37) := by
  intro x y h
  suffices hh : finish 37 x + 4 ≤ finish 37 y + 4 from Nat.le_of_add_le_add_right hh
  rw [action37, action37]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem refinedBound (r : ℕ) :
    finish (12*refinedControl r) 1 ≤ finish (12*control (r+1)) 1 := by
  have h : (12*refinedControl r)%72 = 12 := by have := refinedResidue r; omega
  have h' : (12*control (r+1))%72 = 12 := by have := controlResidue (r+1); omega
  have h37 : 1 < control r := Nat.one_lt_pow (by omega : 4*r+1 ≠ 0) p37.one_lt
  have h13 : 13 ≤ (control r).minFac := by
    have eq := controlPrime r _ (Nat.minFac_prime h37.ne') (Nat.minFac_dvd _)
    rw [eq]; decide
  have ht : (finish 13)^[4] 10 ≤ (finish 37)^[4] 10 := by
    iterate 4 rw [Function.iterate_succ_apply' (finish 13), Function.iterate_succ_apply' (finish 37)]
    exact stepControl _ _ (stepControl _ _ (stepControl _ _ (stepControl _ _ le_rfl)))
  rw [(secondAux _ h).2, (secondAux _ h').2, Nat.mul_div_cancel_left _ (by decide : 0 < 12),
      Nat.mul_div_cancel_left _ (by decide : 0 < 12), refinedControl,
      split (by omega : 0 < control r) h13 _ _
        (fun _ hq hq' => Nat.le_of_dvd p13.pos (hq.dvd_of_dvd_pow hq')) (Nat.pow_pos p13.pos),
      power p13, control, control, power p37, power p37, show 4*(r+1)+1 = (4*r+1)+4 by omega,
      Function.iterate_add_apply (finish 37) (4*r+1) 4]
  exact mono37.iterate (4*r+1) ht

theorem refinedWindow (r : ℕ) (hr : 5 ≤ r) : r < 12*refinedControl r ∧
    12*refinedControl r < T (T r) ∧ finish (12*refinedControl r) 1 < T (T r) := by
  have u : 16*r+16 < E r := by
    induction r, hr using Nat.le_induction with
    | base => exact (show 16*5+16 < 3^5 by decide)
    | succ r h ih => unfold E at *; rw [Nat.pow_succ]; omega
  have v : 16*r+16 < T r := u.trans_le (te r)
  have h1 : r < 12*refinedControl r := (controlLarge r).trans_le
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 13^4)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 12)))
  refine ⟨h1, ?_, ((refinedBound r).trans (controlBound (r+1))).trans_lt (tm (by omega))⟩
  calc
    _ = (12*13^4)*37^(4*r+1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ 3^12 * (3^4)^(4*r+1) := Nat.mul_le_mul (by decide : 12*13^4 ≤ 3^12)
      (Nat.pow_le_pow_left (by decide : 37 ≤ 3^4) _)
    _ = E (16*r+16) := by rw [← Nat.pow_mul, ← Nat.pow_add, show 12+4*(4*r+1) = 16*r+16 by omega]; rfl
    _ < T (T r) := (exp_m v).trans_le (te _)

theorem sameRefinedWindow :
    let r := P (U+46)
    let w := P (4*(U+46))
    let a := 12 * refinedControl r
    graham 1 < r ∧ r ≤ finish 52969 0 ∧ finish 52969 0 ≤ w ∧
    r < a ∧ a < w ∧ a%4320 = 1884 ∧ finish a 1 < w ∧ w < graham 2 := by
  intro r w a
  have rg : graham 1 < r := horizon_large.trans (pm (by omega : U+44 < U+46))
  have hw : w < graham 2 := (pm (capC _ capB)).trans room
  have hr : 5 ≤ r := le_trans (by omega : 5 ≤ U+46) (pm.id_le _)
  have ub : T (T r) < w := by
    change T (T (P (U+46))) < P (4*(U+46))
    rw [← Pstep, ← Pstep]
    exact pm (by omega)
  obtain ⟨h1, h2, h3⟩ := refinedWindow r hr
  have eq : finish 52969 0 = finish 47 U := first
  have h4 : a%4320 = 1884 := by
    change 12*refinedControl r %4320 = 1884
    have := refinedResidue r
    omega
  exact ⟨rg, (h47 U).trans_eq eq.symm, eq.le.trans (up47 U), h1, h2.trans ub, h4, h3.trans ub, hw⟩

end Googology.PFR
