module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Googology.PFR

/-! ## One predecessor copy per prime occurrence, stopping at two and three -/

/-- n is the product at the roots. A and B count terminal twos and threes;
V counts expanded nodes. K bounds arity within trees, D bounds their height. -/
inductive FactorForest (K : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | empty {D : ℕ} : FactorForest K D 1 0 0 0 0
  | two {D : ℕ} : FactorForest K D 2 1 1 0 0
  | three {D : ℕ} : FactorForest K D 3 1 0 1 0
  | join {D n m i j A B C F V W : ℕ} :
      FactorForest K D n i A B V → FactorForest K D m j C F W →
      FactorForest K D (n*m) (i+j) (A+C) (B+F) (V+W)
  | step {D p i A B V : ℕ} : p.Prime → 3 < p → i ≤ K →
      FactorForest K D (p-1) i A B V → FactorForest K (D+1) p 1 A B (V+1)

theorem forestBounds {K D n i A B V : ℕ} (f : FactorForest K D n i A B V) :
    0 < n ∧ 2^A*3^B ≤ n ∧ 4^V*n ≤ 5^V*(2^A*3^B) := by
  induction f with
  | empty => decide
  | two => decide
  | three => decide
  | @join D n m i j A B C F V W _ _ hn hm =>
    have he : 2^(A+C)*3^(B+F) = 2^A*3^B*(2^C*3^F) := by rw [pow_add,pow_add];ring
    rw [he]
    refine ⟨Nat.mul_pos hn.1 hm.1,Nat.mul_le_mul hn.2.1 hm.2.1,?_⟩
    calc
      _ = 4^V*n*(4^W*m) := by rw [pow_add];ring
      _ ≤ 5^V*(2^A*3^B)*(5^W*(2^C*3^F)) := Nat.mul_le_mul hn.2.2 hm.2.2
      _ = _ := by rw [pow_add];ring
  | @step D p i A B V hp hl _ _ ih =>
    have h5 : p ≠ 4 := by intro e;subst p;exact (by decide : ¬ Nat.Prime 4) hp
    refine ⟨hp.pos,ih.2.1.trans (Nat.sub_le _ _),?_⟩
    calc
      _ = 4^V*(4*p) := by rw [pow_succ,Nat.mul_assoc]
      _ ≤ 4^V*(5*(p-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 5*(4^V*(p-1)) := by ring
      _ ≤ 5*(5^V*(2^A*3^B)) := Nat.mul_le_mul_left 5 ih.2.2
      _ = _ := by rw [pow_succ];ring

theorem expandedForestCapacity {K D n i A B V : ℕ} (f : FactorForest K D n i A B V) (hk : 0 < K) :
    A+B ≤ i*K^D := by
  induction f with
  | empty => simp
  | @two D | @three D => simpa using (show 1 ≤ K^D from Nat.pow_pos hk)
  | @join D n m i j A B C F V W _ _ hn hm => rw [Nat.add_mul];omega
  | @step D p i A B V _ _ hi _ ih =>
    rw [Nat.one_mul,pow_succ',Nat.mul_comm K]
    exact ih.trans (by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ hi)

theorem forestTwos {K D n i A B V : ℕ} (f : FactorForest K D n i A B V) :
    n.factorization 2 + V ≤ A := by
  induction f with
  | empty => simp
  | two => rw [Nat.prime_two.factorization_self]
  | three => rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]
  | @join D n m i j A B C F V W f g hn hm =>
    rw [Nat.factorization_mul (forestBounds f).1.ne' (forestBounds g).1.ne',Finsupp.add_apply]
    omega
  | @step D p i A B V hp hl _ _ ih =>
    have ho := hp.odd_of_ne_two (by omega)
    have he : 2 ∣ p-1 := by obtain ⟨k,hk⟩ := ho;exact ⟨k,by omega⟩
    have ha := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p-1 ≠ 0)).mp he
    have hb : ¬ 2 ∣ p := by obtain ⟨k,hk⟩ := ho;omega
    rw [Nat.factorization_eq_zero_of_not_dvd hb];omega

theorem forestSandwich {K D n i A B V : ℕ} (f : FactorForest K D n i A B V) :
    2^(A+B) ≤ n ∧ n ≤ 3^(A+B) := by
  obtain ⟨_,hl,hu⟩ := forestBounds f
  have hv : V ≤ A := (Nat.le_add_left _ _).trans (forestTwos f)
  rw [pow_add,pow_add]
  refine ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)).trans hl,?_⟩
  have he : 5^V*2^A ≤ 4^V*3^A := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hv
    rw [hj,pow_add,pow_add,← Nat.mul_assoc,← Nat.mul_assoc,← mul_pow,← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  rw [← Nat.mul_assoc] at hu
  exact Nat.le_of_mul_le_mul_left (hu.trans (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ he))
    (Nat.pow_pos (by decide))

theorem forestSeedLeaves {K D n i A B V u : ℕ} (f : FactorForest K D n i A B V)
    (he : n+6 = 3^u*(2*u+6)) (hu : 0 < u) : u + Nat.log 3 (2*u+6) ≤ A+B := by
  have ht := (forestSandwich f).2
  have h0 : 3 ≤ 3^u := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) hu)
  have h1 := Nat.pow_log_le_self 3 (by omega : 2*u+6 ≠ 0)
  have h2 : 3^(u+Nat.log 3 (2*u+6)) ≤ n+6 := by rw [he,pow_add];exact Nat.mul_le_mul_left _ h1
  have h3 := Nat.mul_le_mul_left (3^u) (by omega : 8 ≤ 2*u+6)
  by_contra! h
  have h4 := Nat.pow_le_pow_right (by decide : 0 < 3) (show A+B+1 ≤ _ from h)
  rw [pow_succ] at h4
  omega

def smallLeaves (n : ℕ) := n.factorization 2 + n.factorization 3

def liveRoots (n : ℕ) := n.primeFactorsList.length - smallLeaves n

/-- The value of one downward path, with an optional stop at any position. -/
inductive ForestSpine : ℕ → ℕ → ℕ → Prop where
  | stop {D n : ℕ} : ForestSpine D n (smallLeaves n)
  | next {D n p y : ℕ} : p.Prime → 3 < p → p ∣ n → ForestSpine D (p-1) y →
      ForestSpine (D+1) n (smallLeaves n + liveRoots n*y)

theorem forestArity {K D n i A B V : ℕ} (f : FactorForest K D n i A B V) :
    n.primeFactorsList.length = i := by
  induction f with
  | empty => simp
  | two => simp
  | three => rw [Nat.primeFactorsList_prime Nat.prime_three];rfl
  | join f g ih ij =>
    rw [(Nat.perm_primeFactorsList_mul (forestBounds f).1.ne' (forestBounds g).1.ne').length_eq,
      List.length_append,ih,ij]
  | step hp _ _ _ _ => rw [Nat.primeFactorsList_prime hp];rfl

theorem forestSmallMul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    smallLeaves (n*m) = smallLeaves n + smallLeaves m := by
  unfold smallLeaves
  rw [Nat.factorization_mul hn.ne' hm.ne',Finsupp.add_apply,Finsupp.add_apply];omega

theorem forestSmallPrime {p : ℕ} (hp : p.Prime) (hh : 3 < p) : smallLeaves p = 0 := by
  have h2 : ¬2 ∣ p := fun h => by rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have h3 : ¬3 ∣ p := fun h => by rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  unfold smallLeaves
  rw [Nat.factorization_eq_zero_of_not_dvd h2,Nat.factorization_eq_zero_of_not_dvd h3]

theorem forestSmallTwo : smallLeaves 2 = 1 := by
  unfold smallLeaves
  rw [Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2)]

theorem forestSmallThree : smallLeaves 3 = 1 := by
  unfold smallLeaves
  rw [Nat.prime_three.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]

def forestTip (D n y : ℕ) : Prop :=
  y = 0 ∨ ∃ d p : ℕ, D = d+1 ∧ p.Prime ∧ 3 < p ∧ p ∣ n ∧ ForestSpine d (p-1) y

theorem forestTipSpine {D n y : ℕ} (h : forestTip D n y) :
    ForestSpine D n (smallLeaves n + liveRoots n*y) := by
  rcases h with rfl | ⟨d,p,rfl,hp,hl,hd,hs⟩
  · rw [Nat.mul_zero,Nat.add_zero];exact .stop
  exact .next hp hl hd hs

theorem forestTipLift {D n m y : ℕ} (hd : n ∣ m) (h : forestTip D n y) : forestTip D m y := by
  rcases h with h | ⟨d,p,he,hp,hl,hv,hs⟩
  · exact Or.inl h
  exact Or.inr ⟨d,p,he,hp,hl,hv.trans hd,hs⟩

theorem forestTipExists {K D n i A B V : ℕ} (f : FactorForest K D n i A B V) :
    smallLeaves n ≤ i ∧ ∃ y, forestTip D n y ∧ A+B ≤ smallLeaves n + (i-smallLeaves n)*y := by
  induction f with
  | empty =>
    have he : smallLeaves 1 = 0 := by simp [smallLeaves]
    exact ⟨he.le,0,Or.inl rfl,by omega⟩
  | two => exact ⟨forestSmallTwo.le,0,Or.inl rfl,by rw [forestSmallTwo]⟩
  | three => exact ⟨forestSmallThree.le,0,Or.inl rfl,by rw [forestSmallThree]⟩
  | @join D n m i j A B C F V W f g ih ij =>
    obtain ⟨h1,y,hy,ha⟩ := ih
    obtain ⟨h2,z,hz,hb⟩ := ij
    have hs := forestSmallMul (forestBounds f).1 (forestBounds g).1
    have ht : forestTip D (n*m) (max y z) := by
      rcases le_total y z with h | h
      · rw [max_eq_right h];exact forestTipLift (dvd_mul_left _ _) hz
      · rw [max_eq_left h];exact forestTipLift (dvd_mul_right _ _) hy
    refine ⟨by omega,max y z,ht,?_⟩
    rw [hs,show i+j-(smallLeaves n+smallLeaves m) = i-smallLeaves n+(j-smallLeaves m) by omega,
      Nat.add_mul]
    have := Nat.mul_le_mul_left (i-smallLeaves n) (le_max_left y z)
    have hh := Nat.mul_le_mul_left (j-smallLeaves m) (le_max_right y z)
    omega
  | @step D p i A B V hp hl _ f ih =>
    obtain ⟨_,y,hy,ha⟩ := ih
    have hs := forestTipSpine hy
    unfold liveRoots at hs
    rw [forestArity f] at hs
    rw [forestSmallPrime hp hl]
    refine ⟨by decide,_,Or.inr ⟨D,p,rfl,hp,hl,dvd_refl _,hs⟩,?_⟩
    simpa using ha

theorem forestSingleSpine {K D n i A B V : ℕ} (f : FactorForest K D n i A B V) :
    ∃ y, ForestSpine D n y ∧ A+B ≤ y := by
  obtain ⟨_,y,hy,hb⟩ := forestTipExists f
  refine ⟨_,forestTipSpine hy,?_⟩
  unfold liveRoots;rw [forestArity f];exact hb

theorem forestSeedSpine {K D n i A B V u : ℕ} (f : FactorForest K D n i A B V)
    (he : n+6 = 3^u*(2*u+6)) (hu : 0 < u) :
    ∃ y, ForestSpine D n y ∧ u + Nat.log 3 (2*u+6) ≤ y := by
  obtain ⟨y,hp,hh⟩ := forestSingleSpine f
  exact ⟨y,hp,(forestSeedLeaves f he hu).trans hh⟩

theorem forestSeedArity {K D n i A B V u : ℕ} (f : FactorForest K D n i A B V)
    (he : n+6 = 3^u*(2*u+6)) (hu : 0 < u) (hk : 0 < K) (hi : i ≤ K) :
    u + Nat.log 3 (2*u+6) ≤ K^(D+1) := by
  rw [pow_succ']
  exact ((forestSeedLeaves f he hu).trans (expandedForestCapacity f hk)).trans (Nat.mul_le_mul_right _ hi)

/-- Every child above three has a permitted next step. -/
def ForestAdmits (K : ℕ) : ℕ → ℕ → Prop
  | 0, n => ∀ p : ℕ, p.Prime → p ∣ n → 3 < p → False
  | D+1, n => ∀ p : ℕ, p.Prime → p ∣ n → 3 < p →
      (p-1).primeFactorsList.length ≤ K ∧ ForestAdmits K D (p-1)

theorem forestAssemble {K D : ℕ} (ps : List ℕ)
    (h : ∀ p ∈ ps, ∃ A B V, FactorForest K D p 1 A B V) :
    ∃ A B V, FactorForest K D ps.prod ps.length A B V := by
  induction ps with
  | nil => exact ⟨0,0,0,.empty⟩
  | cons p ps ih =>
    obtain ⟨A,B,V,hp⟩ := h p List.mem_cons_self
    obtain ⟨C,F,W,hs⟩ := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [List.length_cons,Nat.add_comm]
    exact ⟨_,_,_,.join hp hs⟩

theorem forestExists {K D n : ℕ} (hn : 0 < n) (ha : ForestAdmits K D n) :
    ∃ A B V, FactorForest K D n n.primeFactorsList.length A B V := by
  induction D generalizing n with
  | zero =>
    have ht (p : ℕ) (hm : p ∈ n.primeFactorsList) : ∃ A B V, FactorForest K 0 p 1 A B V := by
      obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hn.ne').mp hm
      have hl := hp.two_le
      by_cases he : p = 2
      · subst p;exact ⟨1,0,0,.two⟩
      by_cases he' : p = 3
      · subst p;exact ⟨0,1,0,.three⟩
      rw [ForestAdmits] at ha
      exact (ha p hp hd (by omega)).elim
    have hh := forestAssemble _ ht
    rw [Nat.prod_primeFactorsList hn.ne'] at hh
    exact hh
  | succ D ih =>
    have ht (p : ℕ) (hm : p ∈ n.primeFactorsList) : ∃ A B V, FactorForest K (D+1) p 1 A B V := by
      obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hn.ne').mp hm
      have hl := hp.two_le
      by_cases he : p = 2
      · subst p;exact ⟨1,0,0,.two⟩
      by_cases he' : p = 3
      · subst p;exact ⟨0,1,0,.three⟩
      rw [ForestAdmits] at ha
      obtain ⟨hk,hs⟩ := ha p hp hd (by omega)
      obtain ⟨A,B,V,hv⟩ := ih (by omega : 0 < p-1) hs
      exact ⟨_,_,_,.step hp (by omega) hk hv⟩
    have hh := forestAssemble _ ht
    rw [Nat.prod_primeFactorsList hn.ne'] at hh
    exact hh

theorem forestGainStep {p : ℕ} (hp : p.Prime) (hl : 3 < p) :
    9*p*2^((p-1).factorization 2) ≤ 7*(p-1)*3^((p-1).factorization 2) := by
  by_cases he : p = 5
  · subst p
    have h4 : (5-1 : ℕ).factorization 2 = 2 := Nat.factorization_pow_self (n:=2) Nat.prime_two
    rw [h4];decide
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := ho
  have hd : 2 ∣ p-1 := ⟨k,by omega⟩
  have ha := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p-1 ≠ 0)).mp hd
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ha
  rw [hj,pow_add,pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul (by simp;omega) (Nat.pow_le_pow_left (by decide) _)

theorem forestGain {K D n i A B V : ℕ} (f : FactorForest K D n i A B V) :
    9^V*n*3^(n.factorization 2) ≤ 7^V*3^(A+B)*2^(n.factorization 2) := by
  induction f with
  | empty => simp
  | two => rw [Nat.prime_two.factorization_self];decide
  | three => rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)];decide
  | @join D n m i j A B C F V W f g ih ij =>
    rw [Nat.factorization_mul (forestBounds f).1.ne' (forestBounds g).1.ne',Finsupp.add_apply]
    have hh := Nat.mul_le_mul ih ij
    rw [show A+C+(B+F) = A+B+(C+F) by omega]
    simp only [pow_add]
    convert hh using 1 <;> ring
  | @step D p i A B V hp hl _ _ ih =>
    have hb : ¬ 2 ∣ p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
    rw [Nat.factorization_eq_zero_of_not_dvd hb,pow_zero,pow_zero,Nat.mul_one,Nat.mul_one,
      pow_succ,pow_succ]
    let b := (p-1).factorization 2
    have hv := Nat.mul_le_mul (forestGainStep hp hl) ih
    have he : 0 < (p-1)*(2^b*3^b) := Nat.mul_pos (by omega) (Nat.mul_pos
      (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    apply Nat.le_of_mul_le_mul_right _ he
    unfold b
    convert hv using 1 <;> ring

theorem forestGainBlocks {V : ℕ} : 7^V*3^(8*(V/35)) ≤ 9^V := by
  have hh := Nat.pow_le_pow_left (by decide : 7^35*3^8 ≤ 9^35) (V/35)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at hh
  have he := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 7 ≤ 9) (V%35)) hh
  rw [← Nat.mul_assoc,← pow_add,← pow_add,Nat.mod_add_div] at he
  exact he

theorem forestSeedGain {K D n i A B V u : ℕ} (f : FactorForest K D n i A B V)
    (he : n+6 = 3^u*(2*u+6)) (hn : 5 ≤ n) (h2 : n.factorization 2 = 2) :
    u + Nat.log 3 (2*u+6) + 8*(V/35) ≤ A+B := by
  have ht := forestGain f
  rw [h2] at ht
  have h1 := Nat.pow_log_le_self 3 (by omega : 2*u+6 ≠ 0)
  have h3 : 3^(u+Nat.log 3 (2*u+6)) ≤ n+6 := by rw [he,pow_add];exact Nat.mul_le_mul_left _ h1
  let j := u+Nat.log 3 (2*u+6)
  let v := 8*(V/35)
  have hh : 3^j*2^2 ≤ n*3^2 := by unfold j;omega
  have hb : 7^V*3^(j+v)*2^2 ≤ 7^V*3^(A+B)*2^2 := by
    calc
      _ = 7^V*3^v*(3^j*2^2) := by rw [pow_add];ring
      _ ≤ 9^V*(n*3^2) := Nat.mul_le_mul forestGainBlocks hh
      _ ≤ _ := by rw [← Nat.mul_assoc];exact ht
  have hc := Nat.le_of_mul_le_mul_right hb (by decide : 0 < 2^2)
  have hd := Nat.le_of_mul_le_mul_left hc (Nat.pow_pos (by decide))
  by_contra! hbad
  exact (not_lt.mpr hd) (Nat.pow_lt_pow_right (by decide) hbad)

def AboveThreeCover (n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ∣ n → 3 < p → p ∈ s) ∧
  ∀ p ∈ s, ∀ q : ℕ, q.Prime → q ∣ p-1 → 3 < q → q ∈ s

theorem forestCover {K D n i A B V : ℕ} (f : FactorForest K D n i A B V) :
    ∃ s : Finset ℕ, AboveThreeCover n s ∧ s.card ≤ V := by
  have small (m : ℕ) (hm : 0 < m) (hl : m ≤ 3) : AboveThreeCover m ∅ := by
    refine ⟨?_,by simp⟩
    intro p _ hd hh
    have := Nat.le_of_dvd hm hd;omega
  induction f with
  | empty | two | three => exact ⟨∅,small _ (by decide) (by decide),by simp⟩
  | join _ _ ih ij =>
    obtain ⟨s,hs,h1⟩ := ih
    obtain ⟨t,ht,h2⟩ := ij
    refine ⟨s ∪ t,⟨?_,?_⟩,(Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)⟩
    · intro p hp hd hl
      apply Finset.mem_union.mpr
      exact (hp.dvd_mul.mp hd).imp (fun h => hs.1 p hp h hl) (fun h => ht.1 p hp h hl)
    · intro p hp q hq hd hl
      apply Finset.mem_union.mpr
      exact (Finset.mem_union.mp hp).imp (fun h => hs.2 p h q hq hd hl) (fun h => ht.2 p h q hq hd hl)
  | @step D p i A B V hp _ _ _ ih =>
    obtain ⟨s,hs,h1⟩ := ih
    refine ⟨insert p s,⟨?_,?_⟩,(Finset.card_insert_le _ _).trans (Nat.add_le_add_right h1 1)⟩
    · intro q _ hd hl
      rcases (Nat.dvd_prime hp).mp hd with e | e
      · omega
      exact Finset.mem_insert.mpr (.inl e)
    · intro r hr q hq hd hl
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_insert.mp hr with rfl | h
      · exact hs.1 q hq hd hl
      exact hs.2 r h q hq hd hl

/-- A lower bound on the number of distinct hits above three. -/
def ForestFloor (n M : ℕ) : Prop :=
  ∀ s : Finset ℕ, AboveThreeCover n s → M ≤ s.card

def leafTarget (u M : ℕ) := u + Nat.log 3 (2*u+6) + 8*(M/35)

theorem forestFloorBounds {n K D i A B V u M : ℕ} (f : FactorForest K D n i A B V)
    (he : n+6 = 3^u*(2*u+6)) (hn : 5 ≤ n) (h2 : n.factorization 2 = 2) (hm : ForestFloor n M) :
    M ≤ V ∧ 2^(M+2)*3^B ≤ n ∧ leafTarget u M ≤ A+B := by
  obtain ⟨s,hs,hv⟩ := forestCover f
  have h1 := (hm s hs).trans hv
  have h3 := forestTwos f
  rw [h2] at h3
  refine ⟨h1,?_,?_⟩
  · exact (Nat.mul_le_mul_right (3^B) (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : M+2 ≤ A))).trans (forestBounds f).2.1
  · have := forestSeedGain f he hn h2
    unfold leafTarget;omega

theorem forestForcedSpine {n K D u M : ℕ} (had : ForestAdmits K D n)
    (he : n+6 = 3^u*(2*u+6)) (hn : 5 ≤ n) (h2 : n.factorization 2 = 2) (hm : ForestFloor n M) :
    ∃ y, ForestSpine D n y ∧ leafTarget u M ≤ y := by
  obtain ⟨A,B,V,f⟩ := forestExists (by omega : 0 < n) had
  obtain ⟨y,hy,hb⟩ := forestSingleSpine f
  exact ⟨y,hy,(forestFloorBounds f he hn h2 hm).2.2.trans hb⟩

theorem forestForcedArity {n K D u M : ℕ} (had : ForestAdmits K D n)
    (he : n+6 = 3^u*(2*u+6)) (hn : 5 ≤ n) (h2 : n.factorization 2 = 2) (hm : ForestFloor n M)
    (hk : 0 < K) (hr : n.primeFactorsList.length ≤ K) : leafTarget u M ≤ K^(D+1) := by
  obtain ⟨A,B,V,f⟩ := forestExists (by omega : 0 < n) had
  rw [pow_succ']
  exact ((forestFloorBounds f he hn h2 hm).2.2.trans (expandedForestCapacity f hk)).trans
    (Nat.mul_le_mul_right _ hr)

theorem forestTwoPower {K D : ℕ} (k : ℕ) : FactorForest K D (2^k) k k 0 0 := by
  induction k with
  | zero => exact .empty
  | succ k ih => rw [pow_succ];exact .join ih .two

theorem forestFixedPart {K D : ℕ} (hk : 4 ≤ K) (hd : 0 < D) :
    FactorForest K D 204 4 6 1 1 := by
  cases D with
  | zero => omega
  | succ d =>
    have f : FactorForest K (d+1) 17 1 4 0 1 :=
      .step (by decide) (by decide) hk (forestTwoPower 4)
    exact .join (.join (forestTwoPower 2) .three) f

theorem forestRestSpine {K D u M r : ℕ} (hk : 4 ≤ K) (hd : 0 < D) (hr : 0 < r)
    (had : ForestAdmits K D r) (he : 204*r+6 = 3^u*(2*u+6))
    (h2 : (204*r).factorization 2 = 2) (hm : ForestFloor (204*r) M) :
    ∃ y, ForestSpine D r y ∧ leafTarget u M ≤ 7+y := by
  obtain ⟨A,B,V,f⟩ := forestExists hr had
  obtain ⟨y,hy,hb⟩ := forestSingleSpine f
  have h := (forestFloorBounds ((forestFixedPart hk hd).join f) he (by omega) h2 hm).2.2
  exact ⟨y,hy,by omega⟩

theorem forestRestArity {K D u M r : ℕ} (hk : 4 ≤ K) (hd : 0 < D) (hr : 0 < r)
    (had : ForestAdmits K D r) (he : 204*r+6 = 3^u*(2*u+6))
    (h2 : (204*r).factorization 2 = 2) (hm : ForestFloor (204*r) M)
    (hi : r.primeFactorsList.length+4 ≤ K) :
    leafTarget u M ≤ 7+(K-4)*K^D := by
  obtain ⟨A,B,V,f⟩ := forestExists hr had
  have h := (forestFloorBounds ((forestFixedPart hk hd).join f) he (by omega) h2 hm).2.2
  have hb := (expandedForestCapacity f (by omega)).trans (Nat.mul_le_mul_right _
    (show r.primeFactorsList.length ≤ K-4 by omega))
  omega

/-- The last level allows only twos; other levels pay for both kinds of leaves. -/
def fringeBound (J S E : ℕ) : ℕ → ℕ
  | 0 => E
  | d+1 => S + J*fringeBound J S E d

def fringeFits (J S E : ℕ) : ℕ → ℕ → Prop
  | 0, n => n.factorization 3 = 0 ∧ n.factorization 2 ≤ E
  | d+1, n => smallLeaves n ≤ S ∧ liveRoots n ≤ J ∧
      ∀ p : ℕ, p.Prime → p ∣ n → 3 < p → fringeFits J S E d (p-1)

theorem forestSpineFringe {d n y J S E : ℕ} (h : ForestSpine d n y)
    (hf : fringeFits J S E d n) : y ≤ fringeBound J S E d := by
  induction h with
  | @stop d n =>
    cases d with
    | zero =>
      rw [fringeFits] at hf
      rw [fringeBound,smallLeaves,hf.1,Nat.add_zero];exact hf.2
    | succ d =>
      rw [fringeFits] at hf
      rw [fringeBound];exact hf.1.trans (Nat.le_add_right _ _)
  | next hp hl hd _ ih =>
    rw [fringeFits] at hf
    rw [fringeBound]
    exact Nat.add_le_add hf.1 (Nat.mul_le_mul hf.2.1 (ih (hf.2.2 _ hp hd hl)))

theorem forestRestFringe {K d u M r J S E : ℕ} (hk : 4 ≤ K) (hr : 0 < r)
    (had : ForestAdmits K (d+1) r) (he : 204*r+6 = 3^u*(2*u+6))
    (h2 : (204*r).factorization 2 = 2) (hm : ForestFloor (204*r) M)
    (hs : smallLeaves r = 0)
    (hf : ∀ p : ℕ, p.Prime → p ∣ r → 3 < p → fringeFits J S E d (p-1)) :
    leafTarget u M ≤ 7+r.primeFactorsList.length*fringeBound J S E d := by
  obtain ⟨y,hy,hb⟩ := forestRestSpine hk (Nat.succ_pos _) hr had he h2 hm
  suffices y ≤ r.primeFactorsList.length*fringeBound J S E d by omega
  cases hy with
  | stop => rw [hs];omega
  | next hp hl hd ht =>
    rw [liveRoots,hs,Nat.sub_zero,Nat.zero_add]
    exact Nat.mul_le_mul_left _ (forestSpineFringe ht (hf _ hp hd hl))

theorem forestTowerRoom {X : ℕ} (hx : 7 ≤ X) : X*X < 3^X := by
  induction X, hx using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have he : (n+1)*(n+1) = n*n+2*n+1 := by ring
    have hh := Nat.le_mul_of_pos_right n (by omega : 0 < n)
    rw [he,pow_succ];omega

theorem forestHugeArity {u K D M X : ℕ} (hx : 7 ≤ X)
    (hd : D+1 ≤ X) (hu : 3^(3^X) ≤ u)
    (hf : leafTarget u M ≤ 7+(K-4)*K^D) : X < K := by
  have hs := forestTowerRoom hx
  by_contra! he
  have h1 : 7+(K-4)*K^D ≤ 7+K^(D+1) := by
    rw [pow_succ'];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  have h2 : K^(D+1) ≤ X^X := (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by omega) hd)
  have hv : X^X ≤ 3^(X*X) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by have := Nat.le_mul_of_pos_right X (by omega : 0 < X);omega) _
  have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show X*X+1 ≤ 3^X from hs)
  have hb : 9 ≤ 3^(X*X) := by
    have hn := Nat.le_mul_of_pos_right X (by omega : 0 < X)
    exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ X*X)
  rw [pow_succ] at hh
  unfold leafTarget at hf;omega

end Googology.PFR
