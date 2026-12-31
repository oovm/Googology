module
public import GoogologyProofs.PFR.RankedHits
public import GoogologyProofs.PFR.Start
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Googology.PFR

/-! ## Outside products on a single truncated predecessor forest -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- Distinct primes above three at this cut, with no further expansion. -/
def frontRoots (w : ℕ) := w.primeFactors.filter (3 < ·)

/-- Part of the cut supported on the chosen labels, including every copy. -/
def frontPart (w : ℕ) (A : Finset ℕ) := ∏ p ∈ A, p ^ w.factorization p

/-- Only one factor per label, regardless of multiplicity. -/
def frontCost (A : Finset ℕ) := ∏ p ∈ A, (64 * (Nat.log 2 p + 1))

theorem frontPartAll {w : ℕ} (hw : 0 < w) : frontPart w w.primeFactors = w := by
  exact (Nat.prod_primeFactors_pow_factorization hw.ne').symm

theorem frontPartSplit {w : ℕ} (hw : 0 < w) {A : Finset ℕ} (ha : A ⊆ w.primeFactors) :
    frontPart w A * frontPart w (w.primeFactors \ A) = w := by
  rw [Nat.mul_comm]
  exact (Finset.prod_sdiff ha).trans (frontPartAll hw)

theorem frontPartPrime {p w : ℕ} {A : Finset ℕ} (ha : A ⊆ w.primeFactors)
    (hp : p.Prime) (hd : p ∣ frontPart w A) : p ∈ A := by
  induction A using Finset.induction_on with
  | empty => exact (hp.ne_one (Nat.dvd_one.mp (by simpa [frontPart] using hd))).elim
  | @insert q S hq ih =>
    rw [frontPart,Finset.prod_insert hq] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · have hq' := (Nat.mem_primeFactors.mp (ha (Finset.mem_insert_self _ _))).1
      exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq').mp
        (hp.dvd_of_dvd_pow h)))
    · exact Finset.mem_insert_of_mem (ih ((Finset.subset_insert _ _).trans ha) h)

theorem frontPartCoprime {w : ℕ} {A B : Finset ℕ} (ha : A ⊆ w.primeFactors)
    (hb : B ⊆ w.primeFactors) (hd : Disjoint A B) :
    Nat.Coprime (frontPart w A) (frontPart w B) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  exact Finset.disjoint_left.mp hd (frontPartPrime ha hp h1) (frontPartPrime hb hp h2)

theorem frontCostMono {A B : Finset ℕ} (hs : A ⊆ B) : frontCost A ≤ frontCost B := by
  exact Finset.prod_le_prod_of_subset_of_one_le hs (fun p _ _ => by omega)

theorem frontCostSplit {A B : Finset ℕ} (hs : A ⊆ B) :
    frontCost (B \ A) * frontCost A = frontCost B := by
  exact Finset.prod_sdiff hs

theorem frontPartPack {w : ℕ} {I : Finset ℕ} {A : ℕ → Finset ℕ} (hw : 0 < w)
    (hd : (I : Set ℕ).PairwiseDisjoint A) (ha : ∀ i ∈ I, A i ⊆ w.primeFactors) :
    (∏ i ∈ I, frontPart w (A i)) ∣ w := by
  have hs : I.biUnion A ⊆ w.primeFactors := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
    exact ha i hi hp
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ w.factorization p) hs
  rw [Finset.prod_biUnion hd,← Nat.prod_primeFactors_pow_factorization hw.ne'] at hh
  exact hh

/-- Select the labels found only in the specified group of sources. -/
def frontPrivate (P I : Finset ℕ) (C : ℕ → Finset ℕ) (i : ℕ) :=
  P \ (I.erase i).biUnion C

theorem frontPrivateDisjoint {I P : Finset ℕ} {C : ℕ → Finset ℕ}
    (hc : P ⊆ I.biUnion C) : (I : Set ℕ).PairwiseDisjoint (frontPrivate P I C) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨k,hk,ht⟩ := Finset.mem_biUnion.mp (hc ha)
  by_cases he : k = i
  · exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_biUnion.mpr
      ⟨k,Finset.mem_erase.mpr ⟨he.symm ▸ hij,hk⟩,ht⟩)
  · exact hb (Finset.mem_biUnion.mpr ⟨k,Finset.mem_erase.mpr ⟨he,hk⟩,ht⟩)

theorem frontPrivateSub {I P : Finset ℕ} {C : ℕ → Finset ℕ} (i : ℕ)
    (hc : P ⊆ I.biUnion C) : frontPrivate P I C i ⊆ C i := by
  intro p hp
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨k,hk,ht⟩ := Finset.mem_biUnion.mp (hc ha)
  by_cases he : k = i
  · exact he ▸ ht
  · exact (hb (Finset.mem_biUnion.mpr ⟨k,Finset.mem_erase.mpr ⟨he,hk⟩,ht⟩)).elim

theorem frontBitsPack {w : ℕ} {I : Finset ℕ} {A : ℕ → Finset ℕ} (hw : 0 < w)
    (hd : (I : Set ℕ).PairwiseDisjoint A) (ha : ∀ i ∈ I, A i ⊆ w.primeFactors) :
    (∑ i ∈ I, Nat.log 2 (frontPart w (A i))) ≤ Nat.log 2 w := by
  have hp := frontPartPack hw hd ha
  apply Nat.le_log_of_pow_le (by decide)
  rw [← Finset.prod_pow_eq_pow_sum]
  apply le_trans _ (Nat.le_of_dvd hw hp)
  apply Finset.prod_le_prod
  intro i hi
  have hm := (frontPartSplit hw (ha i hi)).symm
  exact Nat.pow_log_le_self _ (Nat.pos_of_dvd_of_pos ⟨_,hm⟩ hw).ne'

/-- Data at a common cut. The bound on the error is relative to the same M. -/
def FrontClose (l t Z K w : ℕ) : Prop :=
  4 ≤ l ∧ t < 2^l ∧ 0 < Z ∧ Z ≤ 2^(l+2) ∧ 0 < w ∧ w < 3^t*Z ∧
    w < 2^(4*2^l) ∧ 2^K * (3^t*Z-w) ≤ 3^t*Z

/-- The analytic input allows a positive power of one outside base. -/
def FrontPowerGap : Prop :=
  ∀ {l t Z K a m x : ℕ} {S : Finset ℕ}, FrontClose l t Z K (a^m*x) →
    0 < m → (∀ p : ℕ, p.Prime → p ∣ x → 3 < p → p ∈ S) →
    K < 2^52 * l^2 * frontCost S * (Nat.log 2 a + 1)

theorem frontRootsSub (w : ℕ) : frontRoots w ⊆ w.primeFactors := by
  exact Finset.filter_subset _ _

theorem frontRemaining {w : ℕ} {A S : Finset ℕ} (hs : frontRoots w \ A ⊆ S)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ frontPart w (w.primeFactors \ A)) (h3 : 3 < p) :
    p ∈ S := by
  have hh := frontPartPrime (Finset.sdiff_subset (s:=w.primeFactors) (t:=A)) hp hd
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hh
  exact hs (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ha,h3⟩,hb⟩)

theorem frontPowerCost (gap : FrontPowerGap) {l t Z K w a m : ℕ} {A S : Finset ℕ}
    (hc : FrontClose l t Z K w) (ha : A ⊆ w.primeFactors) (hs : frontRoots w \ A ⊆ S)
    (hm : 0 < m) (he : frontPart w A = a^m) :
    K < 2^52 * l^2 * frontCost S * (Nat.log 2 a + 1) := by
  have hw := hc.2.2.2.2.1
  apply gap (t:=t) (Z:=Z) _ hm (frontRemaining hs)
  rw [← he,frontPartSplit hw ha]
  exact hc

theorem frontPowerBits {a m b K W : ℕ} (ha : 0 < a) (hb : b = a^m)
    (hw : 0 < W) (hk : K < W * (Nat.log 2 a + 1)) :
    m * (K / W) ≤ Nat.log 2 b := by
  have hh : K / W ≤ Nat.log 2 a := by
    have hv := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm];exact hk :
      K < (Nat.log 2 a + 1)*W)
    omega
  apply Nat.le_log_of_pow_le (by decide)
  rw [Nat.mul_comm,pow_mul,hb]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
    (Nat.pow_log_le_self 2 ha.ne')) _

theorem frontCostPos (A : Finset ℕ) : 0 < frontCost A := by
  have hh := frontCostMono (Finset.empty_subset A)
  exact lt_of_lt_of_le (by simp [frontCost]) hh

theorem frontCharge (gap : FrontPowerGap) {l t Z K w a m : ℕ} {A : Finset ℕ}
    (hc : FrontClose l t Z K w) (ha : A ⊆ frontRoots w)
    (hm : 0 < m) (he : frontPart w A = a^m) :
    m * (K / (2^52 * l^2 * frontCost (frontRoots w \ A))) ≤ Nat.log 2 (frontPart w A) := by
  have hw := hc.2.2.2.2.1
  have hl := hc.1
  have h1 := ha.trans (frontRootsSub _)
  have hp : 0 < frontPart w A := Nat.pos_of_dvd_of_pos ⟨_,(frontPartSplit hw h1).symm⟩ hw
  have h2 : 0 < a := by
    by_contra! h
    rw [he,show a=0 by omega,zero_pow hm.ne'] at hp
    omega
  have h3 := frontCostPos (frontRoots w \ A)
  exact frontPowerBits h2 he (by positivity) (frontPowerCost gap hc h1 (by rfl) hm he)

/-- Disjoint groups of labels draw their lower bounds from one integer. -/
theorem frontJointCharge (gap : FrontPowerGap) {l t Z K w : ℕ} {I : Finset ℕ}
    {A : ℕ → Finset ℕ} {a m : ℕ → ℕ} (hc : FrontClose l t Z K w)
    (hd : (I : Set ℕ).PairwiseDisjoint A) (ha : ∀ i ∈ I, A i ⊆ frontRoots w)
    (hm : ∀ i ∈ I, 0 < m i) (he : ∀ i ∈ I, frontPart w (A i) = a i ^ m i) :
    (∑ i ∈ I, m i * (K / (2^52 * l^2 * frontCost (frontRoots w \ A i)))) ≤ Nat.log 2 w := by
  apply le_trans _ (frontBitsPack hc.2.2.2.2.1 hd fun i hi => (ha i hi).trans (frontRootsSub _))
  exact Finset.sum_le_sum fun i hi => frontCharge gap hc (ha i hi) (hm i hi) (he i hi)

theorem frontPrivatePack (gap : FrontPowerGap) {l t Z K w : ℕ} {I : Finset ℕ}
    {C : ℕ → Finset ℕ} {a m : ℕ → ℕ} (hc : FrontClose l t Z K w)
    (hs : frontRoots w ⊆ I.biUnion C) (hm : ∀ i ∈ I, 0 < m i)
    (he : ∀ i ∈ I, frontPart w (frontPrivate (frontRoots w) I C i) = a i ^ m i) :
    (∑ i ∈ I, m i * (K / (2^52 * l^2 *
      frontCost (frontRoots w ∩ (I.erase i).biUnion C)))) ≤ Nat.log 2 w := by
  have hn : ∀ i : ℕ, frontRoots w \ frontPrivate (frontRoots w) I C i =
      frontRoots w ∩ (I.erase i).biUnion C := by
    intro i
    ext p
    simp only [frontPrivate,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  simp_rw [← hn]
  exact frontJointCharge gap hc (frontPrivateDisjoint hs)
    (fun _ _ => Finset.sdiff_subset) hm he

/-- A common divisor of the exponents produces a single outside power. -/
theorem frontExtract {w m : ℕ} {A : Finset ℕ} (hm : ∀ p ∈ A, m ∣ w.factorization p) :
    frontPart w A = (∏ p ∈ A, p ^ (w.factorization p / m)) ^ m := by
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_mul,Nat.div_mul_cancel (hm p hp)]

theorem frontExponentPack (gap : FrontPowerGap) {l t Z K w : ℕ} {I : Finset ℕ}
    {C : ℕ → Finset ℕ} {m : ℕ → ℕ} (hc : FrontClose l t Z K w)
    (hs : frontRoots w ⊆ I.biUnion C) (hm : ∀ i ∈ I, 0 < m i)
    (he : ∀ i ∈ I, ∀ p ∈ frontPrivate (frontRoots w) I C i, m i ∣ w.factorization p) :
    (∑ i ∈ I, m i * (K / (2^52 * l^2 *
      frontCost (frontRoots w ∩ (I.erase i).biUnion C)))) ≤ Nat.log 2 w := by
  exact frontPrivatePack (a:=fun i => ∏ p ∈ frontPrivate (frontRoots w) I C i,
    p ^ (w.factorization p / m i)) gap hc hs hm (fun i hi => frontExtract (he i hi))

theorem frontWeight (l : ℕ) (S : Finset ℕ) :
    4 * rankWeight l S = 2^52 * l^2 * frontCost S := by
  unfold rankWeight frontCost
  rw [Finset.prod_mul_distrib,Finset.prod_const,pow_add,pow_mul]
  ring

theorem frontWholeCost (gap : RankGap) {l t Z K w : ℕ} (hc : FrontClose l t Z K w) :
    K < 2^52 * l^2 * frontCost (frontRoots w) := by
  obtain ⟨hl,ht,hz,hZ,hw,hM,hv,hk⟩ := hc
  rw [← frontWeight]
  by_contra! h
  have hh : ∀ p : ℕ, p.Prime → p ∣ w → 3 < p → p ∈ frontRoots w := by
    intro p hp hd h3
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hw.ne'⟩,h3⟩
  have hg := gap (K:=K) hl ht hz hZ (by decide : 0 < 1) (by decide : 1 < 2^1) hw
    (by rwa [one_mul]) (by rwa [one_mul]) hh (by rwa [Nat.mul_one])
  rw [one_mul] at hg
  exact hk.not_gt hg

theorem frontSeedSize {n u : ℕ} (hu : 8 ≤ u) (hn : n+6 = 3^u*(2*u+6)) : n < 2^(4*u) := by
  have hz : 2*u+6 ≤ 2^u := by
    clear hn
    induction u,hu using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ];omega
  have hm := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) u) hz
  rw [← pow_mul,← pow_add] at hm
  exact (by omega : n < 3^u*(2*u+6)).trans_le (hm.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem frontAtSeed {l n u : ℕ} (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l)
    (hn : n+6 = 3^u*(2*u+6)) : FrontClose l u (2*u+6) u n := by
  have hu : 8 ≤ u := (show 8 ≤ 2^3 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hlo)
  have hs := (rankBase hl hlo hn).2
  have hz : 2*u+6 ≤ 2^(l+2) := by rw [pow_add,show (2:ℕ)^2=4 by decide];omega
  refine ⟨hl,hup,by omega,hz,by omega,by omega,rankSize hl hup hz (by decide : 0 < 6) hn,?_⟩
  rw [show 3^u*(2*u+6)-n=6 by omega]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by omega)

theorem frontNoFloor {a m u W n : ℕ} (ha : 2 ≤ a) (hv : a^m ≤ n)
    (hn : n < 2^(4*u)) (hg : u < W * (Nat.log 2 a + 1)) : m < 8*W := by
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ a by simpa using ha)
  have hq : m * Nat.log 2 a < 4*u := by
    apply lt_of_not_ge
    intro hb
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    rw [Nat.mul_comm m, pow_mul 2 (Nat.log 2 a) m] at hh
    have hv1 := Nat.pow_log_le_self 2 (show a ≠ 0 by omega)
    exact hn.not_ge ((hh.trans (Nat.pow_le_pow_left hv1 _)).trans hv)
  by_contra! h
  have h1 := Nat.mul_le_mul_right (Nat.log 2 a) h
  have h2 := Nat.mul_le_mul_left W hl
  nlinarith

theorem frontEither {n u a m x W : ℕ} (ha : 0 < a)
    (he : a^m*x = n) (hn : 0 < n) (hs : n < 2^(4*u))
    (hh : u < W * (Nat.log 2 a + 1)) : min m u < 8*W := by
  by_cases h : a = 1
  · rw [h,show Nat.log 2 1 = 0 by decide,Nat.zero_add,Nat.mul_one] at hh
    omega
  have hv := Nat.le_of_dvd hn (show a^m ∣ n from ⟨x,he.symm⟩)
  exact lt_of_le_of_lt (min_le_left _ _) (frontNoFloor (by omega : 2 ≤ a) hv hs hh)

theorem frontPartLarge {n : ℕ} {A : Finset ℕ} (ha : A ⊆ n.primeFactors)
    (hn : A.Nonempty) : 2 ≤ frontPart n A := by
  obtain ⟨p,hp⟩ := hn
  have ht := Nat.mem_primeFactors.mp (ha hp)
  have he : 0 < n.factorization p := ht.1.factorization_pos_of_dvd ht.2.2 ht.2.1
  have hh : p ∣ frontPart n A := (dvd_pow_self p he.ne').trans
    (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp)
  have hu : 0 < frontPart n A := Nat.pos_of_dvd_of_pos
    ⟨_,(frontPartSplit (Nat.pos_of_ne_zero ht.2.2) ha).symm⟩ (Nat.pos_of_ne_zero ht.2.2)
  exact ht.1.two_le.trans (Nat.le_of_dvd hu hh)

/-- At the uncut seed, the upper bound on a common exponent needs no rounding. -/
theorem frontPowerLimit (gap : FrontPowerGap) {l n u a m : ℕ} {S : Finset ℕ}
    (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l) (hn : n+6 = 3^u*(2*u+6))
    (ha : 0 < a) (hm : 0 < m) {x : ℕ} (he : a^m*x = n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → 3 < p → p ∈ S) :
    min m u < 2^55 * l^2 * frontCost S := by
  have hu : 8 ≤ u := (show 8 ≤ 2^3 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hlo)
  have hc := frontAtSeed hl hlo hup hn
  have hh := gap (a:=a) (K:=u) (l:=l) (t:=u) (Z:=2*u+6) (by rwa [he]) hm hs
  rw [show 2^55 * l^2 * frontCost S = 8 * (2^52 * l^2 * frontCost S) by ring]
  exact frontEither ha he hc.2.2.2.2.1 (frontSeedSize hu hn) hh

/-- Residues constrain the retained factor even when an entire power is removed. -/
theorem frontResidue {a m x : ℕ} (he : a^m*x = rest) :
    (2 ∣ m → x%3 = 2) ∧ (3 ∣ m → x%7 = 3 ∨ x%7 = 4) ∧
    (5 ∣ m → x%11 = 4 ∨ x%11 = 7) := by
  have hh := restResidues.1
  have h3 : rest%3 = 2 := by omega
  have h7 : rest%7 = 4 := by omega
  have h11 : rest%11 = 7 := by omega
  refine ⟨?_,?_,?_⟩
  · rintro ⟨k,hk⟩
    rw [← he,hk,Nat.mul_comm 2,pow_mul,Nat.mul_mod,Nat.pow_mod] at h3
    have test : ∀ i j : Fin 3, (i.val^2*j.val)%3 = 2 → j.val = 2 := by decide
    exact test ⟨a^k%_,Nat.mod_lt _ (by decide)⟩ ⟨x%_,Nat.mod_lt _ (by decide)⟩
      (by simpa only [Nat.mod_mul_mod] using h3)
  · rintro ⟨k,hk⟩
    rw [← he,hk,Nat.mul_comm 3,pow_mul,Nat.mul_mod,Nat.pow_mod] at h7
    have test : ∀ i j : Fin 7, (i.val^3*j.val)%7 = 4 → j.val = 3 ∨ j.val = 4 := by decide
    exact test ⟨a^k%_,Nat.mod_lt _ (by decide)⟩ ⟨x%_,Nat.mod_lt _ (by decide)⟩
      (by simpa only [Nat.mod_mul_mod] using h7)
  · rintro ⟨k,hk⟩
    rw [← he,hk,Nat.mul_comm 5,pow_mul,Nat.mul_mod,Nat.pow_mod] at h11
    have test : ∀ i j : Fin 11, (i.val^5*j.val)%11 = 7 → j.val = 4 ∨ j.val = 7 := by decide
    exact test ⟨a^k%_,Nat.mod_lt _ (by decide)⟩ ⟨x%_,Nat.mod_lt _ (by decide)⟩
      (by simpa only [Nat.mod_mul_mod] using h11)

theorem frontRestCoprime {a m : ℕ} (he : a^m = rest) : m.Coprime 30 := by
  obtain ⟨h2,h3,h5⟩ := frontResidue (x:=1) (by rwa [Nat.mul_one]) (a:=a) (m:=m)
  have h : ¬ 2 ∣ m := by intro hd;have := h2 hd;omega
  have k : ¬ 3 ∣ m := by intro hd;have := h3 hd;omega
  have r : ¬ 5 ∣ m := by intro hd;have := h5 hd;omega
  rw [show 30 = 2*(3*5) by decide,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr k).symm,
    (Nat.prime_five.coprime_iff_not_dvd.mpr r).symm⟩

theorem front204 {p : ℕ} (hp : p.Prime) (hd : p ∣ 204) (h3 : 3 < p) : p = 17 := by
  rw [show 204 = 2^2*3*17 by decide] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h);omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h;omega
  · exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h

theorem frontRestLimit (gap : FrontPowerGap) : ∃ u l : ℕ,
    after 52969 0 + 6 = 3^u*(2*u+6) ∧ 2^(l-1) ≤ u ∧ u < 2^l ∧
    ∀ a m x : ℕ, 0 < a → 0 < m → a^m*x = rest →
      min m u < 2^55 * l^2 * frontCost (insert 17 x.primeFactors) := by
  obtain ⟨u,l,_,hn,hl,hlo,hup,_⟩ := rankSeedLengths
  refine ⟨u,l,hn,hlo,hup,?_⟩
  intro a m x ha hm he
  have hx : 0 < x := Nat.pos_of_mul_pos_left (he.symm ▸ restPos : 0 < a^m*x)
  have he' : a^m*(204*x) = after 52969 0 := by
    change _ = finish 52969 0
    rw [restProduct,mul_left_comm,he]
  apply frontPowerLimit gap hl hlo hup hn ha hm he'
  intro p hp hd h3
  rcases hp.dvd_mul.mp hd with h|h
  · exact Finset.mem_insert.mpr (.inl (front204 hp h h3))
  · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp,h,hx.ne'⟩)

def frontBase (n m : ℕ) := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / m)

def frontTail (n m : ℕ) := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % m)

theorem frontDecompose {n : ℕ} (hn : 0 < n) (m : ℕ) :
    frontBase n m ^ m * frontTail n m = n := by
  unfold frontBase frontTail
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul,← pow_add,Nat.mul_comm,Nat.div_add_mod]

theorem frontTailResidue (m : ℕ) :
    (2 ∣ m → frontTail rest m % 3 = 2) ∧
    (3 ∣ m → frontTail rest m % 7 = 3 ∨ frontTail rest m % 7 = 4) ∧
    (5 ∣ m → frontTail rest m % 11 = 4 ∨ frontTail rest m % 11 = 7) := by
  exact frontResidue (frontDecompose restPos m)

def frontRad (x : ℕ) := ∏ p ∈ x.primeFactors, p

theorem frontPoint {p : ℕ} (hp : 23 ≤ p) : 64 * (Nat.log 2 p + 1) ≤ p^2 := by
  have hh : Nat.log 2 p + 1 ≤ p/4 := by
    have hm : ∀ k : ℕ, 5 ≤ k → 4*(k+1) ≤ 2^k := by
      intro k hk
      induction k,hk using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ];omega
    by_cases hl : 5 ≤ Nat.log 2 p
    · have hv := (hm _ hl).trans (Nat.pow_log_le_self 2 (show p ≠ 0 by omega))
      omega
    · omega
  have := Nat.mul_le_mul_right p hp
  rw [sq]
  omega

theorem frontRadBound {x : ℕ} (hx : x ∣ rest) :
    frontCost (insert 17 x.primeFactors) ≤ 320 * frontRad x ^ 2 := by
  have hn : 17 ∉ x.primeFactors := by
    intro h
    have hp := Nat.mem_primeFactors.mp h
    have := restPrimes hp.1 (hp.2.1.trans hx)
    omega
  unfold frontCost frontRad
  rw [Finset.prod_insert hn,← Finset.prod_pow]
  apply Nat.mul_le_mul (by decide)
  apply Finset.prod_le_prod
  intro p hp
  have hr := Nat.mem_primeFactors.mp hp
  exact frontPoint (restPrimes hr.1 (hr.2.1.trans hx))

theorem frontTailBound (gap : FrontPowerGap) : ∃ u l : ℕ,
    after 52969 0 + 6 = 3^u*(2*u+6) ∧ 2^(l-1) ≤ u ∧ u < 2^l ∧
    ∀ m : ℕ, 0 < m → min m u < 320 * 2^55 * l^2 * frontRad (frontTail rest m) ^ 2 := by
  obtain ⟨u,l,hn,hlo,hup,h⟩ := frontRestLimit gap
  refine ⟨u,l,hn,hlo,hup,?_⟩
  intro m hm
  have he := frontDecompose restPos m
  have hd : frontTail rest m ∣ rest := ⟨_,he.symm.trans (Nat.mul_comm _ _)⟩
  have ha : 0 < frontBase rest m := by
    by_contra! hh
    rw [show frontBase rest m = 0 by omega,zero_pow hm.ne',zero_mul] at he
    exact restPos.ne' he.symm
  have hh := (h _ _ _ ha hm he).trans_le (Nat.mul_le_mul_left _ (frontRadBound hd))
  exact hh.trans_eq (by ring)

/-- Replacing large primes only in y leaves the full outside power intact. -/
theorem frontPeel {l K t Z g y e : ℕ} (hl : 4 ≤ l) (ht : t < 2^l) (hz : 0 < Z)
    (hu : Z ≤ 2^(l+2)) (hg : 0 < g) (he : 0 < e) (hs : e^2 < g*y)
    (hc : g*y+e = 3^t*Z) (hf : l+4 ≤ K) (hk : 4*K ≤ t) :
    ∃ w : ℕ, FrontClose l t Z K (g*w) ∧
      Covers 3 w ((hitAbove 3 y 1).filter (· ≤ 2^(2*K))) := by
  have hn : ∀ p ∈ hitAbove 3 y 1, 1 < p := by
    intro p hp
    have hv : 3 < p := (Finset.mem_filter.mp hp).2
    omega
  have hr : 3 ≤ 2^(2*K) := (by decide : 3 ≤ 2^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hy : 0 < y := Nat.pos_of_mul_pos_left (show 0 < g*y by omega)
  have hm := rankSize hl ht hu he hc
  obtain ⟨w,hw,hw',hd,hc'⟩ := cutBandPeel (by decide) hr hn y 0 hy
    ((Nat.le_mul_of_pos_left y hg).trans_lt hm)
    (by simp) (hitsCover 3 y 1 hy)
  rw [Nat.sub_zero] at hd
  have hc1 := Nat.mul_le_mul_left g hd
  rw [Nat.mul_add,mul_left_comm g,mul_left_comm g (2^(2*K)),mul_left_comm g (4*2^l)] at hc1
  have hle := Nat.mul_le_mul_left g hw'
  have hL := rankLoss (rankDebit hf) hc (rankError hk hz hs hc) hc1
  exact ⟨w,⟨hl,ht,hz,hu,Nat.mul_pos hg hw,by omega,hle.trans_lt hm,hL⟩,hc'⟩

/-- A single remainder must supply the labels, at every admissible cutoff. -/
theorem frontTailHits (gap : FrontPowerGap) : ∃ u l : ℕ,
    after 52969 0 + 6 = 3^u*(2*u+6) ∧ 4 ≤ l ∧ 2^(l-1) ≤ u ∧ u < 2^l ∧
    ∀ m K : ℕ, 0 < m → l+4 ≤ K → 4*K ≤ u →
      K < 2^52 * l^2 * frontCost (insert 17
        ((hitAbove 3 (frontTail rest m) 1).filter (· ≤ 2^(2*K)))) *
        (Nat.log 2 (frontBase rest m)+1) := by
  obtain ⟨u,l,_,hn,hl,hlo,hup,_⟩ := rankSeedLengths
  refine ⟨u,l,hn,hl,hlo,hup,?_⟩
  intro m K hm hf hk
  let a := frontBase rest m
  let y := frontTail rest m
  have he : a^m*y = rest := frontDecompose restPos m
  have hp : 0 < a^m := Nat.pos_of_dvd_of_pos ⟨y,he.symm⟩ restPos
  have he' : (a^m*204)*y = after 52969 0 := by
    change _ = finish 52969 0
    rw [restProduct,Nat.mul_comm (a^m),Nat.mul_assoc,he]
  have hs := (rankBase hl hlo hn).2
  have hz := (frontAtSeed hl hlo hup hn).2.2.2.1
  rw [← he'] at hs hn
  obtain ⟨w,hc,hw⟩ := frontPeel hl hup (by omega : 0 < 2*u+6) hz
    (Nat.mul_pos hp (by decide : 0 < 204)) (by decide : 0 < 6) hs hn hf hk
  rw [Nat.mul_assoc] at hc
  apply gap hc hm
  intro p hpr hd h3
  rcases hpr.dvd_mul.mp hd with h|h
  · exact Finset.mem_insert.mpr (.inl (front204 hpr h h3))
  · exact Finset.mem_insert_of_mem (hw.1 _ hpr h h3)

theorem frontTailRank {l u m j : ℕ}
    (hl : 4 ≤ l)
    (h : ∀ K : ℕ, l+4 ≤ K → 4*K ≤ u →
      K < 2^52 * l^2 * frontCost (insert 17
        ((hitAbove 3 (frontTail rest m) 1).filter (· ≤ 2^(2*K)))) *
        (Nat.log 2 (frontBase rest m)+1))
    (hk : 4*rankCap l (320*(Nat.log 2 (frontBase rest m)+1)) j ≤ u) :
    j < ((hitAbove 3 (frontTail rest m) 1).filter
      (· ≤ 2^(2*rankCap l (320*(Nat.log 2 (frontBase rest m)+1)) j))).card := by
  let b := 320*(Nat.log 2 (frontBase rest m)+1)
  have hb : 0 < b := by unfold b;omega
  let H := hitAbove 3 (frontTail rest m) 1
  have hstep : ∀ j : ℕ, 4*rankCap l b j ≤ u → ∀ S : Finset ℕ,
      S ⊆ H.filter (· ≤ 2^(2*rankCap l b j)) →
      S.card = j → 4 * rankWeight l S * b ≤ rankCap l b j →
      ∃ V : Finset ℕ, V ⊆ H.filter (· ≤ 2^(2*rankCap l b j)) ∧
        V.card = j+1 ∧ 4 * rankWeight l V * b ≤ rankCap l b (j+1) := by
    intro j hk S hS hn hw
    have hf := rankFloor hl hb j
    have hh := h _ hf hk
    have he : ∃ p ∈ H, p ≤ 2^(2*rankCap l b j) ∧ p ∉ S := by
      by_contra! hx
      have hs' : H.filter (· ≤ 2^(2*rankCap l b j)) ⊆ S := by
        intro p hp
        obtain ⟨hv,hr⟩ := Finset.mem_filter.mp hp
        exact hx p hv hr
      have hd : frontCost (insert 17 S) ≤ 320 * frontCost S := by
        by_cases hp : 17 ∈ S
        · rw [Finset.insert_eq_of_mem hp];omega
        · unfold frontCost
          rw [Finset.prod_insert hp,show 64*(Nat.log 2 17+1) = 320 by decide]
      have hc := (frontCostMono (Finset.insert_subset_insert 17 hs')).trans hd
      rw [frontWeight] at hw
      apply hh.not_ge
      refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)) ?_
      unfold b at hw
      convert hw using 1
      ring
    obtain ⟨p,hp,hr,hx⟩ := he
    exact ⟨insert p S,Finset.insert_subset (Finset.mem_filter.mpr ⟨hp,hr⟩) hS,
      (Finset.card_insert_of_notMem hx).trans (by rw [hn]),rankInsert (by omega) hx hr hw⟩
  have hs : ∀ j : ℕ, 4*rankCap l b j ≤ u →
      ∃ S : Finset ℕ, S ⊆ H.filter (· ≤ 2^(2*rankCap l b j)) ∧
        S.card = j+1 ∧ 4*rankWeight l S*b ≤ rankCap l b (j+1) := by
    intro j hk
    induction j with
    | zero =>
      apply hstep 0 hk ∅ (Finset.empty_subset _) rfl
      simp only [rankWeight,Finset.card_empty,Finset.prod_empty,Nat.mul_zero,Nat.zero_add,
        Nat.mul_one,rankCap]
      rw [← Nat.mul_assoc 4 (2^50) (l^2)]
      exact Nat.mul_le_mul_right b (Nat.mul_le_mul_right (l^2) (by decide : 4*2^50 ≤ 2^56))
    | succ j ih =>
      have hm : rankCap l b j ≤ rankCap l b (j+1) := rankCapMono hl hb (Nat.le_succ j)
      obtain ⟨S,hS,hn,hb⟩ := ih ((Nat.mul_le_mul_left _ hm).trans hk)
      refine hstep (j+1) hk S ?_ hn hb
      intro p hp
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (hS hp)
      exact Finset.mem_filter.mpr ⟨h1,h2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  obtain ⟨S,hS,hn,_⟩ := hs j hk
  exact Nat.lt_of_succ_le (hn ▸ Finset.card_le_card hS : j+1 ≤ _)

/-- Actual labels from roots with exponent nonzero modulo m. -/
theorem frontSeedBand (gap : FrontPowerGap) : ∃ u l : ℕ,
    after 52969 0 + 6 = 3^u*(2*u+6) ∧ 2^(l-1) ≤ u ∧ u < 2^l ∧
    ∀ m j B : ℕ, 0 < m → 4*rankCap l (320*(Nat.log 2 (frontBase rest m)+1)) j ≤ u →
      j < ((hitAbove B (frontTail rest m) 1).filter
        (· ≤ 2^(2*rankCap l (320*(Nat.log 2 (frontBase rest m)+1)) j))).card + B := by
  obtain ⟨u,l,hn,hl,hlo,hup,h⟩ := frontTailHits gap
  refine ⟨u,l,hn,hlo,hup,?_⟩
  intro m j B hm hk
  exact rankTrim (frontTailRank hl (h m · hm) hk)

end Googology.PFR
