module
public import GoogologyProofs.PFR.SharedFrontier
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Googology.PFR

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-! ## Distinct products below a divisor of the shifted seed -/

/-- The residue of i - s*j, represented without truncated subtraction. -/
def spacingIndex (s M : ℕ) (x : ℕ × ℕ) : ℕ :=
  (x.1 + (M - s % M) * x.2) % M

theorem spacingShift {s M : ℕ} (hm : 0 < M) :
    M - s % M + s ≡ 0 [MOD M] := by
  have h : s % M ≡ s [MOD M] := by simp [Nat.ModEq]
  have h' := h.symm.add_left (M - s % M)
  rw [Nat.sub_add_cancel (Nat.mod_lt s hm).le] at h'
  exact h'.trans (by simp [Nat.ModEq])

theorem spacingReduce {a M W : ℕ} (hp : 3^M ≡ 1 [MOD W]) :
    3^a ≡ 3^(a%M) [MOD W] := by
  have h := (hp.pow (a/M)).mul_left (3^(a%M))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at h
  exact h

theorem spacingPeriod {a b M W : ℕ} (hp : 3^M ≡ 1 [MOD W])
    (h : a ≡ b [MOD M]) : 3^a ≡ 3^b [MOD W] := by
  have ht := spacingReduce (a:=a) hp
  change a%M = b%M at h
  rw [h] at ht
  exact ht.trans (spacingReduce hp).symm

theorem spacingValue {s Y M W : ℕ} (hm : 0 < M) (hp : 3^M ≡ 1 [MOD W])
    (he : 3^s*Y ≡ 1 [MOD W]) (x : ℕ × ℕ) :
    3^(spacingIndex s M x) ≡ 3^x.1 * Y^x.2 [MOD W] := by
  have h := spacingPeriod hp (spacingShift (s:=s) hm)
  rw [pow_add,pow_zero] at h
  have h' : 3^(M - s%M) ≡ Y [MOD W] := by
    have h1 := he.symm.mul_left (3^(M - s%M))
    rw [mul_one,← mul_assoc] at h1
    exact h1.trans ((h.mul_right Y).trans (by rw [one_mul]))
  unfold spacingIndex
  refine (spacingReduce hp).symm.trans ?_
  rw [pow_add,pow_mul]
  exact (h'.pow x.2).mul_left _

theorem spacingFirst {i j k r Y : ℕ} (hn : ¬ 3 ∣ Y)
    (h : 3^i * Y^j = 3^k * Y^r) : i ≤ k := by
  by_contra! hk
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ i from hk)
  rw [ha,add_assoc,pow_add,mul_assoc] at h
  have hx := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^k) h
  apply hn
  apply Nat.prime_three.dvd_of_dvd_pow (n:=r)
  rw [← hx,add_comm 1,pow_succ]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem spacingUnique {x y : ℕ × ℕ} {Y : ℕ} (hy : 1 < Y) (hn : ¬ 3 ∣ Y)
    (h : 3^x.1 * Y^x.2 = 3^y.1 * Y^y.2) : x = y := by
  have he := Nat.le_antisymm (spacingFirst hn h) (spacingFirst hn h.symm)
  rw [he] at h
  exact Prod.ext he (Nat.pow_right_injective hy
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^y.1) h))

/-- No rectangle assumption: every finite set of small products counts. -/
theorem spacingCount {s Y M W : ℕ} {A : Finset (ℕ × ℕ)} (hm : 0 < M)
    (hp : 3^M ≡ 1 [MOD W]) (he : 3^s*Y ≡ 1 [MOD W])
    (hy : 1 < Y) (hn : ¬ 3 ∣ Y) (ha : ∀ x ∈ A, 3^x.1 * Y^x.2 < W) :
    A.card ≤ M := by
  suffices A.card ≤ (Finset.range M).card by simpa using this
  apply Finset.card_le_card_of_injOn (spacingIndex s M)
  · exact fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ hm)
  intro x hx y hy' h
  have hc := (spacingValue hm hp he x).symm
  rw [h] at hc
  exact spacingUnique hy hn ((hc.trans (spacingValue hm hp he y)).eq_of_lt_of_lt
    (ha x hx) (ha y hy'))

theorem spacingBox {s Y M W a b : ℕ} (hm : 0 < M)
    (hp : 3^M ≡ 1 [MOD W]) (he : 3^s*Y ≡ 1 [MOD W])
    (hy : 1 < Y) (hn : ¬ 3 ∣ Y) (ha : 3^a * Y^b < W) :
    (a+1)*(b+1) ≤ M := by
  let A := Finset.range (a+1) ×ˢ Finset.range (b+1)
  have h : ∀ x ∈ A, 3^x.1 * Y^x.2 < W := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := Finset.mem_product.mp hx
    exact lt_of_le_of_lt (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (Finset.mem_range.mp hx1)))
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hx2)))) ha
  simpa only [A,Finset.card_product,Finset.card_range] using spacingCount hm hp he hy hn h

/-- A common multiple for the predecessors suffices, whatever the exponents in x. -/
theorem spacingRoots {M x : ℕ} (hm : 0 < M)
    (h : ∀ p ∈ x.primeFactors, 3 < p ∧ p-1 ∣ M) :
    3^M ≡ 1 [MOD ∏ p ∈ x.primeFactors, p] := by
  have ht : 1 < 3^M := Nat.one_lt_pow hm.ne' (by decide)
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' ht.le,Nat.prod_primeFactors_dvd_iff (by omega)]
  intro p hp
  obtain ⟨hl,k,hk⟩ := h p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hc := (hpr.coprime_iff_not_dvd.mpr (show ¬ p ∣ 3 by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega)).symm
  have hf := (Nat.ModEq.pow_totient hc).pow k
  rw [Nat.totient_prime hpr,← pow_mul,← hk,one_pow] at hf
  exact Nat.mem_primeFactors.mpr ⟨hpr,(Nat.modEq_iff_dvd' ht.le).mp hf.symm,by omega⟩

/-- The value determining the terminal exponent is strictly increasing. -/
theorem spacingMono : StrictMono (fun u : ℕ => 3^u*(2*u+6)) := by
  intro a b h
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 3) h)
    (by omega : 0 < 2*a+6) |>.trans_le (Nat.mul_le_mul_left _ (by omega))

theorem spacingSeedEq {u : ℕ} (hu : 1 ≤ u)
    (h : after 52969 0+6 = 3^u*(2*u+6)) : 34*rest+1 = 3^(u-1)*(u+3) := by
  change finish 52969 0+6 = _ at h
  rw [restProduct,show 3^u = 3^(u-1)*3 from by rw [← pow_succ,Nat.sub_add_cancel hu]] at h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  calc
    _ = 204*rest+6 := by ring
    _ = _ := h.trans (by ring)

theorem spacingY {v u : ℕ} (h : u+3 = 3^v*(2*v+6)+7) : ¬ 3 ∣ u+3 := by
  rw [h]
  cases v with
  | zero => decide
  | succ v => rw [pow_succ,mul_assoc,mul_comm (3^v),mul_assoc];omega

theorem spacingSeedMod {u W : ℕ} (he : 34*rest+1 = 3^(u-1)*(u+3))
    (hd : W ∣ rest) : 3^(u-1)*(u+3) ≡ 1 [MOD W] := by
  rw [← he]
  exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega)).mpr (by
    rw [Nat.add_sub_cancel];exact dvd_mul_of_dvd_right hd _))

def spacingDiff (a b : ℕ) := a - b + (b - a)

/-- A collision of two short indices forces a common, nonzero integer difference. -/
theorem spacingCollision {s Y M W : ℕ} {x y : ℕ × ℕ} (hm : 0 < M)
    (hp : 3^M ≡ 1 [MOD W]) (he : 3^s*Y ≡ 1 [MOD W])
    (hy : 1 < Y) (hn : ¬ 3 ∣ Y) (hxy : x ≠ y)
    (hc : spacingIndex s M x = spacingIndex s M y) :
    W ∣ spacingDiff (3^x.1*Y^x.2) (3^y.1*Y^y.2) ∧
      0 < spacingDiff (3^x.1*Y^x.2) (3^y.1*Y^y.2) := by
  have ha := (spacingValue hm hp he x).symm
  rw [hc] at ha
  have hv := ha.trans (spacingValue hm hp he y)
  have hx : 3^x.1*Y^x.2 ≠ 3^y.1*Y^y.2 := fun h => hxy (spacingUnique hy hn h)
  unfold spacingDiff
  rcases lt_or_gt_of_ne hx with h|h
  · rw [Nat.sub_eq_zero_of_le h.le,zero_add]
    exact ⟨(Nat.modEq_iff_dvd' h.le).mp hv,by omega⟩
  · rw [Nat.sub_eq_zero_of_le h.le,add_zero]
    exact ⟨(Nat.modEq_iff_dvd' h.le).mp hv.symm,by omega⟩

theorem spacingRootRad {x M : ℕ} (hx : x ∣ rest) (hm : 0 < M)
    (hd : ∀ p ∈ x.primeFactors, p-1 ∣ M) : 3^M ≡ 1 [MOD ∏ p ∈ x.primeFactors, p] := by
  apply spacingRoots hm
  intro p hp
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  have := restPrimes h1 (h2.trans hx)
  exact ⟨by omega,hd p hp⟩

/-- Distinct roots assigned to any finite list of nonzero differences. -/
theorem spacingList {x Y : ℕ} {A : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    (hx : x ∣ rest) (hy : 1 < Y) (hn : ¬ 3 ∣ Y) {s : ℕ}
    (he : 3^s*Y ≡ 1 [MOD rest]) (ha : ∀ z ∈ A, z.1 ≠ z.2)
    (hd : ∀ p ∈ x.primeFactors, ∃ z ∈ A,
      spacingIndex s (p-1) z.1 = spacingIndex s (p-1) z.2) :
    (∏ p ∈ x.primeFactors, p) ∣ ∏ z ∈ A,
      spacingDiff (3^z.1.1*Y^z.1.2) (3^z.2.1*Y^z.2.2) := by
  let f := fun z : (ℕ × ℕ) × (ℕ × ℕ) => spacingDiff (3^z.1.1*Y^z.1.2) (3^z.2.1*Y^z.2.2)
  have hpos : 0 < ∏ z ∈ A, f z := by
    apply Finset.prod_pos
    intro z hz
    have ht : 3^z.1.1*Y^z.1.2 ≠ 3^z.2.1*Y^z.2.2 := fun h => ha z hz (spacingUnique hy hn h)
    unfold f spacingDiff
    omega
  rw [Nat.prod_primeFactors_dvd_iff hpos.ne']
  intro p hp
  obtain ⟨z,hz,hc⟩ := hd p hp
  obtain ⟨hpr,hpx,_⟩ := Nat.mem_primeFactors.mp hp
  have hpd := hpx.trans hx
  have hl := restPrimes hpr hpd
  have hf := Nat.ModEq.pow_totient (hpr.coprime_iff_not_dvd.mpr (show ¬ p ∣ 3 by
    intro h;have := Nat.le_of_dvd (by decide : 0 < 3) h;omega)).symm
  rw [Nat.totient_prime hpr] at hf
  have hw := spacingCollision (by omega) hf (he.of_dvd hpd) hy hn (ha z hz) hc
  exact Nat.mem_primeFactors.mpr ⟨hpr,hw.1.trans (Finset.dvd_prod_of_mem f hz),hpos.ne'⟩

theorem spacingListSize {x Y H r : ℕ} {A : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    (hx : x ∣ rest) (hy : 1 < Y) (hn : ¬ 3 ∣ Y) {s : ℕ}
    (he : 3^s*Y ≡ 1 [MOD rest]) (ha : ∀ z ∈ A, z.1 ≠ z.2)
    (hd : ∀ p ∈ x.primeFactors, ∃ z ∈ A,
      spacingIndex s (p-1) z.1 = spacingIndex s (p-1) z.2)
    (hs : ∀ z ∈ A, 3^z.1.1*Y^z.1.2 ≤ 2^H ∧ 3^z.2.1*Y^z.2.2 ≤ 2^H)
    (hr : H*A.card ≤ r) : (∏ p ∈ x.primeFactors, p) ≤ 2^r := by
  have hm := spacingList hx hy hn he ha hd
  have hp : 0 < ∏ z ∈ A, spacingDiff (3^z.1.1*Y^z.1.2) (3^z.2.1*Y^z.2.2) := by
    apply Finset.prod_pos
    intro z hz
    have ht : 3^z.1.1*Y^z.1.2 ≠ 3^z.2.1*Y^z.2.2 := fun h => ha z hz (spacingUnique hy hn h)
    unfold spacingDiff
    omega
  apply (Nat.le_of_dvd hp hm).trans
  calc
    _ ≤ ∏ _z ∈ A, 2^H := by
      apply Finset.prod_le_prod
      intro z hz
      obtain ⟨h1,h2⟩ := hs z hz
      unfold spacingDiff
      omega
    _ ≤ _ := by rw [Finset.prod_const,← pow_mul];exact Nat.pow_le_pow_right (by decide) hr

/-- All predecessors dividing c times the earlier ternary block share one difference. -/
theorem spacingBlock {u c x : ℕ} (he : 34*rest+1 = 3^(u-1)*(u+3))
    (hu : 4 < u) (hc : 0 < c) (hx : x ∣ rest)
    (hd : ∀ p ∈ x.primeFactors, p-1 ∣ (u-4)*c) :
    (∏ p ∈ x.primeFactors, p) ∣ (27*(u+3))^c-1 := by
  have hp := spacingRootRad hx (Nat.mul_pos (by omega) hc : 0 < (u-4)*c) hd
  have hs := (spacingSeedMod he ((Nat.prod_primeFactors_dvd _).trans hx)).pow c
  rw [show u-1 = (u-4)+3 by omega,pow_add,show (3:ℕ)^3 = 27 by decide,
    mul_assoc,mul_pow,← pow_mul,one_pow] at hs
  have hf := (hp.symm.mul_right ((27*(u+3))^c)).trans hs
  rw [one_mul] at hf
  exact (Nat.modEq_iff_dvd' (show 1 ≤ (27*(u+3))^c from Nat.one_le_pow _ _ (by omega))).mp hf.symm

theorem spacingShape {v u a c b k : ℕ} (hv : u+3 = 3^v*(2*v+6)+7)
    (ha : a ≤ v+k) (hb : c*3^k ∣ b) : 3^a*c ∣ (u-4)*b := by
  rw [show u-4 = 3^v*(2*v+6) by omega]
  apply (Nat.mul_dvd_mul (pow_dvd_pow 3 ha) (dvd_refl c)).trans
  rw [pow_add,mul_assoc,mul_comm (3^k)]
  exact (Nat.mul_dvd_mul_left (3^v) hb).trans (Nat.mul_dvd_mul_right (dvd_mul_right _ _) _)

def spacingBad (u N p : ℕ) : Prop := ∃ c ∈ Finset.Icc 1 N, p-1 ∣ (u-4)*c

/-- One product for the whole interval of multipliers. -/
theorem spacingBlocks {u N x : ℕ} (he : 34*rest+1 = 3^(u-1)*(u+3))
    (hu : 4 < u) (hx : x ∣ rest) (hd : ∀ p ∈ x.primeFactors, spacingBad u N p) :
    (∏ p ∈ x.primeFactors, p) ∣ ∏ i ∈ Finset.Icc 1 N, ((27*(u+3))^i-1) := by
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 N, ((27*(u+3))^i-1) := by
    apply Finset.prod_pos
    intro i hi
    have h := Nat.one_lt_pow (show i ≠ 0 from by have := (Finset.mem_Icc.mp hi).1;omega)
      (show 1 < 27*(u+3) by omega)
    omega
  rw [Nat.prod_primeFactors_dvd_iff hpos.ne']
  intro p hp
  obtain ⟨c,hc,hpc⟩ := hd p hp
  obtain ⟨hpr,hpx,_⟩ := Nat.mem_primeFactors.mp hp
  have hf := spacingBlock he hu (Finset.mem_Icc.mp hc).1 (hpx.trans hx) (by
    rw [hpr.primeFactors];simpa using hpc)
  rw [hpr.primeFactors,Finset.prod_singleton] at hf
  exact Nat.mem_primeFactors.mpr ⟨hpr,hf.trans (Finset.dvd_prod_of_mem _ hc),hpos.ne'⟩

theorem spacingBlocksBound {u N x l : ℕ} (he : 34*rest+1 = 3^(u-1)*(u+3))
    (hu : 4 < u) (hl : u < 2^l) (hx : x ∣ rest)
    (hd : ∀ p ∈ x.primeFactors, spacingBad u N p) :
    (∏ p ∈ x.primeFactors, p) ≤ 2^((l+6)*N*N) := by
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 N, ((27*(u+3))^i-1) := by
    apply Finset.prod_pos
    intro i hi
    have h := Nat.one_lt_pow (show i ≠ 0 by have := (Finset.mem_Icc.mp hi).1;omega)
      (show 1 < 27*(u+3) by omega)
    omega
  apply (Nat.le_of_dvd hpos (spacingBlocks he hu hx hd)).trans
  calc
    _ ≤ ∏ _i ∈ Finset.Icc 1 N, (2^(l+6))^N := by
      apply Finset.prod_le_prod
      intro i hi
      have h : 27*(u+3) ≤ 2^(l+6) := by rw [pow_add,show (2:ℕ)^6=64 by decide];omega
      exact (Nat.sub_le _ _).trans ((Nat.pow_le_pow_left h _).trans
        (Nat.pow_le_pow_right (by positivity) (Finset.mem_Icc.mp hi).2))
    _ = _ := by rw [Finset.prod_const,Nat.card_Icc,Nat.add_sub_cancel,← pow_mul,← pow_mul,mul_assoc]

/-! ## Paying once per deleted root, with every multiplicity removed -/

theorem spacingUnion (A B : Finset ℕ) : frontCost (A ∪ B) ≤ frontCost A * frontCost B := by
  have h : (A ∪ B) \ B ⊆ A := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_union.mp h1).resolve_right h2
  rw [← frontCostSplit (show B ⊆ A ∪ B from Finset.subset_union_right)]
  exact Nat.mul_le_mul_right _ (frontCostMono h)

theorem spacingDebit (gap : RankGap) {l u K x y : ℕ}
    (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l)
    (hn : after 52969 0+6 = 3^u*(2*u+6)) (hxy : x*y = rest)
    (hf : l+4 ≤ K) (hk : 4*K ≤ u) :
    K < 4 * rankWeight l ((hitAbove 3 y 1).filter (· ≤ 2^(2*K))) *
      frontCost (insert 17 x.primeFactors) := by
  have hx : 0 < x := Nat.pos_of_dvd_of_pos ⟨y,hxy.symm⟩ restPos
  have he : (204*x)*y = after 52969 0 := by
    change _ = finish 52969 0
    rw [restProduct,mul_assoc,hxy]
  have hs := (rankBase hl hlo hn).2
  have hz := (frontAtSeed hl hlo hup hn).2.2.2.1
  rw [← he] at hs hn
  obtain ⟨w,hc,hw⟩ := frontPeel hl hup (by omega : 0 < 2*u+6) hz
    (Nat.mul_pos (by decide : 0 < 204) hx) (by decide : 0 < 6) hs hn hf hk
  let A := (hitAbove 3 y 1).filter (· ≤ 2^(2*K))
  let B := insert 17 x.primeFactors
  have hsub : frontRoots (204*x*w) ⊆ A ∪ B := by
    intro p hp
    obtain ⟨ha,h3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp ha
    rw [Finset.mem_union]
    rcases hpr.dvd_mul.mp hd with h|h
    · right
      rw [Finset.mem_insert]
      rcases hpr.dvd_mul.mp h with h'|h'
      · exact .inl (front204 hpr h' h3)
      · exact .inr (Nat.mem_primeFactors.mpr ⟨hpr,h',hx.ne'⟩)
    · exact .inl (hw.1 p hpr h h3)
  rw [frontWeight,mul_assoc (2^52 * l^2)]
  exact (frontWholeCost gap hc).trans_le
    (Nat.mul_le_mul_left _ ((frontCostMono hsub).trans (spacingUnion A B)))

/-- A fixed overhead is carried through the whole selection. -/
theorem spacingSelect {l b u j : ℕ} {H : Finset ℕ} (hl : 4 ≤ l) (hb : 0 < b)
    (h : ∀ K : ℕ, l+4 ≤ K → 4*K ≤ u → K < 4*rankWeight l (H.filter (· ≤ 2^(2*K)))*b)
    (hk : 4*rankCap l b j ≤ u) : j < (H.filter (· ≤ 2^(2*rankCap l b j))).card := by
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
      rw [frontWeight] at hh hw
      exact hh.not_ge ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (frontCostMono hs'))).trans hw)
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

theorem spacingDelete (gap : RankGap) {l u b x y j B : ℕ}
    (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l)
    (hn : after 52969 0+6 = 3^u*(2*u+6)) (hxy : x*y = rest)
    (hb : frontCost (insert 17 x.primeFactors) ≤ b) (hk : 4*rankCap l b j ≤ u) :
    j < ((hitAbove B y 1).filter (· ≤ 2^(2*rankCap l b j))).card + B := by
  apply rankTrim
  apply spacingSelect hl ((frontCostPos _).trans_le hb) _ hk
  intro K hf hK
  exact (spacingDebit gap hl hlo hup hn hxy hf hK).trans_le (Nat.mul_le_mul_left _ hb)

theorem spacingSeedData : ∃ v u l : ℕ, 4 ≤ l ∧ 2^(l-1) ≤ u ∧ u < 2^l ∧ 4 < u ∧
    after 52969 0+6 = 3^u*(2*u+6) ∧ 34*rest+1 = 3^(u-1)*(u+3) ∧
    u+3 = 3^v*(2*v+6)+7 ∧ ¬ 3 ∣ u+3 ∧ sixCap forestFloor ≤ v := by
  obtain ⟨u,l,_,hn,hl,hlo,hup,_⟩ := rankSeedLengths
  obtain ⟨v,u',hv,hy,_,_,hn'⟩ := sevenSeedData
  rw [mul_add 2 u' 3] at hn'
  have hh : u = u' := spacingMono.injective (hn.symm.trans hn')
  subst u'
  have hu : 4 < u := by omega
  exact ⟨v,u,l,hl,hlo,hup,hu,hn,spacingSeedEq (by omega) hn,hy,spacingY hy,hv⟩

theorem spacingPoint {r m p : ℕ} (hr : (r+7)*m ≤ 2^r) (hp : 2^(2^r) ≤ p) :
    (64*(Nat.log 2 p+1))^m ≤ p := by
  let d := Nat.log 2 p
  let k := Nat.log 2 d
  have hd : 2^r ≤ d := Nat.le_log_of_pow_le (by decide) hp
  have hk : r ≤ k := Nat.le_log_of_pow_le (by decide) hd
  have hkm : (k+7)*m ≤ 2^k := by
    clear_value k
    induction k,hk using Nat.le_induction with
    | base => exact hr
    | succ k hk ih =>
      have h1 := Nat.le_mul_of_pos_left m (by omega : 0 < k+7)
      rw [pow_succ,show k+1+7=k+7+1 by omega,add_mul,one_mul];omega
  have h1 : d < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h2 : 64*(d+1) ≤ 2^(k+7) := by
    rw [show k+7=6+(k+1) by omega,pow_add];exact Nat.mul_le_mul_left 64 h1
  have h3 := hkm.trans (Nat.pow_log_le_self 2 (show d ≠ 0 from
    ((by positivity : 0 < 2^r).trans_le hd).ne'))
  apply (Nat.pow_le_pow_left h2 m).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) h3).trans
    (Nat.pow_log_le_self 2 ((by positivity : 0 < 2^(2^r)).trans_le hp).ne')

/-- Separate small primes by counting integers, large primes by charging m copies. -/
theorem spacingCost {r m R : ℕ} {A : Finset ℕ} (hm : 0 < m)
    (hr : (r+7)*m ≤ 2^r) (hp0 : ∀ p ∈ A, 0 < p) (ha : (∏ p ∈ A, p) ≤ 2^(R*m)) :
    frontCost A ≤ 2^((r+6)*2^(2^r)+R) := by
  let S := A.filter (· < 2^(2^r))
  have hs : S ⊆ A := Finset.filter_subset _ _
  have hc : S.card ≤ 2^(2^r) := by
    rw [← Finset.card_range (2^(2^r))]
    exact Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have hsmall : frontCost S ≤ 2^((r+6)*2^(2^r)) := by
    calc
      _ ≤ ∏ _p ∈ S, 2^(r+6) := by
        apply Finset.prod_le_prod
        intro p hp
        have hd := Nat.log_lt_of_lt_pow ((hp0 p (hs hp)).ne' : p ≠ 0) (Finset.mem_filter.mp hp).2
        rw [add_comm r 6,pow_add]
        exact Nat.mul_le_mul_left 64 hd
      _ ≤ _ := by rw [Finset.prod_const,← pow_mul];exact Nat.pow_le_pow_right (by decide)
                    (Nat.mul_le_mul_left _ hc)
  have hlarge : frontCost (A \ S) ≤ 2^R := by
    apply le_of_not_gt
    intro h
    have hv := Nat.pow_lt_pow_left h hm.ne'
    rw [← pow_mul,frontCost,← Finset.prod_pow] at hv
    apply hv.not_ge
    apply le_trans _ ha
    apply le_trans _ (Finset.prod_le_prod_of_subset_of_one_le (show A \ S ⊆ A from Finset.sdiff_subset)
      (f:=fun p => p) (fun p hp _ => hp0 p hp))
    apply Finset.prod_le_prod
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
    exact spacingPoint hr (le_of_not_gt fun h' => h2 (Finset.mem_filter.mpr ⟨h1,h'⟩))
  rw [← frontCostSplit hs,pow_add,mul_comm]
  exact Nat.mul_le_mul hsmall hlarge

/-- A covered set can be removed from the hits themselves, not just from the roots. -/
theorem spacingAvoid (gap : RankGap) {l u b j : ℕ} {A : Finset ℕ}
    (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l)
    (hn : after 52969 0+6 = 3^u*(2*u+6))
    (hb : frontCost A * 320 ≤ b)
    (hk : 4*rankCap l b j ≤ u) :
    j < (((hitAbove 3 rest 1) \ A).filter (· ≤ 2^(2*rankCap l b j))).card := by
  apply spacingSelect hl ((Nat.mul_pos (frontCostPos _) (by decide : 0 < 320)).trans_le hb) _ hk
  intro K hf hK
  let H := hitAbove 3 rest 1
  let V := (H \ A).filter (· ≤ 2^(2*K))
  have hs : H.filter (· ≤ 2^(2*K)) ⊆ V ∪ A := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
    by_cases h : p ∈ A
    · exact Finset.mem_union.mpr (.inr h)
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h1,h⟩,h2⟩))
  have hh := spacingDebit gap hl hlo hup hn (one_mul rest) hf hK
  rw [show frontCost (insert 17 (Nat.primeFactors 1)) = 320 by simp [frontCost];decide] at hh
  rw [frontWeight] at hh ⊢
  apply hh.trans_le
  calc
    _ ≤ 2^52*l^2*(frontCost V*frontCost A)*320 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((frontCostMono hs).trans (spacingUnion V A)))
    _ = 2^52*l^2*frontCost V*(frontCost A*320) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb

/-- All descendants above N of the removed roots are already present below 2*v+6. -/
theorem spacingCover {v u N x : ℕ} (hv : u+3 = 3^v*(2*v+6)+7) (hn : 3 ≤ N)
    (hx : 0 < x) (hd : ∀ p ∈ x.primeFactors, spacingBad u N p) :
    hitAbove N x 1 ⊆ x.primeFactors ∪ hitAbove N (2*v+6) 1 := by
  have hs := hitsCover N (2*v+6) 1 (by omega)
  apply hitsMinimal hx
  constructor
  · intro p hp h _
    exact Finset.mem_union.mpr (.inl (Nat.mem_primeFactors.mpr ⟨hp,h,hx.ne'⟩))
  intro p hp q hq hqp hN
  apply Finset.mem_union.mpr
  right
  rcases Finset.mem_union.mp hp with h|h
  · obtain ⟨c,hc,hd'⟩ := hd p h
    obtain ⟨hc1,hc2⟩ := Finset.mem_Icc.mp hc
    rw [show u-4 = 3^v*(2*v+6) by omega] at hd'
    rcases hq.dvd_mul.mp (hqp.trans hd') with ha|ha
    · rcases hq.dvd_mul.mp ha with hb|hb
      · have := Nat.le_of_dvd (by decide : 0 < 3) (hq.dvd_of_dvd_pow hb);omega
      · exact hs.1 _ hq hb hN
    · have := Nat.le_of_dvd hc1 ha;omega
  · exact hs.2 p h q hq hqp hN

def spacingExcluded (x v N : ℕ) :=
  (x.primeFactors ∪ hitAbove N (2*v+6) 1) ∪ Finset.range (N+1)

theorem spacingOutside (gap : RankGap) {l u v x N b j : ℕ}
    (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l)
    (hn : after 52969 0+6 = 3^u*(2*u+6)) (hv : u+3 = 3^v*(2*v+6)+7)
    (hN : 3 ≤ N) (hx : 0 < x) (hd : ∀ p ∈ x.primeFactors, spacingBad u N p)
    (hb : frontCost (spacingExcluded x v N)*320 ≤ b) (hk : 4*rankCap l b j ≤ u) :
    j < (((hitAbove N rest 1) \ (hitAbove N x 1 ∪ hitAbove N (2*v+6) 1)).filter
      (· ≤ 2^(2*rankCap l b j))).card := by
  apply (spacingAvoid gap hl hlo hup hn hb hk).trans_le
  apply Finset.card_le_card
  intro p hp
  obtain ⟨ha,hr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3,he⟩ := Finset.mem_sdiff.mp ha
  unfold spacingExcluded at he
  rw [Finset.mem_union,Finset.mem_range] at he
  have hpN : N < p := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hp3).1,hpN⟩,?_⟩,hr⟩
  intro h
  apply he
  left
  rcases Finset.mem_union.mp h with h|h
  · exact spacingCover hv hN hx hd h
  · exact Finset.mem_union.mpr (.inr h)

/-- One predecessor layer; repeated occurrences are discarded before descending. -/
def spacingNext (z : ℕ) := ∏ p ∈ z.primeFactors, (p-1)

/-- Product recording the first n+1 layers of a reference integer. -/
def spacingTrace (z : ℕ) : ℕ → ℕ
  | 0 => z
  | n+1 => z * spacingTrace (spacingNext z) n

theorem spacingNextBound {z : ℕ} (hz : 0 < z) :
    0 < spacingNext z ∧ spacingNext z ≤ z := by
  constructor
  · apply Finset.prod_pos
    intro p hp
    exact Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hp).1.one_lt
  · apply le_trans _ (Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z))
    exact Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _)

theorem spacingTraceBound {z : ℕ} (hz : 0 < z) (n : ℕ) :
    0 < spacingTrace z n ∧ spacingTrace z n ≤ z^(n+1) := by
  induction n generalizing z with
  | zero => simp [spacingTrace,hz]
  | succ n ih =>
    obtain ⟨h1,h2⟩ := spacingNextBound hz
    obtain ⟨h3,h4⟩ := ih h1
    rw [spacingTrace,pow_succ' z (n+1)]
    exact ⟨Nat.mul_pos hz h3,Nat.mul_le_mul_left _ (h4.trans (Nat.pow_le_pow_left h2 _))⟩

theorem spacingNextStep {p q z : ℕ} (hp : p ∈ z.primeFactors)
    (hq : q.Prime) (hd : q ∣ p-1) : q ∈ (spacingNext z).primeFactors := by
  have hz := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  exact Nat.mem_primeFactors.mpr ⟨hq,hd.trans (Finset.dvd_prod_of_mem (fun p => p-1) hp),
    (spacingNextBound hz).1.ne'⟩

theorem spacingTraceLayer {z p i n : ℕ} (hz : 0 < z) (hi : i ≤ n)
    (hp : p ∈ (spacingNext^[i] z).primeFactors) : p ∈ (spacingTrace z n).primeFactors := by
  induction n generalizing z i with
  | zero =>
    rw [show i = 0 by omega] at hp
    exact hp
  | succ n ih =>
    have hpos := (spacingTraceBound hz (n+1)).1.ne'
    rw [spacingTrace] at hpos ⊢
    cases i with
    | zero => exact Nat.primeFactors_mono (dvd_mul_right _ _) hpos hp
    | succ i =>
      rw [Function.iterate_succ_apply] at hp
      exact Nat.primeFactors_mono (dvd_mul_left _ _) hpos
        (ih (spacingNextBound hz).1 (by omega : i ≤ n) hp)

theorem spacingTraceCost {z n r m R H : ℕ} (hz : 0 < z) (hh : z ≤ 2^H)
    (hm : 0 < m) (hr : (r+7)*m ≤ 2^r) (hb : H*(n+1) ≤ R*m) :
    frontCost (spacingTrace z n).primeFactors ≤ 2^((r+6)*2^(2^r)+R) := by
  obtain ⟨hp,ht⟩ := spacingTraceBound hz n
  apply spacingCost hm hr (fun p h => (Nat.mem_primeFactors.mp h).1.pos)
  apply (Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd _)).trans
  apply (ht.trans (Nat.pow_le_pow_left hh _)).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

/-- The selected hits avoid every reference layer at once. -/
theorem spacingTraceEscape (gap : RankGap) {u l z n H r m R b j : ℕ}
    (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l)
    (hn : after 52969 0+6 = 3^u*(2*u+6)) (hz : 0 < z) (hh : z ≤ 2^H)
    (hm : 0 < m) (hr : (r+7)*m ≤ 2^r) (hb : H*(n+1) ≤ R*m)
    (hc : 2^((r+6)*2^(2^r)+R)*320 ≤ b) (hk : 4*rankCap l b j ≤ u) :
    ∃ S : Finset ℕ, j < S.card ∧ S ⊆ (hitAbove 3 rest 1).filter (· ≤ 2^(2*rankCap l b j)) ∧
      ∀ p ∈ S, ∀ i : ℕ, i ≤ n → p ∉ (spacingNext^[i] z).primeFactors := by
  have ha := spacingTraceCost hz hh hm hr hb
  have hs := spacingAvoid gap hl hlo hup hn ((Nat.mul_le_mul_right _ ha).trans hc) hk
  refine ⟨_,hs,?_,?_⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h1).1,h2⟩
  · intro p hp i hi h
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2 (spacingTraceLayer hz hi h)

/-- A fixed walk ending at a chosen hit cannot start inside the reference set. -/
theorem spacingWalk {z k : ℕ} (f : ℕ → ℕ) (h0 : f 0 ∈ z.primeFactors)
    (hs : ∀ i : ℕ, i < k → (f (i+1)).Prime ∧ f (i+1) ∣ f i-1) :
    f k ∈ (spacingNext^[k] z).primeFactors := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact spacingNextStep (ih (fun i hi => hs i (by omega))) (hs k (by omega)).1
      (hs k (by omega)).2

theorem spacingWalkEscape {z k : ℕ} (f : ℕ → ℕ) (hp : (f 0).Prime)
    (hs : ∀ i : ℕ, i < k → (f (i+1)).Prime ∧ f (i+1) ∣ f i-1)
    (hz : 0 < z) (he : f k ∉ (spacingNext^[k] z).primeFactors) : ¬ f 0 ∣ z := by
  intro hd
  exact he (spacingWalk f (Nat.mem_primeFactors.mpr ⟨hp,hd,hz.ne'⟩) hs)

end Googology.PFR
