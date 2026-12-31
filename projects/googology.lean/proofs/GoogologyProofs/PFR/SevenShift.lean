module
public import GoogologyProofs.PFR.ClosureSeparation
public import GoogologyProofs.PFR.Prefix

@[expose] public section

namespace Googology.PFR

/-! ## The preceding eleven step and the odd coefficient of the ternary power -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- A nontrivial batch above two introduces at least one new factor of two. -/
theorem peelEvenStep {B y w : ℕ} (h : Peel B y w) (hb : 2 ≤ B) (hw : w < y) :
    2 ∣ w ∧ (2 ∣ y → 4 ∣ w) := by
  induction h with
  | stop => omega
  | @next p f k w hp hB hf hk _ h ih =>
    have ho := hp.odd_of_ne_two (by omega)
    have hd : 2 ∣ p-1 := by obtain ⟨a,ha⟩ := ho; exact ⟨a,by omega⟩
    have he := dvd_pow hd hk.ne'
    have hh := dvd_mul_of_dvd_right he f
    rcases (peelLe h).eq_or_lt with heq|hlt
    · subst w
      refine ⟨hh,fun hm => ?_⟩
      have hf2 := (Nat.prime_two.dvd_mul.mp hm).resolve_right
        (fun hv => by
          have ht := Nat.prime_two.dvd_of_dvd_pow hv
          obtain ⟨a,ha⟩ := ho
          omega)
      exact Nat.mul_dvd_mul hf2 he
    · exact ⟨(ih hlt).1,fun _ => (ih hlt).2 hh⟩

theorem peelSingleOddLoss {B y w : ℕ} (h : Peel B y w) (hb : 2 ≤ B) (hw : w < y)
    (hn : ¬4 ∣ w) : y-w ∣ y := by
  cases h with
  | stop => omega
  | @next p f k w hp hB hf hk _ h =>
    have hd : 2 ∣ p-1 := by obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega); exact ⟨a,by omega⟩
    have he := dvd_mul_of_dvd_right (dvd_pow hd hk.ne') f
    have hx : w = f*(p-1)^k := (peelLe h).eq_or_lt.resolve_right
      (fun hlt => hn ((peelEvenStep h hb hlt).2 he))
    have hk1 : k = 1 := by
      by_contra! ht
      have h4 : 4 ∣ (p-1)^k := (show 4 ∣ (p-1)^2 by rw [pow_two]; exact Nat.mul_dvd_mul hd hd).trans
        (pow_dvd_pow _ (by omega))
      exact hn (hx.symm ▸ dvd_mul_of_dvd_right h4 f)
    rw [hx,hk1,pow_one,pow_one,← Nat.mul_sub,show p-(p-1)=1 by omega,Nat.mul_one]
    exact dvd_mul_right _ _

theorem sevenShiftRich (gap : ClosureSeparation) {B v y : ℕ} (hb : 257 ≤ B)
    (hv : sixCap B ≤ v) (h : y = 3^v*(2*v+6)+7) (ho : ¬4 ∣ y-7) (hn : ¬7 ∣ y) :
    Rich B y := by
  have hvB := (capOrder B).1.trans ((capOrder B).2.trans hv)
  have hm : ShortSlopes v (3^v) := by
    intro p hp hd
    exact ⟨1,show 4 ≤ v by omega,hp.dvd_of_dvd_pow hd⟩
  have ha : 3^v ≤ 2^(v*v) := by
    have h1 : 3^v ≤ (2^2)^v := Nat.pow_le_pow_left (by decide) v
    rw [← pow_mul] at h1
    exact h1.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right v (by omega)))
  have hs : ¬ Peel B y (3^v*(2*v+6)) := by
    intro hs
    have he : y-7 = 3^v*(2*v+6) := by omega
    rw [he] at ho
    have hx := peelSingleOddLoss hs (by omega) (by omega) ho
    rw [show y-3^v*(2*v+6)=7 by omega] at hx
    exact hn hx
  by_contra he
  have hu := Nat.mul_le_mul_right v (show 6 ≤ v by omega)
  have hg := gap B v (3^v) (2*v+6) y hb hv (Nat.pow_pos (by decide)) hm ha
    (by omega) (by omega) (by omega) he hs
  rw [show Nat.dist y (3^v*(2*v+6))=7 by unfold Nat.dist;omega,Nat.mul_comm (2^v)] at hg
  exact (not_lt.mpr (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) v))) hg

theorem elevenSeven (x : ℕ) : finish 11 x+13 = 3^(x+10)*(2*(x+10)+6)+7 := by
  rw [show finish 11 x+13=finish 11 x+6+7 by omega,eleven,Nat.mul_comm]

theorem elevenEven (x : ℕ) : 2 ∣ finish 11 x := by
  have h := eleven x
  have hd : 2 ∣ finish 11 x+6 := h.symm ▸ dvd_mul_of_dvd_left (by omega : 2 ∣ 2*(x+10)+6) _
  omega

theorem sevenSeedData : ∃ v u : ℕ, sixCap forestFloor ≤ v ∧
    u+3 = 3^v*(2*v+6)+7 ∧ ¬4 ∣ u+3-7 ∧ ¬7 ∣ u+3 ∧
    after 52969 0+6 = 3^u*(2*(u+3)) := by
  let a := orbit (U+45)
  have ha : 2*longHorizon+64 ≤ a := lowMargin (U+45)
  let x := (finish 11)^[a+20] (2*(a+22))
  have hg : T (2*longHorizon+84) ≤ x := by
    refine (tm.monotone (show 2*longHorizon+84 ≤ a+20 by omega)).trans ?_
    exact le_trans ((exp_m.monotone.iterate _) (show 1 ≤ 2*(a+22) by omega))
      (exp_m.monotone.iterate_le_of_le h11 _ _)
  have hx : 2 ∣ x := by
    unfold x
    rw [Function.iterate_succ_apply' (finish 11) (a+19)]
    exact elevenEven _
  have he : finish 52969 0 = finish 11 (finish 11 x) := by
    rw [orbitEnd,show U+46 = U+45+1 by omega,orbitStep,high p23 Nat.prime_eleven (by decide)]
    exact (Function.iterate_succ_apply' (finish 11) (a+21) (2*(a+22))).trans
      (congrArg (finish 11) (Function.iterate_succ_apply' (finish 11) (a+20) (2*(a+22))))
  let v := x+10
  let u := finish 11 x+10
  have hu : u+3 = 3^v*(2*v+6)+7 := elevenSeven x
  have hh : finish 52969 0+6 = 3^u*(2*(u+3)) := by
    rw [he,eleven,Nat.mul_comm]
    unfold u;ring
  refine ⟨v,u,?_,hu,?_,?_,hh⟩
  · unfold forestFloor v
    rw [sixTower]
    exact (tm.monotone (show longHorizon+2+6 ≤ 2*longHorizon+84 by omega)).trans (by omega)
  · rw [hu,Nat.add_sub_cancel,show 2*v+6 = 2*(v+3) by ring,Nat.mul_left_comm]
    have hv : Odd (v+3) := by unfold v; obtain ⟨j,hj⟩ := hx; exact ⟨j+6,by omega⟩
    obtain ⟨d,hd⟩ := (show Odd (3^v) from (by decide : Odd 3).pow).mul hv
    omega
  · intro hd
    have he' : 7 ∣ finish 52969 0+6 := by rw [hh]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
    have hp := smallResidues.1
    omega

theorem sevenSeedRich (gap : ClosureSeparation) : ∃ u : ℕ,
    after 52969 0+6 = 3^u*(2*(u+3)) ∧ ¬7 ∣ u+3 ∧ Rich forestFloor (u+3) := by
  obtain ⟨v,u,hv,hu,ho,hn,hh⟩ := sevenSeedData
  exact ⟨u,hh,hn,sevenShiftRich gap (edgeFloorSpec.1.trans forestFloorSpec.1.le) hv hu ho hn⟩

/-- At any cut, cancel only the common part of the accumulated cofactor. -/
theorem sevenCutDvd {y g w b a z d : ℕ} (hy : y ∣ g*w+b) (hy' : y = a*z)
    (hg : g = a*d) (ha : 0 < a) (hc : Nat.Coprime z d) (r : ℕ) (hr : r ∣ z) :
    r ∣ w ↔ a*r ∣ b := by
  have hu : a*r ∣ g*w+b := (show a*r ∣ y by rw [hy'];exact Nat.mul_dvd_mul_left _ hr).trans hy
  have he : a*r ∣ g*w ↔ r ∣ w := by
    rw [hg,Nat.mul_assoc,Nat.mul_dvd_mul_iff_left ha]
    exact ⟨fun h => (hc.of_dvd_left hr).dvd_of_dvd_mul_left h,fun h => dvd_mul_of_dvd_right h _⟩
  exact ⟨fun h => (Nat.dvd_add_right (he.mpr h)).mp hu,fun h => he.mp ((Nat.dvd_add_left h).mp hu)⟩

theorem sevenCutGcd {y g w b a z d : ℕ} (hy : y ∣ g*w+b) (hy' : y = a*z)
    (hg : g = a*d) (ha : 0 < a) (hc : Nat.Coprime z d) :
    Nat.gcd y b = a*Nat.gcd z w := by
  have h := sevenCutDvd hy hy' hg ha hc
  have h1 : a ∣ b := by simpa using (h 1 (one_dvd _)).mp (one_dvd _)
  obtain ⟨v,hv⟩ := h1
  have h2 : Nat.gcd z v = Nat.gcd z w := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      apply (h _ (Nat.gcd_dvd_left _ _)).mpr
      rw [hv];exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
    · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      have hx := (h _ (Nat.gcd_dvd_left z w)).mp (Nat.gcd_dvd_right z w)
      rw [hv,Nat.mul_dvd_mul_iff_left ha] at hx
      exact hx
  rw [hy',hv,Nat.gcd_mul_left,h2]

/-- The free parameter s need not equal the exponent t. -/
theorem cutShiftRich (gap : ClosureSeparation) {B s t Z y e : ℕ}
    (hb : 257 ≤ B) (hs : sixCap B ≤ s) (hm : 3^t ≤ 2^(s*s))
    (hz : 0 < Z) (hu : Z ≤ s*s) (hy : 0 < y) (he : 0 < e)
    (hc : y+e = 3^t*Z) (hd : 2^(2*s) ≤ 3^t) (hv : e^2 ≤ 3^t*(s*s)) :
    Rich B y := by
  have hsb := (capOrder B).1.trans ((capOrder B).2.trans hs)
  have hp : ShortSlopes s (3^t) := by
    intro p hq hpd
    exact ⟨1,show 4 ≤ s by omega,hq.dvd_of_dvd_pow hpd⟩
  by_contra hn
  have hl := gap B s (3^t) Z y hb hs (Nat.pow_pos (by decide)) hp hm hz (by omega) hy hn
    (fun h => by have := peelLe h;omega)
  have hh : Nat.dist y (3^t*Z) = e := by unfold Nat.dist;omega
  rw [hh] at hl
  have hx : (2^s*e)^2 ≤ (s*3^t)^2 := by
    rw [mul_pow,← pow_mul,Nat.mul_comm s 2]
    exact (Nat.mul_le_mul hd hv).trans (le_of_eq (by ring))
  have ha : 2^s*e ≤ s*3^t := le_of_not_gt (fun h =>
    (not_lt.mpr hx) (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)))
  rw [Nat.mul_assoc] at hl
  omega

theorem cutShiftScale {t s u : ℕ} (ht : 64 ≤ t) (hs : s = 3*t/4) (hu : 5*u < 2*t^2) :
    u+3 ≤ s*s ∧ 3^t ≤ 2^(s*s) ∧ 2^(2*s) ≤ 3^t := by
  have h1 : 2*t ≤ 3*s := by omega
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 := Nat.mul_le_mul_left t ht
  have h4 := Nat.mul_le_mul_left s (show 4 ≤ s by omega)
  rw [mul_pow,mul_pow] at h2
  rw [← pow_two t] at h3
  rw [pow_two s] at h2
  refine ⟨by omega,?_,?_⟩
  · have hx := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) t
    rw [← pow_mul] at hx
    exact hx.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · apply le_of_not_gt
    intro hn
    have hh := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
    rw [← pow_mul,← pow_mul,show t*2=2*t by omega,pow_mul 3] at hh
    exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*s*2 ≤ 3*t by omega)).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) t))) hh

/-- Cancel the common part of the cut and the coefficient, not only the prefix. -/
theorem cutSquareResidual {q T e F y : ℕ} (ht : q < T^2) (he : F*e*T < 2*q)
    (hq : 2*q ≤ F*y) (hf : 2 ≤ F) : e^2 < y := by
  have hp : e < T := by
    have hx := Nat.mul_le_mul_right T (Nat.mul_le_mul_right e hf)
    rw [pow_two] at ht
    exact Nat.lt_of_mul_lt_mul_right (a:=T) (by rw [Nat.mul_assoc 2] at hx;omega)
  have hv := (Nat.mul_le_mul_left F (Nat.mul_le_mul_left e hp.le)).trans_lt
    (by rw [← Nat.mul_assoc]; exact he.trans_le hq : F*(e*T) < F*y)
  rw [pow_two]
  exact Nat.lt_of_mul_lt_mul_left hv

theorem cutCoreRich (gap : ClosureSeparation) {B s t u Z y e : ℕ}
    (hb : 257 ≤ B) (hs : sixCap B ≤ s) (ht : 64 ≤ t) (hs' : s = 3*t/4)
    (hu : 5*u < 2*t^2) (hz : 0 < Z) (hm : Z ≤ u+3) (he : 0 < e)
    (hc : y+e = 3^t*Z) (hv : e^2 < y) : Rich B y := by
  obtain ⟨h1,h2,h3⟩ := cutShiftScale ht hs' hu
  have hl := hm.trans h1
  have hh := Nat.mul_le_mul_left (3^t) hl
  exact cutShiftRich gap hb hs h2 hz hl (by omega) he hc h3 (by omega)

theorem cutRootSplit {B y a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : y ∣ a*b) (hr : Rich B y) :
    B < (hitAbove B a 1 ∪ hitAbove B b 1).card := by
  have hl := hitsCover B a 1 ha
  have hk := hitsCover B b 1 hb
  apply hr
  constructor
  · intro p hp hq hu
    exact Finset.mem_union.mpr ((hp.dvd_mul.mp (hq.trans hd)).imp
      (fun h => hl.1 p hp h hu) (fun h => hk.1 p hp h hu))
  · intro p hp q hq hv hu
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hp).imp
      (fun h => hl.2 p h q hq hv hu) (fun h => hk.2 p h q hq hv hu))

theorem cutCommonCore {B y a b : ℕ} (hr : Rich B y) (hd : y ∣ a*b)
    (ha : 0 < a) (hb : 0 < b) :
    B < (hitAbove B a 1).card + (hitAbove B b 1 \ hitAbove B a 1).card := by
  have h := cutRootSplit ha hb hd hr
  have he : hitAbove B a 1 ∪ hitAbove B b 1 =
      hitAbove B a 1 ∪ (hitAbove B b 1 \ hitAbove B a 1) := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff]
    by_cases hh : i ∈ hitAbove B a 1 <;> simp [hh]
  rw [he] at h
  exact h.trans_le (Finset.card_union_le _ _)
/-- Replacing a single large prime loses at most the initial value divided by the cutoff. -/
theorem cutOneLoss {R N p f : ℕ} (hp : R ≤ p) (h : f*p ≤ N) :
    R*(f*p) ≤ R*(f*(p-1))+N := by
  rcases Nat.eq_zero_or_pos p with he|he
  · simp [he]
  have hh : R*f ≤ N := by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left f hp).trans h
  rw [show f*p=f*(p-1)+f by rw [← Nat.mul_succ,show (p-1).succ = p by omega],Nat.mul_add]
  exact Nat.add_le_add_left hh _

/-- After all large labels are removed the logarithmic gap still forces many hits. -/
theorem cutBandRich (gap : ClosureSeparation) {B s t Z y w L e : ℕ}
    (hb : 257 ≤ B) (hs : sixCap B ≤ s) (hm : 3^t ≤ 2^(s*s))
    (hz : 0 < Z) (hu : Z ≤ s*s) (hw : 0 < w) (he : 0 < e)
    (hc : y+e = 3^t*Z) (hed : 2^s*e ≤ s*3^t) (hle : w ≤ y)
    (hl : 2^(2*s)*y ≤ 2^(2*s)*w+L*y) (hk : L*Z ≤ s*2^s) : Rich B w := by
  have hsb := (capOrder B).1.trans ((capOrder B).2.trans hs)
  have hp : ShortSlopes s (3^t) := by
    intro p hq hpd
    exact ⟨1,show 4 ≤ s by omega,hq.dvd_of_dvd_pow hpd⟩
  by_contra hn
  have hx := gap B s (3^t) Z w hb hs (Nat.pow_pos (by decide)) hp hm hz (by omega) hw hn
    (fun h => by have := peelLe h;omega)
  rw [show Nat.dist w (3^t*Z)=y-w+e by unfold Nat.dist;omega,Nat.mul_add,Nat.mul_assoc] at hx
  have hv : L*y ≤ 2^s*(s*3^t) := by
    calc
      _ ≤ L*(3^t*Z) := Nat.mul_le_mul_left L (by omega)
      _ = L*Z*3^t := by ring
      _ ≤ s*2^s*3^t := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  have hd : 2^s*(y-w) ≤ s*3^t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^s from Nat.pow_pos (by decide))
    rw [← Nat.mul_assoc,← pow_add,← two_mul,Nat.mul_sub]
    omega
  omega

/-- Each step pays one binary position; all new primes remain in the original closure. -/
theorem cutBandPeel {B R L : ℕ} {S : Finset ℕ} (hb : 2 ≤ B) (hr : B ≤ R) (hn : ∀ p ∈ S, 1 < p)
    (y j : ℕ) (hy : 0 < y) (hl : y < 2^L) (hj : 2^j ∣ y) (hs : Covers B y S) :
    ∃ w : ℕ, 0 < w ∧ w ≤ y ∧ R*y ≤ R*w+(L-j)*y ∧ Covers B w (S.filter (· ≤ R)) := by
  induction y using Nat.strong_induction_on generalizing j with
  | ind y ih =>
    by_cases hx : ∃ p : ℕ, p.Prime ∧ p ∣ y ∧ R < p
    · obtain ⟨p,hp,hd,hpR⟩ := hx
      obtain ⟨f,hf⟩ := hd
      have hjL : j < L := lt_of_not_ge (fun h => (not_le.mpr hl)
        ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.le_of_dvd hy hj)))
      have hpf : y=f*p := hf.trans (Nat.mul_comm p f)
      have hf0 : 0 < f := Nat.pos_of_dvd_of_pos (show f ∣ y by rw [hf];exact dvd_mul_left _ _) hy
      have hlt : f*(p-1) < y := by rw [hpf];exact Nat.mul_lt_mul_of_pos_left (by omega) hf0
      have hd2 : 2 ∣ p-1 := by obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega);exact ⟨i,by omega⟩
      have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
        (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega)
      rw [hf] at hj
      have hdj : 2^j ∣ f := (hcop.symm.pow_left j).dvd_of_dvd_mul_left hj
      have hnew : Covers B (f*(p-1)) S := by
        refine ⟨?_,hs.2⟩
        intro q hq hqf hqB
        rcases hq.dvd_mul.mp hqf with h|h
        · exact hs.1 q hq (h.trans (by rw [hf];exact dvd_mul_left _ _)) hqB
        · exact hs.2 p (hs.1 p hp (by rw [hf];exact dvd_mul_right _ _) (by omega)) q hq h hqB
      obtain ⟨w,hw,hle,hloss,hwc⟩ := ih _ hlt (j+1) (Nat.mul_pos hf0 (by omega))
        (hlt.trans hl) (by rw [pow_succ];exact Nat.mul_dvd_mul hdj hd2) hnew
      refine ⟨w,hw,hle.trans hlt.le,?_,hwc⟩
      have h1 := cutOneLoss (f:=f) hpR.le hpf.ge
      rw [← hpf] at h1
      have h2 := Nat.mul_le_mul_left (L-(j+1)) hlt.le
      rw [show L-j=L-(j+1)+1 by omega,Nat.succ_mul]
      omega
    · refine ⟨y,hy,le_rfl,Nat.le_add_right _ _,?_,?_⟩
      · intro p hp hd hB
        exact Finset.mem_filter.mpr ⟨hs.1 p hp hd hB,le_of_not_gt (fun h => hx ⟨p,hp,hd,h⟩)⟩
      · intro p hp q hq hd hB
        obtain ⟨hh,hpR⟩ := Finset.mem_filter.mp hp
        have hv := hs.2 p hh q hq hd hB
        have hn := hn p hh
        have := Nat.le_of_dvd (show 0 < p-1 by omega) hd
        exact Finset.mem_filter.mpr ⟨hv,by omega⟩

theorem cutBandCount (gap : ClosureSeparation) {B s t Z y L e : ℕ}
    (hb : 257 ≤ B) (hs : sixCap B ≤ s) (hr : B ≤ 2^(2*s))
    (hm : 3^t ≤ 2^(s*s)) (hz : 0 < Z) (hu : Z ≤ s*s) (hy : 0 < y) (he : 0 < e)
    (hc : y+e = 3^t*Z) (hed : 2^s*e ≤ s*3^t) (hl : y < 2^L) (hk : L*Z ≤ s*2^s) :
    B < ((hitAbove B y 1).filter (· ≤ 2^(2*s))).card := by
  have ht : ∀ p ∈ hitAbove B y 1, 1 < p := by
    intro p hp
    have hv : B < p := (Finset.mem_filter.mp hp).2
    omega
  obtain ⟨w,hw,hle,h1,h2⟩ := cutBandPeel (by omega) hr ht y 0 hy hl
    (by simp) (hitsCover B y 1 hy)
  rw [Nat.sub_zero] at h1
  exact cutBandRich gap hb hs hm hz hu hw he hc hed hle h1 hk _ h2

theorem cutBandRoom (s : ℕ) (hs : 32 ≤ s) : 2*s^3 ≤ 2^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2]
    have h1 := Nat.mul_le_mul_left (s*s) hs
    have h2 := Nat.mul_le_mul_left s hs
    nlinarith

theorem sevenSeedBand (gap : ClosureSeparation) : ∃ u : ℕ,
    after 52969 0+6 = 3^u*(2*u+6) ∧ ∀ s : ℕ, 2*u+6 ≤ s*s → s ≤ u →
      forestFloor < ((hitAbove forestFloor (after 52969 0) 1).filter (· ≤ 2^(2*s))).card := by
  obtain ⟨x,hx,hf⟩ := lastEleven
  let u := x+10
  have he : after 52969 0+6 = 3^u*(2*u+6) := by
    change finish 52969 0+6 = _
    rw [hf,eleven,Nat.mul_comm]
  refine ⟨u,he,?_⟩
  intro s hs hv'
  have hb := edgeFloorSpec.1.trans forestFloorSpec.1.le
  have hd := (capOrder forestFloor).1.trans (capOrder forestFloor).2
  have hv : sixCap forestFloor ≤ s := by
    have hq := squareRoom (sixCap forestFloor) (by omega)
    have hl : E (sixCap forestFloor) ≤ T (2*longHorizon+85) := by
      unfold forestFloor
      rw [sixTower,← Tstep]
      exact tm.monotone (by omega)
    have hy : sixCap forestFloor*sixCap forestFloor ≤ s*s := by unfold u at hs;omega
    exact le_of_not_gt (fun h => hy.not_gt (Nat.mul_self_lt_mul_self h))
  have h0 : 32 ≤ s := by omega
  have hr := cutBandRoom s h0
  have h1 : s ≤ 2^s := (Nat.lt_two_pow_self).le
  have h2 : 2^s ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 3^u ≤ 2^(s*s) := by
    have h := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) u
    rw [← pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · apply cutBandCount (s:=s) (L:=s*s+s) gap hb hv (by omega) hm (by omega) hs (afterPos 0)
      (by decide : 0 < 6) he
    · rw [Nat.mul_comm (2^s)]
      exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) s).trans
        (Nat.pow_le_pow_right (by decide) hv'))
    · rw [pow_add]
      have hz : 2*u+6 ≤ 2^s := hs.trans (le_trans (by nlinarith : s*s ≤ 2*s^3) hr)
      exact (by omega : after 52969 0 < 3^u*(2*u+6)).trans_le (Nat.mul_le_mul hm hz)
    · exact (Nat.mul_le_mul (by nlinarith : s*s+s ≤ 2*s*s) hs).trans
        (by rw [show 2*s*s*(s*s)=s*(2*s^3) by ring];exact Nat.mul_le_mul_left _ hr)

/-- One replacement on the normalized cuts retains inclusion of the reduced closures. -/
theorem cutCarry {B p x y F D M : ℕ} (hp : p.Prime) (hm : 0 < M) (hpM : M < p)
    (hF : F ∣ M) (hD : F ∣ D) (hx : 0 < F) (hy : 0 < y)
    (hr : p ∣ F*x) (hv : D*y ∣ F*x*(p-1)) (h0 : 0 < x) :
    hitAbove B y 1 ⊆ hitAbove B x 1 := by
  have hn : ¬p ∣ F := fun hd => hpM.not_ge (Nat.le_of_dvd hx hd |>.trans
    (Nat.le_of_dvd hm hF))
  have hpx := (hp.dvd_mul.mp hr).resolve_left hn
  have ht : F*y ∣ F*(x*(p-1)) := by
    rw [← Nat.mul_assoc];exact (Nat.mul_dvd_mul hD (dvd_refl y)).trans hv
  have hh := (Nat.mul_dvd_mul_iff_left hx).mp ht
  have hs := hitsCover B x 1 h0
  apply hitsMinimal hy
  refine ⟨?_,hs.2⟩
  intro q hq hqd hB
  rcases hq.dvd_mul.mp (hqd.trans hh) with hd|hd
  · exact hs.1 q hq hd hB
  · have := Nat.le_of_dvd (show 0 < p-1 by have := hp.one_lt;omega) hd
    exact hs.2 p (hs.1 p hp hpx (by omega)) q hq hd hB

theorem cutLastLarge {Q T p m M : ℕ} (hm : 2 ≤ M) (hp : T < p) (hq : Q < T^2)
    (ht : 0 < T) (h : T*m*M < Q*(p+1)) : m < p^2 := by
  have hi := (Nat.mul_le_mul_left (T*m) hm).trans_lt h
  have hj := hi.trans_le (Nat.mul_le_mul_right (p+1) hq.le)
  rw [pow_two T, Nat.mul_assoc T T, Nat.mul_assoc T m] at hj
  have hh := Nat.lt_of_mul_lt_mul_left hj
  have hl := Nat.mul_le_mul hp.le (show p+1 ≤ p*2 by omega)
  rw [← Nat.mul_assoc,← pow_two] at hl
  exact Nat.lt_of_mul_lt_mul_right (hh.trans_le hl)

end Googology.PFR
