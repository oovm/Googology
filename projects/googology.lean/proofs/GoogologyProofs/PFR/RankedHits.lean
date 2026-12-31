module
public import GoogologyProofs.PFR.SevenShift
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Googology.PFR

/-! ## Bounds for successive distinct hits of a shifted ternary product -/

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- Cost of the available logarithms; a prime is charged only once. -/
def rankWeight (l : ℕ) (S : Finset ℕ) : ℕ :=
  2^(6*S.card+50) * l^2 * ∏ p ∈ S, (Nat.log 2 p + 1)

/-- A budget for the first j distinct primes, before adjoining one more. -/
def rankCap (l b : ℕ) : ℕ → ℕ
  | 0 => 2^56 * l^2 * b
  | j+1 => 1024 * rankCap l b j ^ 2

/-- An integer separation input. No condition on the hits of the initial value. -/
def RankGap : Prop :=
  ∀ {l t Z a b w K : ℕ} {S : Finset ℕ}, 4 ≤ l → t < 2^l → 0 < Z → Z ≤ 2^(l+2) →
    0 < a → a < 2^b → 0 < w → a*w < 3^t*Z → a*w < 2^(4*2^l) →
    (∀ p : ℕ, p.Prime → p ∣ w → 3 < p → p ∈ S) →
    4 * rankWeight l S * b ≤ K → 3^t*Z < 2^K * (3^t*Z-a*w)

theorem rankCapMono {l b : ℕ} (hl : 4 ≤ l) (hb : 0 < b) : Monotone (rankCap l b) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [rankCap]
  have h : 0 < rankCap l b j := by
    induction j with
    | zero => rw [rankCap]; positivity
    | succ j ih => rw [rankCap]; positivity
  nlinarith

theorem rankFloor {l b : ℕ} (hl : 4 ≤ l) (hb : 0 < b) (j : ℕ) : l+4 ≤ rankCap l b j := by
  apply le_trans _ (rankCapMono hl hb (Nat.zero_le j))
  rw [rankCap]
  have : 2 ≤ (2:ℕ)^56 := by decide
  apply le_trans _ (Nat.le_mul_of_pos_right _ hb)
  nlinarith [Nat.mul_le_mul_right (l^2) this]

theorem rankInsert {l b K p : ℕ} {S : Finset ℕ} (hk : 1 ≤ K) (hp : p ∉ S)
    (hb : p ≤ 2^(2*K)) (hs : 4 * rankWeight l S * b ≤ K) :
    4 * rankWeight l (insert p S) * b ≤ 1024 * K^2 := by
  have hv := Nat.log_mono_right (b:=2) hb
  rw [Nat.log_pow (by decide : 1 < 2)] at hv
  have hw : rankWeight l (insert p S) = 64 * rankWeight l S * (Nat.log 2 p + 1) := by
    unfold rankWeight
    rw [Finset.card_insert_of_notMem hp,Finset.prod_insert hp,
      show 6*(S.card+1)+50=6*S.card+50+6 by omega,pow_add]
    ring
  rw [hw]
  have ha := Nat.mul_le_mul hs (show Nat.log 2 p + 1 ≤ 3*K by omega)
  nlinarith

theorem rankError {K t Z y e : ℕ} (ht : 4*K ≤ t) (hz : 0 < Z)
    (he : e^2 < y) (hc : y+e = 3^t*Z) : 2^(2*K)*e ≤ 3^t*Z := by
  have hm : 2^(4*K) ≤ 3^t*Z := (Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) t).trans (Nat.le_mul_of_pos_right _ hz))
  have hv := Nat.mul_le_mul hm (show e^2 ≤ 3^t*Z by omega)
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [mul_mul_mul_comm,← pow_add,show 2*K+2*K=4*K by omega,← sq e]
  exact hv

theorem rankLoss {M K A w y e : ℕ} (hb : A+1 ≤ 2^K) (hc : y+e = M)
    (he : 2^(2*K)*e ≤ M) (hw : 2^(2*K)*y ≤ 2^(2*K)*w + A*y) :
    2^K * (M-w) ≤ M := by
  have hv : 2^(2*K)*M ≤ 2^(2*K)*w + 2^K*M := by
    have hz := Nat.mul_le_mul_left A (show y ≤ M by omega)
    have hm := Nat.mul_le_mul_right M hb
    rw [Nat.succ_mul] at hm
    have hh := congrArg (fun z => 2^(2*K)*z) hc
    simp only [Nat.mul_add] at hh
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^K)
  rw [← Nat.mul_assoc,← pow_add,show K+K=2*K by omega,Nat.mul_sub]
  omega

theorem rankSize {l t Z y e : ℕ} (hl : 4 ≤ l) (ht : t < 2^l)
    (hz : Z ≤ 2^(l+2)) (he : 0 < e) (hc : y+e = 3^t*Z) : y < 2^(4*2^l) := by
  have hv := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) t
  rw [← pow_mul] at hv
  have hm := Nat.mul_le_mul hv hz
  rw [← pow_add] at hm
  have hh : l < 2^l := Nat.lt_two_pow_self
  exact (by omega : y < 3^t*Z).trans_le (hm.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem rankDebit {l K : ℕ} (hk : l+4 ≤ K) : 4*2^l+1 ≤ 2^K := by
  have hp : 0 < (2:ℕ)^l := by positivity
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [pow_add,show (2:ℕ)^4=16 by decide] at hv
  omega

theorem rankUpper (l b j : ℕ) : 1024 * rankCap l b j = (2^66 * l^2 * b)^(2^j) := by
  induction j with
  | zero => rw [rankCap,pow_zero,pow_one]; ring
  | succ j ih => rw [rankCap,pow_succ (2:ℕ) j,pow_mul,← ih]; ring

theorem rankSmall {l h j : ℕ} (hh : l < 2^h) (hj : 4*((66+2*h)*2^j) < l) :
    (1024 * rankCap l 1 j)^4 ≤ 2^(l-1) := by
  have hv : 2^66*l^2 ≤ 2^(66+2*h) := by
    rw [pow_add, Nat.mul_comm 2 h, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh.le 2)
  have hm := Nat.pow_le_pow_left hv (2^j)
  rw [← pow_mul] at hm
  rw [rankUpper, Nat.mul_one]
  have ha := Nat.pow_le_pow_left hm 4
  rw [← pow_mul 2 ((66+2*h)*2^j) 4] at ha
  exact ha.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem rankRoom {l h j : ℕ} (hh : 2^(h-1) ≤ l)
    (hj : j + (Nat.log 2 (66+2*h)+1) + 3 ≤ h) : 4*((66+2*h)*2^j) < l := by
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (66+2*h)
  have hv := Nat.mul_lt_mul_of_pos_right hb (by positivity : 0 < (2:ℕ)^j)
  have ha := Nat.mul_lt_mul_of_pos_left hv (by decide : 0 < 2^2)
  rw [← pow_add,← pow_add] at ha
  exact ha.trans_le ((Nat.pow_le_pow_right (by decide) (by omega)).trans hh)

theorem rankScale {l h u t j : ℕ} (hlo : 2^(l-1) ≤ u) (hh : l < 2^h)
    (hj : 4*((66+2*h)*2^j) < l) (ht : 5*u < 2*t^2) : 4 * rankCap l 1 j ≤ t := by
  have hv := (rankSmall hh hj).trans hlo
  have hr : (4 * rankCap l 1 j)^2 ≤ (1024 * rankCap l 1 j)^4 := by
    have ha := Nat.pow_le_pow_left (show 4 * rankCap l 1 j ≤ 1024 * rankCap l 1 j by omega) 2
    exact ha.trans (by rw [show 4=2*2 by decide, pow_mul];exact Nat.le_self_pow (by decide) _)
  by_contra! hn
  have hd := Nat.pow_le_pow_left hn.le 2
  omega

/-- Subtract only small labels, after bounding the ranks above three. -/
theorem rankTrim {y j B R : ℕ}
    (hj : j < ((hitAbove 3 y 1).filter (· ≤ R)).card) :
    j < ((hitAbove B y 1).filter (· ≤ R)).card + B := by
  let S := (hitAbove 3 y 1).filter (· ≤ R)
  have ha : S \ Finset.Icc 1 B ⊆ (hitAbove B y 1).filter (· ≤ R) := by
    intro p hp
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hw,hr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,h3⟩ := Finset.mem_filter.mp hw
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy,by omega⟩,hr⟩
  have hv := Finset.card_le_card_sdiff_add_card (s:=S) (t:=Finset.Icc 1 B)
  rw [Nat.card_Icc] at hv
  exact hj.trans_le (hv.trans (Nat.add_le_add (Finset.card_le_card ha) (by omega)))

theorem rankDeleted {S A : Finset ℕ} {j B : ℕ} (hj : j < S.card + B) :
    j < (S \ A).card + A.card + B := by
  exact hj.trans_le (Nat.add_le_add_right Finset.card_le_card_sdiff_add_card _)

theorem rankLogRoom {d h : ℕ} (hd : 32 ≤ d) (hh : 2*d ≤ h) :
    d + (Nat.log 2 (66+2*h)+1) + 3 ≤ h := by
  have hz : 32 ≤ h-d := by omega
  have hm : 66+4*(h-d) < 2^(h-d-3) := by
    generalize h-d = k at hz ⊢
    induction k,hz using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show k+1-3=k-3+1 by omega,pow_succ]
      omega
  have hs := Nat.pow_log_le_self 2 (show 66+2*h ≠ 0 by omega)
  have hx : Nat.log 2 (66+2*h) < h-d-3 := by
    apply lt_of_not_ge
    intro hv
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv
    omega
  omega

/-- Any set within budget misses a hit below the next cutoff. -/
theorem rankEscape (gap : RankGap) {l K t Z a b y e : ℕ} {S : Finset ℕ}
    (hl : 4 ≤ l) (ht : t < 2^l) (hz : 0 < Z) (hu : Z ≤ 2^(l+2))
    (ha : 0 < a) (hab : a < 2^b) (he : 0 < e) (hs : e^2 < a*y) (hc : a*y+e = 3^t*Z)
    (hf : l+4 ≤ K) (hk : 4*K ≤ t) (hb : 4 * rankWeight l S * b ≤ K) :
    ∃ p ∈ hitAbove 3 y 1, p ≤ 2^(2*K) ∧ p ∉ S := by
  have hn : ∀ p ∈ hitAbove 3 y 1, 1 < p := by
    intro p hp
    have hv : 3 < p := (Finset.mem_filter.mp hp).2
    omega
  have hr : 3 ≤ 2^(2*K) := (by decide : 3 ≤ 2^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hy : 0 < y := Nat.pos_of_mul_pos_left (show 0 < a*y by omega)
  have hm := rankSize hl ht hu he hc
  obtain ⟨w,hw,hw',hd,hc'⟩ := cutBandPeel (by decide) hr hn y 0 hy
    ((Nat.le_mul_of_pos_left y ha).trans_lt hm)
    (by simp) (hitsCover 3 y 1 hy)
  rw [Nat.sub_zero] at hd
  have hc1 := Nat.mul_le_mul_left a hd
  rw [Nat.mul_add,mul_left_comm a,mul_left_comm a (2^(2*K)),mul_left_comm a (4*2^l)] at hc1
  have hle := Nat.mul_le_mul_left a hw'
  have hL := rankLoss (rankDebit hf) hc (rankError hk hz hs hc) hc1
  by_contra! hx
  refine hL.not_gt (gap hl ht hz hu ha hab hw (by omega) (hle.trans_lt hm) ?_ hb)
  intro p hp hpw hp3
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (hc'.1 p hp hpw hp3)
  exact hx p h1 h2

/-- Keep the cost of the chosen set, rather than recharging every earlier hit at the new cap. -/
theorem rankSelect (gap : RankGap) {l j t Z a b y e : ℕ}
    (hl : 4 ≤ l) (ht : t < 2^l) (hz : 0 < Z) (hu : Z ≤ 2^(l+2))
    (ha : 0 < a) (hab : a < 2^b) (hb0 : 0 < b)
    (he : 0 < e) (hs : e^2 < a*y) (hc : a*y+e = 3^t*Z) (hk : 4*rankCap l b j ≤ t) :
    ∃ S : Finset ℕ, S ⊆ (hitAbove 3 y 1).filter (· ≤ 2^(2*rankCap l b j)) ∧
      S.card = j+1 ∧ 4 * rankWeight l S * b ≤ rankCap l b (j+1) := by
  have hstep : ∀ j : ℕ, 4*rankCap l b j ≤ t → ∀ S : Finset ℕ,
      S ⊆ (hitAbove 3 y 1).filter (· ≤ 2^(2*rankCap l b j)) →
      S.card = j → 4 * rankWeight l S * b ≤ rankCap l b j →
      ∃ V : Finset ℕ, V ⊆ (hitAbove 3 y 1).filter (· ≤ 2^(2*rankCap l b j)) ∧
        V.card = j+1 ∧ 4 * rankWeight l V * b ≤ rankCap l b (j+1) := by
    intro j hk S hS hn hb
    have hf := rankFloor hl hb0 j
    obtain ⟨p,hp,hr,hx⟩ := rankEscape gap hl ht hz hu ha hab he hs hc hf hk hb
    exact ⟨insert p S,Finset.insert_subset (Finset.mem_filter.mpr ⟨hp,hr⟩) hS,
      (Finset.card_insert_of_notMem hx).trans (by rw [hn]),rankInsert (by omega) hx hr hb⟩
  induction j with
  | zero =>
    apply hstep 0 hk ∅ (Finset.empty_subset _) rfl
    simp only [rankWeight,Finset.card_empty,Finset.prod_empty,Nat.mul_zero,Nat.zero_add,
      Nat.mul_one,rankCap]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  | succ j ih =>
    have hm : rankCap l b j ≤ rankCap l b (j+1) := rankCapMono hl hb0 (Nat.le_succ j)
    obtain ⟨S,hS,hn,hb⟩ := ih ((Nat.mul_le_mul_left _ hm).trans hk)
    refine hstep (j+1) hk S ?_ hn hb
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (hS hp)
    exact Finset.mem_filter.mpr ⟨h1,h2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- Common ranks of the last cut and all supersets of its closure. -/
theorem rankCommon (gap : RankGap) {l h u t Z y e j B : ℕ}
    (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l)
    (hh : 2^(h-1) ≤ l) (hh' : l < 2^h)
    (hj : j + (Nat.log 2 (66+2*h)+1) + 3 ≤ h)
    (ht : t ≤ u) (hv : 5*u < 2*t^2) (hz : 0 < Z) (hu : Z ≤ 2*u+6)
    (he : 0 < e) (hs : e^2 < y) (hc : y+e = 3^t*Z) :
    ∃ S : Finset ℕ, j < S.card + B ∧
      ∀ x : ℕ, hitAbove B y 1 ⊆ hitAbove B x 1 →
        S ⊆ (hitAbove B x 1).filter (· ≤ 2^(2*rankCap l 1 j)) := by
  have hZ : Z ≤ 2^(l+2) := by
    have hp : l < 2^l := Nat.lt_two_pow_self
    rw [pow_add,show (2:ℕ)^2=4 by decide]
    omega
  have hk := rankScale hlo hh' (rankRoom hh hj) hv
  obtain ⟨S,hS,hn,_⟩ := rankSelect gap hl (ht.trans_lt hup) hz hZ (by decide : 0 < 1)
    (by decide : 1 < 2^1) (by decide) he (by simpa only [one_mul] using hs : e^2 < 1*y)
    (by simpa only [one_mul] using hc) hk
  have hs' := Finset.card_le_card hS
  rw [hn] at hs'
  refine ⟨_,rankTrim (B:=B) hs',?_⟩
  intro x hx p hp
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hx ha,hb⟩

/-- At least two iterated binary lengths survive a lower bound by a double tower. -/
theorem rankLengths {u a : ℕ} (hu : 2^(2^a) ≤ u) :
    ∃ l h : ℕ, 2^(l-1) ≤ u ∧ u < 2^l ∧ 2^(h-1) ≤ l ∧ l < 2^h ∧ a < h := by
  let l := Nat.log 2 u + 1
  have hv : 2^a < l := Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hu)
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hv.le
  have hz : 0 < 2^(2^a) := by positivity
  refine ⟨l,Nat.log 2 l+1,?_,Nat.lt_pow_succ_log_self (by decide) u,?_,
    Nat.lt_pow_succ_log_self (by decide) l,Nat.lt_succ_of_le hh⟩
  · exact Nat.pow_log_le_self 2 (by omega)
  · exact Nat.pow_log_le_self 2 (by omega)

theorem rankBase {u l n : ℕ} (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u)
    (hn : n+6 = 3^u*(2*u+6)) :
    5*u < 2*u^2 ∧ 6^2 < n := by
  have hu : 8 ≤ u := (show 8 ≤ 2^3 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hlo)
  have h0 : 3^8 ≤ 3^u := Nat.pow_le_pow_right (by decide) hu
  have h1 := Nat.le_mul_of_pos_right (3^u) (by omega : 0 < 2*u+6)
  constructor
  · nlinarith
  · omega

theorem rankInput {u n l h B j : ℕ} (gap : RankGap)
    (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l)
    (hh : 2^(h-1) ≤ l) (hh' : l < 2^h)
    (hj : j + (Nat.log 2 (66+2*h)+1) + 3 ≤ h) (hn : n+6 = 3^u*(2*u+6)) :
    j < ((hitAbove B n 1).filter (· ≤ 2^(2*rankCap l 1 j))).card + B := by
  obtain ⟨hv,hs⟩ := rankBase hl hlo hn
  obtain ⟨S,hS,hx⟩ := rankCommon (B:=B) gap hl hlo hup hh hh' hj le_rfl hv
    (by omega : 0 < 2*u+6) le_rfl (by decide : 0 < 6) hs hn
  exact hS.trans_le (Nat.add_le_add_right (Finset.card_le_card (hx n (by rfl))) _)

theorem rankSeedLengths : ∃ u l h : ℕ, after 52969 0+6 = 3^u*(2*u+6) ∧
    4 ≤ l ∧ 2^(l-1) ≤ u ∧ u < 2^l ∧ 2^(h-1) ≤ l ∧ l < 2^h ∧
    4*forestFloor + (Nat.log 2 (66+2*h)+1) + 3 ≤ h := by
  obtain ⟨x,hx,hf⟩ := lastEleven
  let u := x+10
  have hn : after 52969 0+6 = 3^u*(2*u+6) := by
    change finish 52969 0+6 = _
    rw [hf,eleven,Nat.mul_comm]
  have hd := edgeFloorSpec.1.trans forestFloorSpec.1.le
  have ha : 8*forestFloor ≤ E forestFloor := by
    have hh := squareRoom forestFloor (by omega)
    have := Nat.mul_le_mul_right forestFloor hd
    omega
  have hu : 2^(2^(8*forestFloor)) ≤ u := by
    have h1 : 2^(8*forestFloor) ≤ E (E forestFloor) :=
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (exp_m.monotone ha)
    apply le_trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (exp_m.monotone h1))
    unfold forestFloor
    rw [← Tstep,← Tstep,← Tstep]
    exact (tm.monotone (show longHorizon+2+1+1+1 ≤ 2*longHorizon+85 by omega)).trans
      (hx.trans (Nat.le_add_right _ _))
  obtain ⟨l,h,hl,hl',hh,hh',hd'⟩ := rankLengths hu
  have hp : h-1 < 2^(h-1) := Nat.lt_two_pow_self
  exact ⟨u,l,h,hn,by omega,hl,hl',hh,hh',rankLogRoom (by omega) (by omega)⟩

/-- The actual first feedback, with arbitrary threshold, rank and deleted labels. -/
theorem rankedSeed (gap : RankGap) : ∃ u l h : ℕ, after 52969 0+6 = 3^u*(2*u+6) ∧
    2^(l-1) ≤ u ∧ u < 2^l ∧ 2^(h-1) ≤ l ∧ l < 2^h ∧
    4*forestFloor + (Nat.log 2 (66+2*h)+1) + 3 ≤ h ∧
    ∀ (j B : ℕ) (A : Finset ℕ), j + (Nat.log 2 (66+2*h)+1) + 3 ≤ h →
      (1024*rankCap l 1 j)^4 ≤ u ∧
      j < (((hitAbove B (after 52969 0) 1).filter (· ≤ 2^(2*rankCap l 1 j))) \ A).card +
        A.card + B := by
  obtain ⟨u,l,h,hn,hl,hlo,hup,hh,hh',hd⟩ := rankSeedLengths
  refine ⟨u,l,h,hn,hlo,hup,hh,hh',hd,?_⟩
  intro j B A hj
  exact ⟨(rankSmall hh' (rankRoom hh hj)).trans hlo,
    rankDeleted (rankInput gap hl hlo hup hh hh' hj hn)⟩

/-- Remove exactly the part of the cut supplied by the outside cofactor. -/
theorem rankQuotient {y q v : ℕ} (hy : 0 < y) (hd : y ∣ q*v) :
    y / Nat.gcd y q ∣ v := by
  have ha := Nat.gcd_pos_of_pos_left q hy
  apply (Nat.coprime_div_gcd_div_gcd ha).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left ha).mp
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left y q),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right y q)]
  exact hd

theorem rankDivisorHits {x y B : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : x ∣ y) :
    hitAbove B x 1 ⊆ hitAbove B y 1 := by
  have h := hitsCover B y 1 hy
  exact hitsMinimal hx ⟨fun p hp hp' => h.1 p hp (hp'.trans hd),h.2⟩

/-- Force simultaneous hits in the cut and a specified branch, without subtracting
    the number of hits supplied by the cofactor. -/
theorem rankedBranch (gap : RankGap) {l b t Z y e j B q v : ℕ}
    (hl : 4 ≤ l) (ht : t < 2^l) (hz : 0 < Z) (hu : Z ≤ 2^(l+2))
    (he : 0 < e) (hs : e^2 < y) (hc : y+e = 3^t*Z)
    (hv : 0 < v) (hd : y ∣ q*v) (hb : Nat.gcd y q < 2^b) (hk : 4*rankCap l b j ≤ t) :
    j < (((hitAbove B y 1) ∩ (hitAbove B v 1)).filter (· ≤ 2^(2*rankCap l b j))).card + B := by
  have hy : 0 < y := by omega
  have ha := Nat.gcd_pos_of_pos_left q hy
  have hb0 : 0 < b := by by_contra! h;rw [show b=0 by omega,pow_zero] at hb;omega
  let x := y / Nat.gcd y q
  have hx : Nat.gcd y q * x = y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y q)
  have hx0 : 0 < x := Nat.pos_of_mul_pos_left (by rw [hx];exact hy : 0 < Nat.gcd y q * x)
  obtain ⟨S,hS,hn,_⟩ := rankSelect gap hl ht hz hu ha hb hb0 he
    (by rw [hx];exact hs : e^2 < Nat.gcd y q * x) (by rw [hx];exact hc) hk
  have hh := Finset.card_le_card hS
  rw [hn] at hh
  refine (rankTrim (B:=B) hh).trans_le (Nat.add_le_add_right (Finset.card_le_card ?_) _)
  intro p hp
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
  have hxy : x ∣ y := ⟨_,hx.symm.trans (Nat.mul_comm _ _)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨rankDivisorHits hx0 hy hxy h1,
    rankDivisorHits hx0 hv (rankQuotient hy hd) h1⟩,h2⟩

/-- Sparse intersection forces an explicit lower bound on the cofactor's bit length. -/
theorem rankSparseCost (gap : RankGap) {l b t Z y e j B q v : ℕ}
    (hl : 4 ≤ l) (ht : t < 2^l) (hz : 0 < Z) (hu : Z ≤ 2^(l+2))
    (he : 0 < e) (hs : e^2 < y) (hc : y+e = 3^t*Z)
    (hv : 0 < v) (hd : y ∣ q*v) (hb : Nat.gcd y q < 2^b)
    (hm : (((hitAbove B y 1) ∩ (hitAbove B v 1)).filter (· ≤ 2^(2*rankCap l b j))).card + B ≤ j) :
    256*t < (2^66 * l^2 * b)^(2^j) := by
  have hh : t < 4*rankCap l b j := lt_of_not_ge fun h =>
    hm.not_gt (rankedBranch gap hl ht hz hu he hs hc hv hd hb h)
  rw [← rankUpper]
  omega

theorem rankPrefixError {b u g v e M : ℕ} (hb : g < 2^b) (he : e ≤ 2*g)
    (hc : g*v+e = 3^u*M) (hm : 0 < M) (hu : 2*b+3 ≤ u) : e^2 < g*v := by
  have hx : e < 2^(b+1) := by rw [pow_succ];omega
  have hv : e^2 < 2^(2*b+2) := by
    rw [show 2*b+2=(b+1)*2 by omega,pow_mul]
    exact Nat.pow_lt_pow_left hx (by decide)
  have hd : e < 2^(2*b+2) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hw : 2^(2*b+3) ≤ 3^u*M := (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (Nat.le_mul_of_pos_right _ hm))
  rw [show 2*b+3=2*b+2+1 by omega,pow_succ] at hw
  omega

theorem rankPrefixStep {g r c : ℕ} (hr : r < 2*g) (hc : 2 ≤ c) :
    r + g*c < 2*(g*c) := by
  have := Nat.mul_le_mul_left g hc
  omega

theorem rankBitFloor {l b : ℕ} (hl : 4 ≤ l) (hb : 0 < b) (j : ℕ) :
    2*b+3 ≤ 4*rankCap l b j := by
  have hk := rankCapMono hl hb (Nat.zero_le j)
  rw [rankCap] at hk
  have h1 : 2 ≤ 2^56 * l^2 := by
    exact (by decide : 2 ≤ 2^56).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hh := Nat.mul_le_mul_right b h1
  omega

/-- A prefix needs no ternary peak if its accumulated cofactor fits the rank budget. -/
theorem rankedPrefix (gap : RankGap) {l b u g v e j B : ℕ}
    (hl : 4 ≤ l) (hup : u < 2^l) (hg : 0 < g) (hb : g < 2^b)
    (he : 0 < e) (hr : e ≤ 2*g) (hc : g*v+e = 3^u*(2*u+6))
    (hk : 4*rankCap l b j ≤ u) :
    j < ((hitAbove B v 1).filter (· ≤ 2^(2*rankCap l b j))).card + B := by
  have hb0 : 0 < b := by by_contra! h;rw [show b=0 by omega,pow_zero] at hb;omega
  have hz : 0 < 2*u+6 := by omega
  have hu : 2*u+6 ≤ 2^(l+2) := by
    have hp : l < 2^l := Nat.lt_two_pow_self
    rw [pow_add,show (2:ℕ)^2=4 by decide]
    omega
  have hs := rankPrefixError hb hr hc hz ((rankBitFloor hl hb0 j).trans hk)
  obtain ⟨S,hS,hn,_⟩ := rankSelect gap hl hup hz hu hg hb hb0 he hs hc hk
  have hh := Finset.card_le_card hS
  rw [hn] at hh
  exact rankTrim hh

/-- Transfer all multiplicities whose labels the target already covers. -/
theorem rankAbsorb {x v : ℕ} (hx : 0 < x) (hv : 0 < v)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → 3 < p → p ∈ hitAbove 3 v 1) :
    hitAbove 3 x 1 ⊆ hitAbove 3 v 1 := by
  exact hitsMinimal hx ⟨hs,(hitsCover 3 v 1 hv).2⟩

/-- The budget is charged only for the part of the cofactor outside the target. -/
theorem rankOutside (gap : RankGap) {l b t Z a x v e j B : ℕ}
    (hl : 4 ≤ l) (ht : t < 2^l) (hz : 0 < Z) (hu : Z ≤ 2^(l+2))
    (ha : 0 < a) (hb : a < 2^b) (he : 0 < e) (hs : e^2 < a*x)
    (hc : a*x+e = 3^t*Z) (hv : 0 < v)
    (hr : ∀ p : ℕ, p.Prime → p ∣ x → 3 < p → p ∈ hitAbove 3 v 1)
    (hk : 4*rankCap l b j ≤ t) :
    j < ((hitAbove B v 1).filter (· ≤ 2^(2*rankCap l b j))).card + B := by
  have hb0 : 0 < b := by by_contra! h;rw [show b=0 by omega,pow_zero] at hb;omega
  have hx : 0 < x := Nat.pos_of_mul_pos_left (show 0 < a*x by omega)
  obtain ⟨S,hS,hn,_⟩ := rankSelect gap hl ht hz hu ha hb hb0 he hs hc hk
  apply rankTrim
  have hsub := rankAbsorb hx hv hr
  rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,← hn]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp (hS hp)
  exact Finset.mem_filter.mpr ⟨hsub h1,h2⟩

theorem rankRootCover {p D : ℕ} (hp : p.Prime) :
    hitAbove 3 p 1 ⊆ insert p (Finset.Icc 4 D ∪ hitAbove D (p-1) 1) := by
  have hv := hitsCover D (p-1) 1 (Nat.sub_pos_of_lt hp.one_lt)
  apply hitsMinimal hp.pos
  constructor
  · intro q hq hqt _
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqt]
    exact Finset.mem_insert_self _ _
  · intro q hq r hr hqr h3
    apply Finset.mem_insert_of_mem
    by_cases h : r ≤ D
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega,h⟩)
    apply Finset.mem_union_right
    rcases Finset.mem_insert.mp hq with hq|hq
    · subst q;exact hv.1 _ hr hqr (by omega)
    rcases Finset.mem_union.mp hq with hq|hq
    · obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hq
      have := Nat.le_of_dvd (show 0 < q-1 by omega) hqr
      omega
    · exact hv.2 _ hq _ hr hqr (by omega)

/-- If the root has few descendants above D, all labels it already covers can be
    omitted from the lower bound on the outside cofactor. -/
theorem rankSparseRoot (gap : RankGap) {l b u p a x D : ℕ}
    (hl : 4 ≤ l) (hlo : 2^(l-1) ≤ u) (hup : u < 2^l)
    (hn : a*x+6 = 3^u*(2*u+6)) (ha : 0 < a) (hb : a < 2^b)
    (hp : p.Prime) (hd : 3 ≤ D) (hm : (hitAbove D (p-1) 1).card ≤ D)
    (hr : ∀ q : ℕ, q.Prime → q ∣ x → 3 < q → q ∈ hitAbove 3 p 1) :
    256*u < (2^66 * l^2 * b)^(2^(2*D-2)) := by
  have hs := (rankBase hl hlo hn).2
  have hb0 : 0 < b := by by_contra! h;rw [show b=0 by omega,pow_zero] at hb;omega
  have hu : 2*u+6 ≤ 2^(l+2) := by
    have hx : l < 2^l := Nat.lt_two_pow_self
    rw [pow_add,show (2:ℕ)^2=4 by decide]
    omega
  rw [← rankUpper]
  by_contra! h
  have hk : 4*rankCap l b (2*D-2) ≤ u := by omega
  obtain ⟨S,hS,hn',_⟩ := rankSelect gap hl hup (by omega : 0 < 2*u+6) hu ha hb hb0
    (by decide : 0 < 6) hs hn hk
  have hx : 0 < x := Nat.pos_of_mul_pos_left (by omega : 0 < a*x)
  have hh := Finset.card_le_card ((hS.trans (Finset.filter_subset _ _)).trans
    ((rankAbsorb hx hp.pos hr).trans (rankRootCover (D:=D) hp)))
  have hi := Finset.card_insert_le p (Finset.Icc 4 D ∪ hitAbove D (p-1) 1)
  have hj := Finset.card_union_le (Finset.Icc 4 D) (hitAbove D (p-1) 1)
  rw [Nat.card_Icc] at hj
  omega

end Googology.PFR
