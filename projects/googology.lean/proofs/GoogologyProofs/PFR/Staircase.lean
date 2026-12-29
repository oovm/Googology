module
public import GoogologyProofs.PFR.Feedback
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Googology.PFR

/-! # Prime-Factor Feedback Rewriting: an ordered height scan -/

noncomputable section
open Classical

/-- On primes, the maximum number of edges in a predecessor chain. -/
def height (p : ℕ) : ℕ := Nat.findGreatest (fun h => Tall h p) p

theorem heightSpec {p : ℕ} (hp : p.Prime) : Tall (height p) p :=
  Nat.findGreatest_spec (P:=fun h => Tall h p) (Nat.zero_le p) (show Tall 0 p from hp.one_lt)

theorem heightCeil {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : height p ≤ k) :
    ¬ Tall k (p-1) := by
  intro h
  have ht : Tall (k+1) p := ⟨p,hp,dvd_refl _,h⟩
  have hs := tallSize hp.pos ht
  have he : k+1 ≤ height p := Nat.le_findGreatest (by omega) ht
  omega

def D (s : ℕ) := A s 3

theorem dStep (s : ℕ) : D (s+1) = A s (D s) := by
  unfold D
  rw [aStep s 2, show A (s+1) 2 = A s 3 from hyperTwo s]

theorem dMono : StrictMono D := hyperLevel

/-- Level 1 is the initial lower sentinel; levels at least 2 have a numerical lower bound. -/
def move (s h : ℕ) : ℕ :=
  if h ≤ s then s else if h = s+1 ∧ 2 ≤ s then h else h-1

theorem moveGe (s h : ℕ) : s ≤ move s h := by unfold move; split_ifs <;> omega

def scan (s : ℕ) (w : List ℕ) := w.foldl move s

def word (n : ℕ) := n.primeFactorsList.map height

theorem wordStep {n : ℕ} (h : 1 < n) : word n = height n.minFac :: word (n/n.minFac) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  unfold word
  rw [Nat.add_comm 2 a, Nat.primeFactorsList]
  rfl

theorem scanGe (s : ℕ) (w : List ℕ) : s ≤ scan s w := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons h w ih => exact (moveGe s h).trans (ih _)

def Lower (s c : ℕ) := ∀ k : ℕ, s = k+2 → 2*D (k+1) ≤ c

theorem highJump {p : ℕ} (hp : p.Prime) (k c : ℕ) (h : height p = k+3) :
    2*D (k+1) ≤ finish p c := by
  have ht := heightSpec hp
  rw [h] at ht
  have hh := tallRise hp.pos ht c
  have h4 := aTwice k (A (k+1) 3)
  rw [← aStep, show (3:ℕ)+1 = 4 by rfl] at h4
  unfold D
  exact (by omega : 2*A (k+1) 3 ≤ A (k+1) 4).trans (((aMono _).monotone (by omega)).trans hh)

theorem lowerStep {p s c : ℕ} (hp : p.Prime) (hc : Lower s c) :
    Lower (move s (height p)) (finish p c) := by
  intro k hk
  unfold move at hk
  split_ifs at hk with h he
  · exact (hc k hk).trans (noDecrease _ _ hp.pos)
  · have ht := heightSpec hp
    rw [hk] at ht
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he.2
    have hj' : s = j+2 := by omega
    have hck : 2*D k ≤ c := by rw [show k = j+1 by omega]; exact hc j hj'
    exact (warmRise k p c hp.pos ht hck).le
  · exact highJump hp k c (by omega)

theorem lowerScan (n c s : ℕ) (hn : 0 < n) (hc : Lower s c) :
    Lower (scan s (word n)) (finish n c) := by
  induction n using Nat.strong_induction_on generalizing c s with
  | ind n ih =>
    by_cases h : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      rw [wordStep h, consume h]
      exact ih _ (Nat.div_lt_self hn hp.one_lt) _ _
        (Nat.div_pos (Nat.le_of_dvd hn (Nat.minFac_dvd n)) hp.pos) (lowerStep hp hc)
    · rw [finish, dite_eq_right h, show n = 1 by omega, word, Nat.primeFactorsList_one]
      exact hc

/-- The spare argument pays for the remaining prime occurrences. -/
def Upper (s n c : ℕ) := ∃ x : ℕ, n+5 ≤ x ∧ x+10*n < D (s-1) ∧ c ≤ A (s-1) x

theorem upperStay {p n c s : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n)
    (hs : 2 ≤ s) (ht : height p ≤ s) (hc : Upper s n c) :
    Upper s (n/p) (finish p c) := by
  obtain ⟨x,hx,hl,hc⟩ := hc
  have hpn := Nat.le_of_dvd hn hd
  have hq := Nat.div_lt_self hn hp.one_lt
  have h2 := Nat.mul_le_mul_right (n/p) hp.two_le
  rw [Nat.mul_div_cancel' hd] at h2
  refine ⟨x+5*p, by omega, by omega, ?_⟩
  let j := s-2
  have ht' : ¬ Tall (j+3) p := by
    intro he
    have hle : j+3 ≤ height p := Nat.le_findGreatest (P:=fun k => Tall k p)
      (by have := tallSize hp.pos he; omega) he
    unfold j at *
    omega
  rw [show s-1 = j+1 by unfold j; omega] at hc ⊢
  exact blockCap j (sharpBound j) _ _ _ hp.pos ht' (by omega) hc

theorem upperJump {p n c s r : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n)
    (hs : 2 ≤ s) (hr : s < r) (ht : height p ≤ r+1) (hc : Upper s n c) :
    Upper r (n/p) (finish p c) := by
  obtain ⟨x,hx,hl,hc⟩ := hc
  have hpn := Nat.le_of_dvd hn hd
  have hq := Nat.div_lt_self hn hp.one_lt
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
  · have h3 : x+3+10*(n/p) < D (s-1) := by omega
    exact (grows (aMono (s-1)) _ _).trans_lt (((aMono (s-1)) h3).trans_le
      ((dStep (s-1)).symm.le.trans (dMono.monotone (by omega))))
  · have hp1 := Nat.sub_pos_of_lt hp.one_lt
    have hst : ¬ Tall (r-1+2) (p-1) := heightCeil hp (by omega)
    rw [prime hp]
    exact (sharpBound (r-1) _ _ (Nat.pow_pos hp1) (boundPower _ _ hp1 t hst)).trans
      ((aMono _).monotone (hy.trans_eq hu))

theorem upperScan (n c s : ℕ) (hn : 0 < n) (hs : 2 ≤ s) (hc : Upper s n c) :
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
      · rw [move, ite_eq_left ht]; exact upperStay hp hn hd hs ht hc
      · apply upperJump hp hn hd hs _ _ hc <;> unfold move <;> split_ifs <;> omega
    · rw [finish, dite_eq_right h, show n = 1 by omega, word, Nat.primeFactorsList_one]
      change c < D s
      obtain ⟨x,_,hl,hc⟩ := hc
      exact hc.trans_lt (((aMono _) (by omega : x < D (s-1))).trans_eq
        ((dStep (s-1)).symm.trans (by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)])))

/-- The least starting score needed to reach level d after one letter h. -/
def back (h d : ℕ) : ℕ := if d ≤ 1 ∨ d < h then 1 else if h = d ∧ 3 ≤ d then d-1 else d

def need : List ℕ → ℕ → ℕ
  | [], d => max 1 d
  | h::w, d => back h (need w d)

theorem backIff (h d s : ℕ) (hs : 1 ≤ s) : back h d ≤ s ↔ d ≤ move s h := by
  unfold move back
  split_ifs <;> omega

theorem needIff (w : List ℕ) (d s : ℕ) (hs : 1 ≤ s) : need w d ≤ s ↔ d ≤ scan s w := by
  induction w generalizing s with
  | nil => simp [need,scan,hs]
  | cons h w ih =>
    rw [need,backIff h _ _ hs]
    exact ih _ (hs.trans (moveGe s h))

theorem hot (n c d : ℕ) (hn : 0 < n) (hd : 2 ≤ d) (hw : need (word n) d ≤ 1) :
    2*D (d-1) ≤ finish n c := by
  have h := (needIff (word n) d 1 le_rfl).mp hw
  have h1 := lowerScan n c 1 hn (by intro k h; omega)
  let k := scan 1 (word n)-2
  have h2 := h1 k (by unfold k; omega)
  exact (Nat.mul_le_mul_left 2 (dMono.monotone (by unfold k; omega : d-1 ≤ k+1))).trans h2

theorem cold (n c d s : ℕ) (hn : 0 < n) (hs : 2 ≤ s) (hc : Upper s n c)
    (hw : s < need (word n) d) : finish n c < D (d-1) := by
  have h := mt (needIff (word n) d s (by omega)).mpr (not_le.mpr hw)
  exact (upperScan n c s hn hs hc).trans_le (dMono.monotone (by omega))

/-- A staircase is a subsequence: gaps in the factor list are allowed. -/
def stairs (s : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => (s+1)::stairs (s+1) m

theorem needFloor (w : List ℕ) (d : ℕ) (hd : 1 ≤ d) : need w d ≤ d := by
  induction w with
  | nil => simpa [need] using hd
  | cons h w ih => rw [need]; unfold back; split_ifs <;> omega

theorem hasStairs (w : List ℕ) (d s : ℕ) (hd : 1 ≤ d) (hs : 2 ≤ s)
    (hl : 1 < need w d) (hu : need w d ≤ s) : (stairs s (d-s)).Sublist w := by
  induction w generalizing s with
  | nil =>
    rw [need] at hu
    rw [show d-s = 0 by omega, stairs]
  | cons h w ih =>
    rw [need] at hl hu
    have ht : 1 < need w d := by unfold back at hl; split_ifs at hl <;> omega
    by_cases he : need w d ≤ s
    · exact (ih s hs ht he).cons h
    · have heq : need w d = s+1 ∧ h = s+1 := by
        unfold back at hl hu
        split_ifs at hl hu <;> omega
      have hg := needFloor w d hd
      rw [show d-s = d-(s+1)+1 by omega, stairs, heq.2]
      exact (ih (s+1) (by omega) ht heq.1.le).cons_cons _

def required (i : ℕ) := need (word (after 52969 i)) (graham (i+1))

theorem dGraham (i : ℕ) : D (graham (i+1)-1) = graham (i+2) := by
  have := (grahamLarge i).2
  rw [D, A, grahamNext (i+1), show graham (i+1)-1+3 = graham (i+1)+2 by omega]

theorem pass (i : ℕ) (h : required i ≤ 1) : 2*graham (i+2) ≤ after 52969 (i+1) := by
  rw [afterNext, ← dGraham]
  exact hot _ _ _ (afterPos i) (by have := (grahamLarge i).2; omega) h

theorem fail (i s : ℕ) (hs : 2 ≤ s) (hc : 11*after 52969 i+5 < D (s-1))
    (h : s < required i) : after 52969 (i+1) < graham (i+2) := by
  rw [afterNext, ← dGraham]
  exact cold _ _ _ s (afterPos i) hs ⟨after 52969 i+5,le_rfl,by omega, by have := aSelf (s-1) (after 52969 i+5); omega⟩ h

theorem firstSpace : 11*after 52969 0+5 < D (5-1) := by
  change 11*finish 52969 0+5 < D (3+1)
  have hg : D 3 = graham 1 := rfl
  have hp : 4 < P 3 := by
    rw [threeP]
    exact lt_of_lt_of_le (by exact (show 4 < 3^27 by decide) : 4 < T 3) (tm.id_le _)
  have hq : P 4 < graham 1 := by rw [g1]; exact pm hp
  have hs : A 3 4 = P (graham 1) := by
    rw [aStep 2 3, show A (2+1) 3 = graham 1 from hg]; exact h5 _
  have hb := upper.trans ((pm hq).trans_eq hs.symm)
  have h0 := (grahamLarge 0).2
  have h1 : 130 < D 3 := hg.symm ▸ (show 130 < graham 1 from h0)
  have h2 := aQuant 2 (A 3 4) (by have := aSelf 3 4; omega)
  have h3 := aQuant 2 (A 3 5) (by have := aSelf 3 5; omega)
  rw [← aStep 2 4] at h2
  rw [← aStep 2 5] at h3
  change 6*A 3 4+6 ≤ A 3 5 at h2
  change 6*A 3 5+6 ≤ A 3 6 at h3
  rw [dStep]
  exact (by omega : 11*finish 52969 0+5 < A 3 6).trans_le ((aMono 3).monotone (by omega))

theorem firstFork : 2*graham 2 ≤ after 52969 1 ∨ after 52969 1 < graham 2 ∨
    (stairs 5 (graham 1-5)).Sublist (word (finish 52969 0)) := by
  by_cases h : required 0 ≤ 1
  · exact Or.inl (pass 0 h)
  by_cases u : 5 < required 0
  · exact Or.inr (Or.inl (fail 0 5 (by decide) firstSpace u))
  exact Or.inr (Or.inr (hasStairs _ _ 5 (by have := (grahamLarge 1).1; omega)
    (by decide) (lt_of_not_ge h) (le_of_not_gt u)))

theorem stairsInfo (s m : ℕ) : (stairs s m).Nodup ∧ (stairs s m).length = m ∧
    (∀ i ∈ stairs s m, s < i) ∧ 2*(stairs s m).sum = m*(2*s+m+1) := by
  induction m generalizing s with
  | zero => simp [stairs]
  | succ m ih =>
    obtain ⟨hd,hl,hg,hs⟩ := ih (s+1)
    rw [stairs, List.nodup_cons, List.length_cons, List.sum_cons]
    refine ⟨⟨fun h => (lt_irrefl _ (hg _ h)), hd⟩, by omega, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with hi|hi
      · omega
      · exact (Nat.lt_succ_self _).trans (hg i hi)
    · rw [show 2*s+m.succ+1 = 2*s+m+2 by omega, Nat.succ_mul m (2*s+m+2)]
      rw [show 2*(s+1)+m+1 = 2*s+m+2+1 by omega, Nat.mul_add m _ 1, Nat.mul_one] at hs
      omega

theorem wordMass (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p) :
    2^(l.map height).sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have h := hp p (by simp)
    have hu := tallMass h.pos (heightSpec h)
    rw [List.map_cons, List.sum_cons, pow_add, List.prod_cons]
    exact Nat.mul_le_mul (by omega) (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem staircasePrimes {n s m : ℕ} (hn : 0 < n) (hw : (stairs s m).Sublist (word n)) :
    ∃ l : List ℕ, l.Sublist n.primeFactorsList ∧ l.Nodup ∧ l.length = m ∧
      l.map height = stairs s m ∧ l.prod ∣ n ∧ 2^(m*(2*s+m+1)/2) ≤ l.prod := by
  obtain ⟨l,hs,he⟩ := List.sublist_map_iff.mp hw
  have hh : l.map height = stairs s m := he.symm
  obtain ⟨hd,hl,_,hu⟩ := stairsInfo s m
  rw [← hh, List.length_map] at hl
  rw [← hh] at hd hu
  refine ⟨l,hs,List.Nodup.of_map height hd,hl,hh,?_,?_⟩
  · exact (Nat.prod_primeFactorsList hn.ne') ▸ hs.prod_dvd_prod
  · rw [← hu, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact wordMass _ (fun p hp => Nat.prime_of_mem_primeFactorsList (hs.subset hp))

/-! ## The starting level for every exchange -/

def seed : ℕ → ℕ
  | 0 => 5
  | i+1 => Nat.log 2 (graham (i+2))+1

theorem levelRoom (k : ℕ) : 6*2^(k+3)+8 < D (k+1) := by
  have hl := grows dMono 0 k
  rw [Nat.zero_add, show D 0 = 27 from hyperoperation_three 3 3] at hl
  have hp := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k+3)
  have hq := Nat.two_pow_pos (k+3)
  rw [dStep]
  apply lt_of_lt_of_le _ (aExp k _)
  have hb := exp_m.monotone (show k+3+3 ≤ D k by omega)
  apply lt_of_lt_of_le _ hb
  unfold E; rw [pow_add 3 (k+3) 3, show 3^3 = 27 by decide]; omega

theorem spaceAfter (k n : ℕ) (hn : 0 < n) (hu : n < 2^(k+4)) :
    11*finish n 1+5 < D (k+3) := by
  have hs : ¬ Tall (k+4) n := fun t => by have := tallMass hn t; omega
  let x := 1+6*n+5
  have hh := sharpBound (k+2) n 1 hn hs
  have ht : finish n 1 ≤ A (k+2) x := hh
  have h0 := levelRoom (k+1)
  have he : x+2 < D (k+2) := by
    change 6*2^(k+4)+8 < D (k+2) at h0
    unfold x; omega
  have h1 := aQuant (k+1) (A (k+2) x) (by have := aSelf (k+2) x; unfold x at *; omega)
  have h2 := aQuant (k+1) (A (k+2) (x+1)) (by have := aSelf (k+2) (x+1); unfold x at *; omega)
  rw [← aStep (k+1) x] at h1
  rw [← aStep (k+1) (x+1)] at h2
  change 6*A (k+2) x+6 ≤ A (k+2) (x+1) at h1
  change 6*A (k+2) (x+1)+6 ≤ A (k+2) (x+2) at h2
  rw [dStep (k+2)]
  exact (by omega : 11*finish n 1+5 < A (k+2) (x+2)).trans ((aMono (k+2)) he)

theorem logRange {d : ℕ} (hd : 130 < d) : 7 ≤ Nat.log 2 d ∧ 2*(Nat.log 2 d+1) < d := by
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have hu := Nat.pow_log_le_self 2 (by omega : d ≠ 0)
  have hr : 7 ≤ Nat.log 2 d := by
    by_contra h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (Nat.log 2 d).succ ≤ 7)
    omega
  exact ⟨hr,by have := gapPow (Nat.log 2 d) (by omega); omega⟩

theorem seedSpace (i : ℕ) : 2 ≤ seed i ∧ 2*seed i < graham (i+1) ∧
    11*after 52969 i+5 < D (seed i-1) := by
  cases i with
  | zero =>
    have := (grahamLarge 0).2
    exact ⟨by decide, by rw [seed]; omega, firstSpace⟩
  | succ j =>
    let d := graham (j+2)
    obtain ⟨hl,hu⟩ := logRange (show 130 < d from (grahamLarge (j+1)).2)
    rw [seed, afterNext]
    change 2 ≤ Nat.log 2 d+1 ∧ 2*(Nat.log 2 d+1) < d ∧ _
    refine ⟨by omega,hu,?_⟩
    let k := Nat.log 2 d-3
    have he : Nat.log 2 d = k+3 := by unfold k; omega
    have hb : after 52969 j < 2^(k+4) := by
      have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
      rw [he] at hh
      exact (upperPath j).trans hh
    change _ < D (Nat.log 2 d+1-1)
    rw [Nat.add_sub_cancel,he]
    exact spaceAfter k _ (afterPos j) hb

def Ambiguous (i : ℕ) := 1 < required i ∧ required i ≤ seed i

theorem staircaseNeeded (i : ℕ) (h : Ambiguous i) :
    let m := graham (i+1)-seed i
    ∃ l : List ℕ, l.Sublist (after 52969 i).primeFactorsList ∧ l.Nodup ∧ l.length = m ∧
      l.map height = stairs (seed i) m ∧ l.prod ∣ after 52969 i ∧
      2^(m*(2*seed i+m+1)/2) ≤ l.prod := by
  obtain ⟨hs,hg,_⟩ := seedSpace i
  exact staircasePrimes (afterPos i) (hasStairs _ _ _ (by omega) hs h.1 h.2)

theorem missAt (i : ℕ) (h : seed i < required i) : after 52969 (i+1) < graham (i+2) :=
  fail i (seed i) (seedSpace i).1 (seedSpace i).2.2 h

theorem finalLoss (i : ℕ) (hi : i < 63) (h : seed i < required i) : F 52969 < graham 64 := by
  have hm := missAt i h
  by_cases he : i+1 = 63
  · exact (show after 52969 (i+1) < graham (i+1+1) from hm) |> fun v => by rw [he] at v; exact v
  have ht := cannotCatch (i:=i+1) (r:=62) (by omega) hm.le
  exact (show after 52969 (62+1) < graham (62+2) by
    rw [afterNext]; exact missing (r:=62) (afterPos _) ht)

theorem finalScan (h : ¬ Ambiguous 62) : Question ↔ required 62 ≤ 1 := by
  constructor
  · intro hw
    by_contra he
    have hm : seed 62 < required 62 := lt_of_not_ge (fun u => h ⟨lt_of_not_ge he,u⟩)
    exact not_lt_of_ge hw.le (finalLoss 62 (by decide) hm)
  · intro h1
    have hp := pass 62 h1
    exact (show graham 64 < after 52969 63 from by
      change 2*graham 64 ≤ after 52969 63 at hp
      have := (grahamLarge 64).1
      omega)

end
end Googology.PFR
