module
public import GoogologyProofs.PFR.Decision

@[expose] public section

namespace Googology.PFR

/-! ## First crossing and the exact height cutoff -/

theorem unchangedNeed {b d : ℕ} (hb : 0 < b) (hd : 3 ≤ d)
    (hs : ∀ x : ℕ, x.Prime → x ∣ b → height x < d) : need (word b) d = d := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases hh : 1 < b
    · have hp := Nat.minFac_prime (show b ≠ 1 by omega)
      have hv := Nat.minFac_dvd b
      have ht := hs _ hp hv
      have hi := ih _ (Nat.div_lt_self hb hp.one_lt) (Nat.div_pos (Nat.le_of_dvd hb hv) hp.pos)
        (fun _ hx hx' => hs _ hx (dvd_trans hx' (Nat.div_dvd_of_dvd hv)))
      rw [wordStep hh,need,hi,back];split_ifs <;> omega
    · simp [show b = 1 by omega,word,need,show 1 ≤ d by omega]

theorem roundDemand {i a b q r : ℕ} (ha : 0 < a) (hb : 0 < b) (hle : a*b ≤ after 52969 i)
    (hl : ∀ x : ℕ, x.Prime → x ∣ a → x ≤ q) (hr : ∀ x : ℕ, x.Prime → x ∣ b → q ≤ x)
    (he : need (word b) (graham (i+1)) = r) (hs : seed i+3 ≤ r) :
    graham (i+2) < finish (a*b) 1 ↔ D (r-1) < finish a 1 := by
  have hg := (grahamLarge i).2
  have h0 : 3 ≤ seed i := by
    cases i with
    | zero => decide
    | succ i =>
      have h := (logRange (show 130 < graham (i+2) from (grahamLarge (i+1)).2)).1
      rw [seed];omega
  let j := r-6
  have hj : r = j+6 := by unfold j;omega
  have hw := smallerFourth hle (seedFourth i)
  have h4 : let w := 20*(a*b)+20; (w*w)*(w*w) < D (j+2) :=
    hw.trans_le (dMono.monotone (by omega : seed i-1 ≤ j+2))
  rw [← dGraham i,hj]
  exact suffixDecision ha hb (by omega) hl hr (he.trans hj) h4

theorem fullCut {i a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (he : after 52969 i = a*b)
    (hl : ∀ x : ℕ, x.Prime → x ∣ a → x ≤ q) (hr : ∀ x : ℕ, x.Prime → x ∣ b → q ≤ x)
    (hs : ∀ x : ℕ, x.Prime → x ∣ b → height x < graham (i+1)) :
    graham (i+2) < after 52969 (i+1) ↔ graham (i+2) < finish a 1 := by
  have hg := (grahamLarge i).2
  have ht := (seedSpace i).2.1
  have h := roundDemand ha hb he.ge hl hr (unchangedNeed hb (by omega) hs) (by omega)
  rw [dGraham i] at h
  rw [afterNext,he];exact h

theorem firstTrigger {i a p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hs : a*p ≤ after 52969 i) (hl : ∀ x : ℕ, x.Prime → x ∣ a → x ≤ p)
    (h0 : finish a 1 ≤ graham (i+2)) (hh : graham (i+2) < finish (a*p) 1) :
    graham (i+1) ≤ height p := by
  by_contra! h
  have hg := (grahamLarge i).2
  have ht := (seedSpace i).2.1
  have hr (x : ℕ) (hx : x.Prime) (hd : x ∣ p) := (hp.dvd_iff_eq hx.ne_one).mp hd
  have hs' : need (word p) (graham (i+1)) = graham (i+1) :=
    unchangedNeed hp.pos (by omega) (fun x hx hd => by rw [← hr x hx hd]; exact h)
  have he := roundDemand ha hp.pos hs hl (fun x hx hd => (hr x hx hd).le) hs' (by omega)
  rw [dGraham i] at he
  exact not_lt_of_ge h0 (he.mp hh)

/-! ## Extracting a pivot without hypotheses on the result of a round -/

theorem readPivot {n d k : ℕ} (hn : 0 < n) (hd : k+3 ≤ d)
    (hl : 1 < need (word n) d) (hu : need (word n) d < k+3) :
    ∃ a p b : ℕ, Pivot n a p b k d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : 1 < n
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      have hv := Nat.minFac_dvd n
      have hb := Nat.div_pos (Nat.le_of_dvd hn hv) hp.pos
      rw [wordStep he,need] at hl hu
      by_cases ht : need (word (n/n.minFac)) d < k+3
      · have hlo : 1 < need (word (n/n.minFac)) d := by unfold back at hl;split_ifs at hl <;> omega
        obtain ⟨a,p,b,heq,ha,hp',hb',hl',hr',hi⟩ := ih _ (Nat.div_lt_self hn hp.one_lt) hb hlo ht
        have hpq : n.minFac ≤ p := by
          apply Nat.minFac_le_of_dvd hp'.two_le
          apply dvd_trans _ (Nat.div_dvd_of_dvd hv)
          rw [heq];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        refine ⟨n.minFac*a,p,b,by rw [Nat.mul_assoc,← heq,Nat.mul_div_cancel' hv],
          Nat.mul_pos hp.pos ha,hp',hb',?_,hr',hi⟩
        intro x hx hv'
        rcases hx.dvd_mul.mp hv' with h|h
        · exact (Nat.le_of_dvd hp.pos h).trans hpq
        · exact hl' _ hx h
      · have hi : height n.minFac = k+3 ∧ need (word (n/n.minFac)) d = k+3 := by
          unfold back at hu hl; split_ifs at hu hl <;> omega
        refine ⟨1,n.minFac,n/n.minFac,by rw [Nat.one_mul,Nat.mul_div_cancel' hv],by decide,hp,hb,?_,?_,hi⟩
        · exact fun _ _ h => (Nat.le_of_dvd (by decide) h).trans hp.pos
        · exact fun _ hq h => Nat.minFac_le_of_dvd hq.two_le (dvd_trans h (Nat.div_dvd_of_dvd hv))
    · rw [show n = 1 by omega,word,Nat.primeFactorsList_one,List.map_nil,need] at hu; omega

theorem readPrefix {n a p b k d : ℕ} (hv : Pivot n a p b k d) :
    need (word n) d = need (word a) (k+2) := by
  obtain ⟨h,ha,hp,hb,hl,hr,hi,he⟩ := hv
  have ht (x : ℕ) (hx : x.Prime) (hd : x ∣ p*b) : p ≤ x := by
    rcases hx.dvd_mul.mp hd with h|h
    · exact ((hp.dvd_iff_eq hx.ne_one).mp h).le
    · exact hr x hx h
  rw [h,orderedWord ha (Nat.mul_pos hp.pos hb) hl ht,needJoin,
    orderedWord hp.pos hb (fun _ _ hd => Nat.le_of_dvd hp.pos hd) hr,needJoin,he]
  have hw : word p = [height p] := by rw [word,Nat.primeFactorsList_prime hp];rfl
  rw [hw,need,need,hi,max_eq_right (by omega : 1 ≤ k+3),back]
  rw [ite_eq_right (by omega : ¬ (k+3 ≤ 1 ∨ k+3 < k+3)),ite_eq_left (by omega : k+3 = k+3 ∧ 3 ≤ k+3),
    show k+3-1 = k+2 by omega]

theorem demandCeiling {a d : ℕ} (ha : 0 < a) (hd : 1 ≤ d) (hn : 1 < need (word a) d) :
    ∀ q : ℕ, q.Prime → q ∣ a → height q ≤ d := by
  have aux (w : List ℕ) (hw : 1 < need w d) : ∀ k ∈ w, k ≤ d := by
    induction w with
    | nil => simp
    | cons h w ih =>
      rw [need] at hw
      have ht : 1 < need w d ∧ h ≤ need w d := by unfold back at hw;split_ifs at hw <;> omega
      intro k hk
      rcases List.mem_cons.mp hk with rfl|h'
      · exact ht.2.trans (needFloor _ _ hd)
      · exact ih ht.1 k h'
  intro q hq hv
  exact aux _ hn _ (List.mem_map_of_mem ((Nat.mem_primeFactorsList ha.ne').mpr ⟨hq,hv⟩))

theorem oneTop {n a p b k : ℕ} (hv : Pivot n a p b (k+2) (k+5))
    (hn : 1 < need (word n) (k+5)) : topCount (k+3) n = 1 ∧ ¬ Tall (k+6) n := by
  rw [readPrefix hv] at hn
  have ha := hv.2.1
  have hp := hv.2.2.1
  have hb := hv.2.2.2.1
  have hi : height p = k+5 := hv.2.2.2.2.2.2.1
  have hs : ¬ Tall (k+5) a := noHigher (fun x hx hd =>
    Nat.lt_succ_of_le (demandCeiling ha (by omega) hn x hx hd))
  have ht := (terminalSuffix k b hb hv.2.2.2.2.2.2.2).1
  constructor
  · rw [hv.1,topProduct _ ha (Nat.mul_pos hp.pos hb),topHead hp hb hi.ge,
      belowTop ha hs,belowTop hb ht]
  · apply noHigher
    intro q hq hd
    rw [hv.1] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · exact (belowPrime hs hq h).trans (by omega)
    rcases hq.dvd_mul.mp h with h|h
    · rw [← (hp.dvd_iff_eq hq.ne_one).mp h];omega
    · exact (belowPrime ht hq h).trans (by omega)

end Googology.PFR
