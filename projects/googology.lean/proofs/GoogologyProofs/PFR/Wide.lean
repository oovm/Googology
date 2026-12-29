module
public import GoogologyProofs.PFR.Batches

@[expose] public section

namespace Googology.PFR

/-! # Keeping one more hyperoperation on both sides of the comparison -/

def Wide (k z : ℕ) : Prop := A (k+1) z < D (k+4) ∨ A (k+1) (D (k+4)) < z

theorem strongTop (k n i z : ℕ) (hn : 0 < n) (hz : 2*A (k+3) i ≤ z)
    (ht : 0 < topCount (k+2) n) :
    A (k+1) (A (k+3) (i+topCount (k+2) n)) < finish n z := by
  induction n using Nat.strong_induction_on generalizing i z with
  | ind n ih =>
    have he : 1 < n := by
      by_contra! hg
      rw [show n = 1 by omega] at ht; simp [topCount,word] at ht
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hq := Nat.div_pos (Nat.minFac_le hn) hp.pos
    have hlt := Nat.div_lt_self hn hp.one_lt
    rw [consume he,topCount,wordStep he]
    by_cases hi : k+4 ≤ height n.minFac
    · rw [List.filter_cons_of_pos (by simpa using hi),List.length_cons,
        ← Nat.add_assoc i _ 1,Nat.add_right_comm i _ 1]
      have hx := retainOne hp (k+1) z hi
      have ha := (aMono (k+2)).monotone (show A (k+3) i+1 ≤ z+(n.minFac-1) by
        have := hp.two_le; omega)
      have h1 : 2*A (k+3) (i+1) ≤ finish n.minFac z := by
        rw [aStep (k+2) i]
        exact (Nat.mul_le_mul_left 2 (((aMono _).monotone (Nat.le_succ _)).trans ha)).trans hx
      by_cases h0 : 0 < topCount (k+2) (n/n.minFac)
      · exact ih _ hlt _ _ hq h1 h0
      · change A (k+1) (A (k+3) (i+1+topCount (k+2) (n/n.minFac))) < _
        rw [show topCount (k+2) (n/n.minFac) = 0 by omega,Nat.add_zero,aStep (k+2) i,
          ← aStep (k+1) (A (k+3) i)]
        have h2 := noDecrease (n/n.minFac) (finish n.minFac z) hq
        have h3 := aSelf (k+2) (A (k+3) i+1)
        exact (show A (k+2) (A (k+3) i+1) < 2*A (k+2) (A (k+3) i+1) by omega).trans_le
          (((Nat.mul_le_mul_left 2 ha).trans hx).trans h2)
    · rw [topCount,wordStep he,List.filter_cons_of_neg (by simpa using hi)] at ht
      rw [List.filter_cons_of_neg (by simpa using hi)]
      exact ih _ hlt i _ hq (hz.trans (noDecrease _ _ hp.pos)) ht

theorem strongLower (k n b i z : ℕ) (hn : 0 < n) (hb : 0 < b)
    (ht : 0 < topCount (k+2) n) (hz : 2*A (k+3) i ≤ z)
    (hl : D (k+3) ≤ i+topCount (k+2) n+topCount (k+2) b) :
    A (k+1) (D (k+4)) < finish b (finish n z) := by
  rw [dStep (k+3)]
  have hh := (aMono (k+1)).monotone ((aMono (k+3)).monotone hl)
  by_cases h : 0 < topCount (k+2) b
  · exact hh.trans_lt (strongTop k _ _ _ hb (topCopies (k+2) _ _ _ hn hz) h)
  · rw [show topCount (k+2) b = 0 by omega,Nat.add_zero] at hh
    exact (hh.trans_lt (strongTop k _ _ _ hn hz ht)).trans_le (noDecrease _ _ hb)

theorem strongUpper (k n b r z : ℕ) (hn : 0 < n) (hb : 0 < b)
    (hs : ¬ Tall (k+5) n) (hs' : ¬ Tall (k+5) b)
    (hc : Slack (k+1) (n*b) z r)
    (hl : r+topCount (k+2) n+topCount (k+2) b < D (k+3)) :
    A (k+1) (finish b (finish n z)) < D (k+4) := by
  have h := carrySlack (k+1) _ _ _ b hn hb hs hc
  have h' := carrySlack (k+1) b (finish n z) (r+topCount (k+2) n) 1 hb (by decide) hs'
    (by rw [Nat.mul_one]; exact h)
  obtain ⟨x,_,hx,hz⟩ := h'
  change x+10*1 < A (k+3) (r+topCount (k+2) n+topCount (k+2) b) at hx
  rw [dStep (k+3)]
  have ha := (aMono (k+1)).monotone hz
  rw [← aStep (k+1)] at ha
  have hb' := (aMono (k+3)).monotone hl
  rw [Nat.succ_eq_add_one,aStep (k+2)] at hb'
  exact (ha.trans_lt ((aMono (k+2)) (by omega : x+1 < A (k+3)
    (r+topCount (k+2) n+topCount (k+2) b)))).trans_le hb'

theorem wideTail {q n b k z : ℕ} (hq : q.Prime) (hh : height q = k+4)
    (hl : q ≤ D (k+3)) (hn : 0 < n) (hb : 0 < b) (hs : ¬ Tall (k+5) n)
    (hs' : ¬ Tall (k+5) b) (hr : ∀ x : ℕ, x.Prime → x ∣ n → q ≤ x)
    (he : 22*(n*b)+10 < A (k+2) (D (k+3)))
    (hc : topCount (k+2) (q*n)+topCount (k+2) b+4 = D (k+3)) (hz : Apart k z) :
    Wide k (finish b (finish (q*n) z)) := by
  rcases hz with high|low
  · right
    have ht : 2*A (k+3) 4 ≤ z := by rw [aStep (k+2) 3]; exact high
    apply strongLower k _ _ 4 _ (Nat.mul_pos hq.pos hn) hb _ ht (by omega)
    rw [topHead hq hn hh.ge]; omega
  · left
    rw [unrollHead hq hn hr]
    rw [topHead hq hn hh.ge] at hc
    exact strongUpper k n b 4 _ hn hb hs hs' (gapSlack k q z _ hq hh.le hl low he) (by omega)

theorem largePrefix {k n p m t w : ℕ} (hm : m ≤ p-1) (hp : p ≤ n) (hw : w ≤ n)
    (hr : let r := 20*n+20; (r*r)*(r*r) < D (k+2)) (hh : D (k+3) ≤ m*t+w+4) :
    D (k+3) < t*t := by
  let r := 20*n+20
  have h1 : 2 ≤ r := by unfold r; omega
  have h2 := Nat.mul_le_mul_right t (by unfold r; omega : m ≤ r)
  have h3 := Nat.le_mul_of_pos_left r (show 0 < r by omega)
  have h4 : w+4 ≤ r := by unfold r; omega
  exact (squeeze (w:=r) h1 (hr.trans (dMono (show k+2 < k+3 by omega))) (by omega :
    D (k+3) ≤ r*t+r*r)).2.2

end Googology.PFR
