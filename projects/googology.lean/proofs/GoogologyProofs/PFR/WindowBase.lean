module
public import GoogologyProofs.PFR.Front

@[expose] public section

namespace Googology.PFR

/-! # A gap in the counter before a remaining highest predecessor -/

def Apart (k z : ℕ) : Prop :=
  2*A (k+2) (D (k+3)) ≤ z ∨ z ≤ A (k+2) (D (k+3)-6)

theorem dMin (k : ℕ) : 27 ≤ D k :=
  (show 27 = D 0 from (hyperoperation_three 3 3).symm).le.trans (dMono.monotone (Nat.zero_le _))

theorem squareFour (k y : ℕ) (hy : 5 ≤ y) : 4*(y*y) ≤ A k y := by
  refine le_trans ?_ (aExp _ _)
  change 4*(y*y) ≤ 3^y
  induction y, hy using Nat.le_induction with
  | base => decide
  | succ y hy ih =>
    have h := Nat.mul_le_mul_right y hy
    rw [pow_succ,Nat.add_mul,Nat.mul_add y y,Nat.one_mul,Nat.mul_one]; omega

theorem warmStart (k t r : ℕ) (hr : r < D (k+2)) (ht : D (k+3) < t*t) :
    2*A (k+2) r ≤ t := by
  let u := max 5 r
  have hu : u+1 ≤ D (k+2) := by have := dMin (k+2); unfold u; omega
  have hl := squareFour (k+1) (A (k+2) u) (by have := aSelf (k+2) u; unfold u at *; omega)
  rw [← aStep] at hl
  have hh := (hl.trans ((aMono (k+2)).monotone hu)).trans_eq (dStep (k+2)).symm
  have hx := (aMono (k+2)).monotone (show r ≤ u by unfold u; omega)
  by_contra! he
  have hy := Nat.mul_le_mul (by omega : t ≤ 2*A (k+2) u) (by omega : t ≤ 2*A (k+2) u)
  rw [Nat.mul_mul_mul_comm,show 2*2 = 4 by decide] at hy
  exact not_le_of_gt ht (hy.trans hh)

theorem innerBudget (k v j : ℕ) (hv : v ≤ D (k+3))
    (hj : j ≤ D (k+3)*D (k+3)+D (k+3)) : Slack k (v^j) j (D (k+2)+4) := by
  let l := D (k+3)
  let y := A (k+1) l
  have hl : 27 ≤ l := dMin _
  have hy : l*l+l+5 ≤ y := (squareRoom _ (by omega)).trans (aExp _ _)
  have hc := childRoom (k+1) v j y (by change v ≤ l at hv; omega)
    (by change j ≤ l*l+l at hj; omega) (by omega)
  refine ⟨v^j+j+5, by omega, ?_, (by omega : j ≤ v^j+j+5).trans (aSelf _ _).le⟩
  rw [aStep (k+1) (D (k+2)+3),aStep (k+1) (D (k+2)+2),
    aStep (k+1) (D (k+2)+1),aStep (k+1) (D (k+2)),← dStep (k+2)]
  have he := aTwice (k+1) (A (k+1) (A (k+1) y))
  change _ < A (k+1) (A (k+1) (A (k+1) y)); omega

/-- An integer coefficient either reaches the target, including equality,
    or loses at least a whole batch of t copies. -/
theorem batchGap (k t m w v j r u : ℕ) (hv : 0 < v) (hvl : v ≤ D (k+3))
    (hs : ¬ Tall (k+4) v) (hj : j ≤ D (k+3)*D (k+3)+D (k+3)) (htj : t ≤ j)
    (hcount : topCount (k+1) (v^j) = r*t+u)
    (hw : w+4 < D (k+2)) (ht : D (k+3) < t*t)
    (hu : D (k+2)+u+11 ≤ t) (hl : m*t ≤ D (k+3)) (hh : D (k+3) ≤ m*t+w+4) :
    Apart k (finish (v^j) j) := by
  have hn := Nat.pow_pos (n:=j) hv
  by_cases h : m ≤ r
  · left
    have hx := topCopies (k+1) _ (w+4) j hn ((warmStart k t _ hw ht).trans htj)
    have hm := Nat.mul_le_mul_right t h
    exact (Nat.mul_le_mul_left 2 ((aMono _).monotone (by omega : D (k+3) ≤ w+4+topCount (k+1) (v^j)))).trans hx
  · right
    have hx := slackBound k _ _ _ hn (boundPower _ _ hv j hs) (innerBudget _ _ _ hvl hj)
    have hm := Nat.mul_le_mul_right t (by omega : r+1 ≤ m)
    rw [Nat.add_one_mul] at hm
    exact hx.le.trans ((aMono _).monotone (by omega))

/-- Cost of the next copy, including the residual integer in the slack. -/
theorem gapSlack (k q z n : ℕ) (hq : q.Prime) (hh : height q ≤ k+4)
    (hl : q ≤ D (k+3)) (hz : z ≤ A (k+2) (D (k+3)-6))
    (hn : 22*n+10 < A (k+2) (D (k+3))) : Slack (k+1) n (finish q z) 4 := by
  let l := D (k+3)
  let y := A (k+2) (l-5)
  have h0 : 27 ≤ l := dMin _
  have hs : l+5 ≤ y := by have := aTwice (k+2) (l-5); unfold y; omega
  have h1 : z ≤ y := hz.trans ((aMono _).monotone (by unfold l; omega))
  have hc := childRoom (k+1) (q-1) (z+(q-1)) (A (k+1) y) (by
    have := aTwice (k+1) y; change q ≤ l at hl; omega) (by
    have := aTwice (k+1) y; change q ≤ l at hl; omega) (by have := aSelf (k+1) y; omega)
  have h2 : A (k+1) (A (k+1) (A (k+1) y)) = A (k+2) (l-2) := by
    unfold y
    rw [← aStep,← aStep,← aStep,show l-5+1+1+1 = l-2 by omega]
  have h3 := Nat.sub_pos_of_lt hq.one_lt
  have h4 : finish q z ≤ A (k+2) (A (k+2) (l-2)) := by
    rw [prime hq]
    exact (sharpBound (k+2) _ _ (Nat.pow_pos h3) (boundPower _ _ h3 _ (heightCeil hq hh))).trans
      ((aMono _).monotone (hc.trans_eq h2))
  refine ⟨max (n+5) (A (k+2) (l-2)),by omega,?_,h4.trans ((aMono _).monotone (by omega))⟩
  rw [aStep (k+2) 3]
  change _ < A (k+2) l
  have h5 : A (k+2) (l-2) + A (k+2) (l-2) < A (k+2) l := by
    have ht := aTwice (k+1) (A (k+2) (l-2)); rw [← aStep] at ht
    exact ht.trans_le ((aMono _).monotone (by omega))
  change 22*n+10 < A (k+2) l at hn
  omega

/-- The remaining original integer and the expanded tail fit simultaneously. -/
theorem gapRoom (k v t b : ℕ) (hv : v ≤ D (k+3)) (ht : t ≤ D (k+3))
    (hb : b ≤ D (k+3)) : 22*(v^t*b)+10 < A (k+2) (D (k+3)) := by
  let l := D (k+3)
  have h := dMin (k+3)
  have h1 := Nat.lt_pow_self (n:=l) (by decide : 1 < 3)
  have h2 : v^t*b < 3^(l*l+l) := by
    rw [pow_add,Nat.pow_mul]
    have hx : v^t ≤ (3^l)^l := (Nat.pow_le_pow_left (hv.trans h1.le) _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) ht)
    exact Nat.mul_lt_mul_of_le_of_lt hx (hb.trans_lt h1) (Nat.pow_pos (Nat.pow_pos (by decide)))
  refine lt_of_lt_of_le ?_ (extraRoom (k+1) l h)
  rw [pow_add _ _ 3,show 3^3 = 27 by decide]; omega

end Googology.PFR
