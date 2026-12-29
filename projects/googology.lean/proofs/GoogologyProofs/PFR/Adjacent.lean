module
public import GoogologyProofs.PFR.Budget

@[expose] public section

namespace Googology.PFR

/-! ## A bound for two consecutive pivots, independent of the input-size estimate -/

/-- A prefix ending just before the pivot at height k+4 is below D (k+2)
whenever the full output is below twice its target. -/
theorem cutCold {n a q b k d : ℕ} (hv : Pivot n a q b (k+1) d) (hd : 2 ≤ d)
    {u : ℕ} (hf : finish n u < 2*D (d-1)) : finish a u+(q-1) < D (k+2) := by
  by_contra! ht
  rw [pivotRun hv] at hf
  have hc := trigger hv.2.2.1 (k+1) (finish a u) hv.2.2.2.2.2.2.1.ge ht
  exact not_le_of_gt hf (suffixLower _ _ _ (k+4) hv.2.2.2.1 hd (by omega) hv.2.2.2.2.2.2.2.le hc)

theorem consecutive {n a q b k d : ℕ} (hv : Pivot n a q b (k+1) d)
    (hl : 1 < need (word n) d) (hu : need (word n) d < k+3) :
    ∃ x p v : ℕ, Pivot a x p v k (k+3) ∧ Pivot n x p (v*(q*b)) k d ∧
      SimpleRecord n (k+3) p ∧ SimpleRecord n (k+4) q ∧ p < q := by
  have he : need (word n) d = need (word a) (k+3) := readPrefix hv
  obtain ⟨x,p,v,hi⟩ := readPivot (k:=k) hv.2.1 (le_refl (k+3)) (by omega) (by omega)
  have hr : ∀ y : ℕ, y.Prime → y ∣ q*b → q ≤ y := by
    intro y hy h
    rcases hy.dvd_mul.mp h with h|h
    · exact ((hv.2.2.1.dvd_iff_eq hy.ne_one).mp h).le
    · exact hv.2.2.2.2.2.1 y hy h
  have hj := extendPivot hi (Nat.mul_pos hv.2.2.1.pos hv.2.2.2.1) hv.2.2.2.2.1 hr (pivotTail hv)
  rw [← hv.1] at hj
  have hp := pivotRecord hj hl
  have hq := pivotRecord hv hl
  exact ⟨x,p,v,hi,hj,hp,hq,recordStrict hp hq (by omega)⟩

/-- All height k+2 occurrences, including those already in the open interval,
can spend the same initial argument. -/
theorem jointBudget {n a q b x p v k d u i : ℕ} (hv : Pivot n a q b (k+1) d)
    (hi : Pivot a x p v k (k+3)) (hd : 2 ≤ d) (hf : finish n u < 2*D (d-1))
    (hs : 2*A (k+1) i ≤ finish x u+(p-1)) :
    i + topCount k (p-1)*(finish x u+(p-1)) + topCount k v < D (k+1) := by
  have hp := hi.2.2.1
  have hh := Nat.sub_pos_of_lt hp.one_lt
  let t := finish x u+(p-1)
  have ht := topCopies k ((p-1)^t) i t (Nat.pow_pos hh) hs
  rw [topPower hh,Nat.mul_comm t] at ht
  have hc := topCopies k v _ _ hi.2.2.2.1 ht
  have he : finish a u = finish v (finish ((p-1)^t) t) := by rw [pivotRun hi,prime hp]
  rw [← he] at hc
  have hlt := cutCold hv hd hf
  rw [dStep (k+1)] at hlt
  by_contra! hg
  have hle := (Nat.mul_le_mul_left 2 ((aMono (k+1)).monotone hg)).trans hc
  omega

theorem laterStart {x p v a k : ℕ} (hi : Pivot a x p v k (k+3))
    (hl : 1 < need (word a) (k+3)) (hu : need (word a) (k+3) < k+2) (u : ℕ) :
    2*A (k+1) 2 ≤ finish x u+(p-1) := by
  have he := readPrefix hi
  cases k with
  | zero => omega
  | succ j =>
    change need (word a) (j+1+3) = need (word x) (j+3) at he
    obtain ⟨y,r,z,hv⟩ := readPivot (k:=j) hi.2.1 (le_refl (j+3)) (by omega) (by omega)
    have h := highJump hv.2.2.1 j (finish y u) hv.2.2.2.2.2.2.1
    rw [show A (j+1+1) 2 = D (j+1) from hyperTwo (j+1),pivotRun hv]
    exact h.trans ((noDecrease _ _ hv.2.2.2.1).trans (Nat.le_add_right _ _))

end Googology.PFR
