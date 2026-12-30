module
public import GoogologyProofs.PFR.ShortSlopes

@[expose] public section

namespace Googology.PFR

/-! ## Preserve a strict lower side or an odd divisor obstruction while descending -/

set_option maxRecDepth 4096

def SparseWindow (Q t n y : ℕ) : Prop :=
  ∃ u m x : ℕ, t ≤ u ∧ 0 < m ∧ ShortSlopes u m ∧ m ≤ 2^(u*n) ∧
    u ≤ x ∧ x ≤ u*u+2*Q ∧ Miss m x y ∧ (OnlyThree n → y+4 = m*x) ∧
    MovingWindow (2*Q) u m x y

theorem sparseStart {Q a q e t : ℕ} (ha : 0 < a) (hb : ¬ Tall 1 a) (hn : a*q ≤ t)
    (hq : q.Prime) (hl : 2 < q) (hu : q ≤ Q) (he : q-1 = 2^e) (ht : Q ≤ t) :
    SparseWindow Q t (a*q) ((finish q)^[t] (finish (a^t) t)) := by
  obtain ⟨i,hi⟩ := binaryOnly _ ha hb
  have hi' : i+1 ≤ t := Nat.le_trans (Nat.lt_two_pow_self (n:=i))
    (by rw [← hi];exact (Nat.le_mul_of_pos_right _ hq.pos).trans hn)
  have hy : finish (a^t) t = (i+1)*t := by rw [hi,← pow_mul,power Nat.prime_two,two];ring
  obtain ⟨d,hd,hc,h3,hy'⟩ := blockShift hq hl hu he t (finish (a^t) t)
  obtain ⟨ha',_⟩ := shiftRoom hl he ht (by omega)
  have hm : (e+1)^t ≤ 2^(t*(a*q)) := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
    (slopeBudget ha he (le_refl t))
  refine ⟨t,(e+1)^t,finish (a^t) t+d,le_rfl,Nat.pow_pos (by omega),
    shortSlopeBlock hq hl he (hu.trans ht) t,hm,?_,?_,Or.inl (by omega),?_,beginMoving ha' hc hy'⟩
  · exact (noDecrease _ _ (Nat.pow_pos ha)).trans (Nat.le_add_right _ _)
  · rw [hy];exact Nat.add_le_add (Nat.mul_le_mul_right _ hi') hc
  · intro h
    have := h q hq (dvd_mul_left _ _)
    rw [← h3 (by omega)];exact hy'

theorem sparseAppend {Q a q e t z : ℕ} (ha : 0 < a) (h : SparseWindow Q t a z)
    (hq : q.Prime) (hl : 2 < q) (hu : q ≤ Q) (he : q-1 = 2^e) (ht : Q ≤ t)
    (hb : ∀ r : ℕ, r.Prime → r ∣ a → r ≤ q) :
    SparseWindow Q t (a*q) ((finish q)^[t] z) := by
  obtain ⟨u,m,x,ht',hm,hs,hM,hx,hx',_,h3,hw⟩ := h
  obtain ⟨d,hd,hc,hd3,hy⟩ := blockShift hq hl hu he t z
  obtain ⟨_,hd'⟩ := shiftRoom hl he ht (by omega)
  have hh : 0 < (e+1)^t := Nat.pow_pos (by omega)
  have he3 (h : q = 3) : (finish q)^[t] z+4 = (e+1)^t*m*x := by
    have hz := h3 (fun r hr hrd => (hb r hr hrd).trans_eq h)
    rw [hd3 h,hz,← Nat.mul_assoc] at hy
    exact hy
  refine ⟨u,_,x,ht',Nat.mul_pos hh hm,shortSlopesMul (shortSlopeBlock hq hl he
    (hu.trans (ht.trans ht')) t) hs,(Nat.mul_le_mul_left _ hM).trans (slopeBudget ha he ht'),
    hx,hx',?_,?_,continueMoving hw hc hh hy⟩
  · by_cases hq3 : q = 3
    · have := he3 hq3;exact Or.inl (by omega)
    · exact oddBlockMiss hq (by omega) he (t:=t) rfl hd (hc.trans_lt hd') hy m x
  · intro h
    have := h q hq (dvd_mul_left _ _)
    exact he3 (by omega)

theorem sparseChild {Q t n t' n' y : ℕ} (h : SparseWindow Q t' n' y) (ht : t ≤ t')
    (hn : n' ≤ n) (hl : ¬ OnlyThree n) : SparseWindow Q t n y := by
  obtain ⟨u,m,x,hu,hm,hs,hM,hx,hx',hmi,_,hw⟩ := h
  exact ⟨u,m,x,ht.trans hu,hm,hs,hM.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left u hn)),
    hx,hx',hmi,fun h => (hl h).elim,hw⟩

end Googology.PFR
