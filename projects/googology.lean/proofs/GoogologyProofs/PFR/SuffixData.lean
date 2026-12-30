module
public import GoogologyProofs.PFR.SlopeBudget

@[expose] public section

namespace Googology.PFR

/-! ## Keep the counter at the last nonlinear hit, including hits inside the prefix -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def SuffixData (t n y : ℕ) : Prop :=
  ∃ T M x : ℕ, t ≤ T ∧ 0 < M ∧ SmallSupport M ∧ M ≤ 2^(T*n) ∧
    T ≤ x ∧ x ≤ T*T+shiftCap ∧ y ≠ M*x ∧ ShiftWindow T M x y

theorem suffixWeaken {t n t' n' y : ℕ} (h : SuffixData t' n' y) (ht : t ≤ t') (hn : n' ≤ n) :
    SuffixData t n y := by
  obtain ⟨T,M,x,hT,hm,hs,hM,hr⟩ := h
  exact ⟨T,M,x,ht.trans hT,hm,hs,hM.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left T hn)),hr⟩

theorem linearData {q e t : ℕ} (hl : 2 < q) (hu : q ≤ 65537)
    (he : q-1 = 2^e) (ht : 2^528 ≤ t) :
    2^t ≤ (e+1)^t ∧ shiftCap < (e+1)^t ∧ SmallSupport ((e+1)^t) := by
  have h0 : 0 < e := by by_contra! h;rw [show e = 0 by omega,pow_zero] at he;omega
  have h1 : e ≤ 16 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 17 ≤ e);omega
  have h2 := Nat.pow_le_pow_left (by omega : 2 ≤ e+1) t
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 18 ≤ t)
  exact ⟨h2,(by decide : shiftCap < 2^18).trans_le (hh.trans h2),slopeSupported h1⟩

theorem startSuffix {a q e t : ℕ} (ha : 0 < a) (hb : ¬ Tall 1 a) (hn : a*q ≤ t)
    (hq : q.Prime) (hl : 2 < q) (hu : q ≤ 65537) (he : q-1 = 2^e) (ht : 2^528 ≤ t) :
    SuffixData t (a*q) ((finish q)^[t] (finish (a^t) t)) := by
  obtain ⟨i,hi⟩ := binaryOnly _ ha hb
  have hi' : i+1 ≤ t := Nat.le_trans (Nat.lt_two_pow_self (n:=i))
    (by rw [← hi];exact (Nat.le_mul_of_pos_right _ hq.pos).trans hn)
  have hy : finish (a^t) t = (i+1)*t := by rw [hi,← pow_mul,power Nat.prime_two,two];ring
  obtain ⟨d,hd,hc,hy'⟩ := translateAction hq hl hu he t (finish (a^t) t)
  obtain ⟨ha',hd',hs⟩ := linearData hl hu he ht
  have hm : (e+1)^t ≤ 2^(t*(a*q)) := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans
    (slopeBudget ha he (le_refl t))
  refine ⟨t,(e+1)^t,finish (a^t) t+d,le_rfl,Nat.pow_pos (by omega),hs,hm,?_,?_,?_,firstWindow ha' hc hy'⟩
  · exact (noDecrease _ _ (Nat.pow_pos ha)).trans (Nat.le_add_right _ _)
  · rw [hy];exact Nat.add_le_add (Nat.mul_le_mul_right _ hi') hc
  · simpa only [Nat.mul_one] using unequalShift (M:=1) hd (hc.trans_lt hd') hy' (finish (a^t) t+d)

theorem appendSuffix {a q e t z : ℕ} (ha : 0 < a) (h : SuffixData t a z)
    (hq : q.Prime) (hl : 2 < q) (hu : q ≤ 65537) (he : q-1 = 2^e) (ht : 2^528 ≤ t) :
    SuffixData t (a*q) ((finish q)^[t] z) := by
  obtain ⟨T,M,x,hT,hm,hs,hM,hx,hx',_,hw⟩ := h
  obtain ⟨d,hd,hc,hy⟩ := translateAction hq hl hu he t z
  obtain ⟨_,hd',hs'⟩ := linearData hl hu he ht
  have hh : 0 < (e+1)^t := Nat.pow_pos (by omega)
  exact ⟨T,_,x,hT,Nat.mul_pos hh hm,slopeProduct hs' hs,
    (Nat.mul_le_mul_left _ hM).trans (slopeBudget ha he hT),hx,hx',
    unequalShift hd (hc.trans_lt hd') hy x,extendWindow hw hc hh hy⟩

end Googology.PFR
