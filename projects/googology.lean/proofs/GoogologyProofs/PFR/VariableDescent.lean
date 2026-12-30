module
public import GoogologyProofs.PFR.VariableSuffix

@[expose] public section

namespace Googology.PFR

/-! ## Descent through both the last child and the prefix of a linear child -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

theorem variableDescent {Q n t : ℕ} (ht : E (E Q) ≤ t) (hn : n ≤ t) (hpos : 0 < n) (hh : Tall 1 n)
    (hu : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Q) : VariableSuffix Q t n (finish (n^t) t) := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    obtain ⟨p,hp,hd,hp'⟩ := hh
    change 1 < p-1 at hp'
    have hn0 : 1 < n := by have := Nat.le_of_dvd hpos hd;omega
    obtain ⟨a,q,ha,hq,he,hl⟩ := largestSplit hn0
    have hq' : q ∣ n := by rw [he];exact dvd_mul_left _ _
    have hlo := hl p hp hd
    have hi := Nat.le_of_dvd (by omega : 0 < n) hq'
    have hqu := hu q hq hq'
    rw [lastPower ha hq he hl]
    by_cases h : Tall 1 (q-1)
    · let z := finish (a^t) t
      let c := (finish q)^[t-1] z
      have hc : t ≤ c := by
        unfold c
        rw [show (finish q)^[t-1] z = finish (q^(t-1)) z from (power hq _ _).symm]
        exact (noDecrease _ _ (Nat.pow_pos ha)).trans (noDecrease _ _ (Nat.pow_pos hq.pos))
      have hy : (finish q)^[t] z = finish q c := by
        rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < t),Function.iterate_succ_apply',Nat.pred_eq_sub_one]
      rw [hy,prime hq]
      have hr (r : ℕ) (hr : r.Prime) (hd : r ∣ q-1) : r ≤ Q := by
        have := Nat.le_of_dvd (by omega : 0 < q-1) hd;omega
      exact variableWeaken (ih (q-1) (by omega) (t:=c+(q-1)) (by omega) (by omega) (by omega) h hr)
        (by omega) (by omega)
    · obtain ⟨e,he'⟩ := binaryOnly (q-1) (by omega) h
      have hlt : a < n := by have := Nat.mul_lt_mul_of_pos_left hq.one_lt ha;omega
      have hr (r : ℕ) (hr : r.Prime) (hd : r ∣ a) : r ≤ Q := hu r hr
        (by rw [he];exact dvd_mul_of_dvd_left hd _)
      rw [he]
      by_cases hb : Tall 1 a
      · exact appendVariable ha (ih a hlt ht (by omega) ha hb hr) hq (by omega) hqu he' ht
      · exact startVariable ha hb (by rw [← he];exact hn) hq (by omega) hqu he' ht

theorem generatedEscape (sep : VariableSeparation) {Q n t : ℕ} (hb : 257 ≤ Q)
    (ht : E (E Q) ≤ t) (hn : n ≤ t) (hpos : 0 < n) (hh : Tall 1 n)
    (hu : Supported Q n) : ¬ Supported Q (finish (n^t) t) := by
  intro hs
  obtain ⟨u,m,x,ht',hm,hp,hM,hx,hx',hneq,hw⟩ := variableDescent ht hn hpos hh hu
  have hy := noDecrease _ t (Nat.pow_pos (n:=t) hpos)
  have hb' := Nat.mul_le_mul_left u (hn.trans ht')
  have := doubleExp Q;have := doubleExp (E Q)
  have hl := sep Q u m x (finish (n^t) t) hb (ht.trans ht') hm hp
    (hM.trans (Nat.pow_le_pow_right (by decide) hb')) (by omega) (by omega) (by omega) hs hneq
  exact (not_lt.mpr ((movingScale hw).trans (Nat.mul_le_mul_right m (by omega)))) hl

end Googology.PFR
