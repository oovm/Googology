module
public import GoogologyProofs.PFR.SparseWindow

@[expose] public section

namespace Googology.PFR

/-! ## Descent through both the last child and the prefix of a linear child -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

theorem sparseDescent {Q n t : ℕ} (ht : Q ≤ t) (hn : n ≤ t) (hpos : 0 < n) (hh : Tall 1 n)
    (hu : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Q) : SparseWindow Q t n (finish (n^t) t) := by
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
      exact sparseChild (ih (q-1) (by omega) (t:=c+(q-1)) (by omega) (by omega) (by omega) h hr)
        (by omega) (by omega) (by
          intro h3
          have := h3 q hq hq'
          have := tallSize (show 0 < q-1 by omega) h
          omega)
    · obtain ⟨e,he'⟩ := binaryOnly (q-1) (by omega) h
      have hlt : a < n := by have := Nat.mul_lt_mul_of_pos_left hq.one_lt ha;omega
      have hr (r : ℕ) (hr : r.Prime) (hd : r ∣ a) : r ≤ Q := hu r hr
        (by rw [he];exact dvd_mul_of_dvd_left hd _)
      rw [he]
      by_cases hb : Tall 1 a
      · exact sparseAppend ha (ih a hlt ht (by omega) ha hb hr) hq (by omega) hqu he' ht
          (fun v hv hv' => hl v hv (by rw [he];exact dvd_mul_of_dvd_left hv' _))
      · exact sparseStart ha hb (by rw [← he];exact hn) hq (by omega) hqu he' ht

end Googology.PFR
