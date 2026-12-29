module
public import GoogologyProofs.PFR.NonlinearMass

@[expose] public section

namespace Googology.PFR

/-! ## Follow the largest generated prime to the last block of equal actions. -/

theorem largestSplit {n : ℕ} (hn : 1 < n) :
    ∃ a q : ℕ, 0 < a ∧ q.Prime ∧ n = a*q ∧ (∀ r : ℕ, r.Prime → r ∣ n → r ≤ q) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.minFac_dvd n
    have hq := Nat.div_pos (Nat.minFac_le (by omega : 0 < n)) hp.pos
    have he := Nat.mul_div_cancel' hd
    by_cases hu : 1 < n/n.minFac
    · obtain ⟨a,q,ha,hq',he',hl⟩ := ih _ (Nat.div_lt_self (by omega) hp.one_lt) hu
      have hle := Nat.minFac_le_of_dvd hq'.two_le (dvd_trans
        (show q ∣ n/n.minFac by rw [he'];exact dvd_mul_left _ _) (Nat.div_dvd_of_dvd hd))
      refine ⟨n.minFac*a,q,Nat.mul_pos hp.pos ha,hq',by rw [Nat.mul_assoc,← he',he],?_⟩
      intro r hr hdr
      rw [← he] at hdr
      rcases hr.dvd_mul.mp hdr with h|h
      · exact ((hp.dvd_iff_eq hr.ne_one).mp h).symm.le.trans hle
      · exact hl _ hr h
    · rw [show n/n.minFac = 1 by omega,Nat.mul_one] at he
      refine ⟨1,n.minFac,by decide,hp,by rw [Nat.one_mul,he],?_⟩
      intro r _ hdr;rw [he];exact Nat.le_of_dvd (by omega) hdr

theorem lastPower {n a q : ℕ} (ha : 0 < a) (hq : q.Prime) (he : n = a*q)
    (hl : ∀ r : ℕ, r.Prime → r ∣ n → r ≤ q) (t c : ℕ) :
    finish (n^t) c = (finish q)^[t] (finish (a^t) c) := by
  have hx (r : ℕ) (hr : r.Prime) (hd : r ∣ a^t) : r ≤ q :=
    hl r hr (by rw [he];exact dvd_mul_of_dvd_left (hr.dvd_of_dvd_pow hd) _)
  have hy (r : ℕ) (hr : r.Prime) (hd : r ∣ q^t) : q ≤ r :=
    ((hq.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hd)).le
  rw [he,Nat.mul_pow,joined (Nat.pow_pos ha) (Nat.pow_pos hq.pos) hx hy,power hq]

def LastBlock (p t y : ℕ) : Prop :=
  ∃ q e k z : ℕ, q.Prime ∧ 2 < q ∧ q < p ∧ q-1 = 2^e ∧
    t ≤ k ∧ k ≤ z ∧ y = (finish q)^[k] z

theorem descendLast {p : ℕ} (hp : p.Prime) (ht : Tall 1 (p-1)) (c : ℕ) :
    LastBlock p (c+(p-1)) (finish p c) := by
  induction p using Nat.strong_induction_on generalizing c with
  | ind p ih =>
    obtain ⟨r,hr,hd,hr'⟩ := ht
    change 1 < r-1 at hr'
    have hn := Nat.sub_pos_of_lt hp.one_lt
    have hrp := Nat.le_of_dvd hn hd
    obtain ⟨a,q,ha,hq,he,hl⟩ := largestSplit (show 1 < p-1 by omega)
    have hlo := hl _ hr hd
    have hi := Nat.le_of_dvd hn (show q ∣ p-1 by rw [he];exact dvd_mul_left _ _)
    let t := c+(p-1)
    let z := finish (a^t) t
    have hz : t ≤ z := noDecrease _ _ (Nat.pow_pos ha)
    have hy : finish p c = (finish q)^[t] z := by
      rw [prime hp,lastPower ha hq he hl]
    by_cases hu : Tall 1 (q-1)
    · let u := (finish q)^[t-1] z
      have heq : finish p c = finish q u := by
        rw [hy,← Nat.succ_pred_eq_of_pos (show 0 < t by unfold t;omega),Function.iterate_succ_apply',Nat.pred_eq_sub_one]
      have hz' : z ≤ u := by
        rw [show u = finish (q^(t-1)) z from (power hq _ _).symm]
        exact noDecrease _ _ (Nat.pow_pos hq.pos)
      obtain ⟨q',e,k,w,hq',h1,h2,h3,h4,h5,h6⟩ := ih q (by omega) hq hu u
      exact ⟨q',e,k,w,hq',h1,by omega,h3,le_trans (hz.trans hz') ((Nat.le_add_right _ _).trans h4),h5,heq.trans h6⟩
    · obtain ⟨e,he'⟩ := binaryOnly (q-1) (Nat.sub_pos_of_lt hq.one_lt) hu
      exact ⟨q,e,t,z,hq,by omega,by omega,he',le_rfl,hz,hy⟩

end Googology.PFR
