module
public import GoogologyProofs.PFR.SuffixDescent

@[expose] public section

namespace Googology.PFR

/-! ## From the actual parent to the common multiplicative approximation -/

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

theorem restoreParent {u y : ℕ} (hp : ParentBlock u y) (hs : SmallSupport y) (hu : 2^528 ≤ u) :
    ∃ n t : ℕ, u ≤ t ∧ n ≤ t ∧ 0 < n ∧ Tall 1 n ∧
      (∀ r : ℕ, r.Prime → r ∣ n → r ≤ 65537) ∧ y = finish (n^t) t := by
  obtain ⟨p,q,e,t,j,m,hp,hq,hl,he,ht,_,hpt,hj,hm,hp',hr,hy⟩ := hp
  rw [hy] at hs
  have hk : t ≤ j*t := Nat.le_mul_of_pos_left _ hj
  have hv := smallBlockIndex hq hl he (by omega : 1 ≤ j*t) hs
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e ≤ 16)
  have hq' : q ≤ 65537 := by omega
  refine ⟨m*q^j,t,ht,hp' ▸ hpt,Nat.mul_pos hm (Nat.pow_pos hq.pos),?_,?_,?_⟩
  · exact ⟨q,hq,dvd_mul_of_dvd_right (dvd_pow_self q (by omega : j ≠ 0)) _,show 1 < q-1 by omega⟩
  · intro r hpr hd
    rcases hpr.dvd_mul.mp hd with hd|hd
    · exact (hr r hpr hd).le.trans hq'
    · exact (Nat.le_of_dvd hq.pos (hpr.dvd_of_dvd_pow hd)).trans hq'
  · rw [hy,Nat.mul_pow,← pow_mul,joined (Nat.pow_pos hm) (Nat.pow_pos hq.pos)
      (q:=q) (fun r hpr hd => (hr r hpr (hpr.dvd_of_dvd_pow hd)).le)
      (fun _ hpr hd => ((hq.dvd_iff_eq hpr.ne_one).mp (hpr.dvd_of_dvd_pow hd)).le),power hq]

def SmoothWindow (T M x y : ℕ) : Prop :=
  0 < M ∧ SmallSupport M ∧ M ≤ 2^(T*T) ∧ T ≤ x ∧ x ≤ T*T+shiftCap ∧
    0 < y ∧ SmallSupport y ∧ y ≠ M*x ∧ ShiftWindow T M x y

theorem actualWindow (hs : SmallSupport (after 52969 1)) :
    ∃ T M x : ℕ, 2^528 < T ∧ SmoothWindow T M x (after 52969 1) := by
  obtain ⟨n,t,ht,hn,h0,hh,hu,hy⟩ := restoreParent (actualParent hs) hs (by omega)
  obtain ⟨T,M,x,hT,hm,hp,hM,hx,hx',hneq,hw⟩ := suffixDescent (by omega : 2^528 ≤ t) hn h0 hh hu
  have hb := Nat.mul_le_mul_left T (hn.trans hT)
  refine ⟨T,M,x,by omega,hm,hp,hM.trans (Nat.pow_le_pow_right (by decide) hb),hx,hx',afterPos _,hs,?_,?_⟩
  · rw [hy];exact hneq
  · rw [hy];exact hw

end Googology.PFR
