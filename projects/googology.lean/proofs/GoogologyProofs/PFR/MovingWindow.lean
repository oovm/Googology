module
public import GoogologyProofs.PFR.VariableSeparation

@[expose] public section

namespace Googology.PFR

/-! ## A uniform integer window for a suffix of linear actions -/

def MovingWindow (D T M x y : ℕ) : Prop :=
  2^T*(y+D) ≤ M*(2^T*x+D) ∧ M*(2^T*x) ≤ 2^T*y+D*M

theorem beginMoving {D T A c d y : ℕ} (ha : 2^T ≤ A) (hd : d ≤ D)
    (he : y+d = A*(c+d)) : MovingWindow D T A (c+d) y := by
  have h : 2^T*(y+d) = A*(2^T*(c+d)) := by rw [he];ring
  rw [Nat.mul_add] at h
  constructor
  · rw [Nat.mul_add,Nat.mul_add A]
    have := Nat.mul_le_mul_right D ha
    omega
  · have hh := Nat.mul_le_mul ha hd
    rw [Nat.mul_comm A D] at hh;omega

theorem continueMoving {D T M x y A d z : ℕ} (h : MovingWindow D T M x y)
    (hd : d ≤ D) (ha : 1 ≤ A) (he : z+d = A*(y+d)) :
    MovingWindow D T (A*M) x z := by
  have hl : A*y ≤ z := by
    have := Nat.le_mul_of_pos_left d ha;rw [Nat.mul_add] at he;omega
  have hu : z+D ≤ A*(y+D) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hd
    have := Nat.le_mul_of_pos_left u ha
    rw [hu,← Nat.add_assoc,he,← Nat.add_assoc,Nat.mul_add A (y+d)];omega
  constructor
  · refine (Nat.mul_le_mul_left (2^T) hu).trans ?_
    rw [Nat.mul_left_comm (2^T),Nat.mul_assoc A M];exact Nat.mul_le_mul_left _ h.1
  · rw [Nat.mul_assoc A M]
    refine (Nat.mul_le_mul_left A h.2).trans ?_
    rw [Nat.mul_add,Nat.mul_left_comm A (2^T),Nat.mul_left_comm A D]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _

theorem movingScale {D t m x y : ℕ} (hw : MovingWindow D t m x y) :
    2^t*Nat.dist y (m*x) ≤ D*m := by
  obtain ⟨h1,h2⟩ := hw
  rw [Nat.mul_add,Nat.mul_add m,Nat.mul_left_comm m (2^t),Nat.mul_comm m D] at h1
  rw [Nat.mul_left_comm m (2^t)] at h2
  rcases le_total (m*x) y with h|h
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.mul_sub];omega
  · rw [Nat.dist_eq_sub_of_le h,Nat.mul_sub];omega

theorem movingAction {Q q e : ℕ} (hq : q.Prime) (hl : 2 < q) (hu : q ≤ Q)
    (he : q-1 = 2^e) (k z : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2*Q ∧ (finish q)^[k] z+d = (e+1)^k*(z+d) := by
  obtain ⟨j,hj,_⟩ := blockIndex hq hl he
  have h0 : 0 < e := hj.symm ▸ Nat.two_pow_pos j
  have hd : e ∣ 2^e := by rw [hj];exact pow_dvd_pow 2 (Nat.lt_two_pow_self (n:=j)).le
  obtain ⟨u,hu'⟩ := hd
  have hv := Nat.two_pow_pos e
  have hpos : 0 < u := by by_contra! h;rw [show u = 0 by omega,Nat.mul_zero] at hu';omega
  have hle := Nat.le_mul_of_pos_left u h0
  have h : e*(2^e+u) = (e+1)*2^e := by rw [Nat.mul_add,← hu',Nat.add_mul,Nat.one_mul]
  refine ⟨2^e+u,by omega,by omega,Nat.eq_of_mul_eq_mul_left h0 ?_⟩
  rw [Nat.mul_add,h,affineBlock hq he,Nat.mul_left_comm e,Nat.mul_add e z,h]

theorem movingSlope {Q q e t : ℕ} (hl : 2 < q) (hu : q ≤ Q) (he : q-1 = 2^e)
    (ht : E (E Q) ≤ t) : 2^t ≤ (e+1)^t ∧ 2*Q < (e+1)^t ∧ Supported Q ((e+1)^t) := by
  have h0 : 0 < e := by by_contra! h;rw [show e = 0 by omega,pow_zero] at he;omega
  have h := Nat.pow_le_pow_left (by omega : 2 ≤ e+1) t
  have := Nat.lt_two_pow_self (n:=e)
  have := doubleExp Q;have := doubleExp (E Q);have := Nat.lt_two_pow_self (n:=t)
  exact ⟨h,by omega,supportPower (by omega) (by omega) _⟩

end Googology.PFR
