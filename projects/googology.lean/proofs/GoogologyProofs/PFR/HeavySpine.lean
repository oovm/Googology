module
public import GoogologyProofs.PFR.ForestWeight

@[expose] public section

namespace Googology.PFR

/-! ## Reduced denominators and complete side forests on one chosen path -/

theorem heavyCancel {M H F Z d p x t a : ℕ} (hf : 0 < F) (hh : H = F*d)
    (hm : M = F*Z) (he : 3^(t+a)*M = H*p + F*x) :
    d*p+x = 3^(t+a)*Z := by
  rw [hh,hm] at he
  apply Nat.eq_of_mul_eq_mul_left hf
  calc
    _ = F*d*p+F*x := by ring
    _ = _ := he.symm
    _ = _ := by ring

theorem heavyPenultimate {p x d t a l Z : ℕ}
    (hs : x*3^l < d) (hd : d < 3^(l+a)) (he : d*p+x = 3^(t+a)*Z) :
    3^t*Z ≤ 3^l*p := by
  have hx : x < 3^a := by
    have h := hs.trans hd
    rw [pow_add,Nat.mul_comm (3^l)] at h
    exact Nat.lt_of_mul_lt_mul_right h
  have hh := Nat.mul_le_mul_right p hd.le
  rw [pow_add] at hh
  have he' : 3^t*Z*3^a = d*p+x := by rw [he,pow_add];ring
  by_contra! hb
  have hc := Nat.mul_le_mul_right (3^a) (show 3^l*p+1 ≤ 3^t*Z from hb)
  rw [he',Nat.add_mul,Nat.one_mul,show 3^l*p*3^a=3^l*3^a*p by ring] at hc
  omega

theorem heavyTail {p x d t a l Z q : ℕ} (hz : 0 < Z)
    (hs : x*3^l < d) (hd : d < 3^(l+a)) (he : d*p+x = 3^(t+a)*Z)
    (hp : 2*3^a < p) (hq : 2*3^l*p < q) :
    2*3^t < q ∧ 4*d < q := by
  have h := heavyPenultimate hs hd he
  have h1 := (Nat.le_mul_of_pos_right (3^t) hz).trans h
  have h2 := Nat.mul_lt_mul_of_pos_left hp (show 0 < 3^l from Nat.pow_pos (by decide))
  rw [show 3^l*(2*3^a)=2*3^(l+a) by rw [pow_add];ring] at h2
  rw [Nat.mul_assoc] at hq
  omega

theorem heavyLastSide {p r x d a l : ℕ} (hx : 0 < x) (hs : x*3^l*r < 2*d)
    (hd : d < 3^(l+a)) (hp : 2*3^a < p) : r < p := by
  have h := Nat.mul_le_mul_right r (Nat.le_mul_of_pos_left (3^l) hx)
  have hu := (h.trans_lt hs).trans (Nat.mul_lt_mul_of_pos_left hd (by decide : 0 < 2))
  rw [pow_add,← Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc] at hu
  exact (Nat.lt_of_mul_lt_mul_left hu).trans hp

theorem heavySmallPart {M F Z d H q : ℕ} (hm : M = F*Z) (hz : 0 < Z)
    (hh : H = F*d) (hmq : M < q) (hdq : 4*d < q) :
    4*H < q*q := by
  have h := Nat.le_mul_of_pos_right F hz
  rw [hh,← Nat.mul_assoc,Nat.mul_comm 4, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_lt (by omega) hdq

theorem heavyLargestSide {r F d H q h : ℕ} (hr : r.Prime) (hd : r ∣ h) (hh : h ∣ H)
    (he : H = F*d) (hf : 0 < F) (hp : 0 < d) (hfq : F < q) (hdq : d < q) : r < q := by
  have hu := hd.trans hh
  rw [he] at hu
  rcases hr.dvd_mul.mp hu with hu | hu
  · exact (Nat.le_of_dvd hf hu).trans_lt hfq
  · exact (Nat.le_of_dvd hp hu).trans_lt hdq

theorem heavyExponent {p x d t a l Z B : ℕ} (hz : 0 < Z) (hx : x < p)
    (hd : d < 3^(l+a)) (he : d*p+x = 3^(t+a)*Z) (hb : p ≤ 3^B) : t < l+B := by
  have ht := (Nat.le_mul_of_pos_right (3^(t+a)) hz).trans he.ge
  have hu := Nat.mul_le_mul_right p (show d+1 ≤ 3^(l+a) from hd)
  rw [Nat.add_mul,Nat.one_mul] at hu
  have hv := Nat.mul_le_mul_left (3^(l+a)) hb
  rw [← pow_add] at hv
  have ha : 3^(t+a) < 3^(l+a+B) := (show 3^(t+a) < 3^(l+a)*p by omega).trans_le hv
  have hh : t+a < l+a+B := by
    by_contra! h
    exact (not_le.mpr ha) (Nat.pow_le_pow_right (by decide) h)
  omega

theorem heavyAbsorption {M J t : ℕ} (hm : M < 3^(J+2))
    (ht : 4096*(J+1) ≤ t) : M^128 < 3^t := by
  have h := Nat.pow_lt_pow_left hm (by decide : 128 ≠ 0)
  rw [← pow_mul] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem heavySidePower {H F M d t R : ℕ} (hh : H = F*d) (hf : F ≤ M)
    (hm : M^128 < 3^t) (ht : t ≤ R) (hd : d ≤ 3^R) :
    H^128 ≤ 3^(129*R) := by
  have h := (Nat.pow_le_pow_left hf 128).trans (hm.le.trans (Nat.pow_le_pow_right (by decide) ht))
  rw [hh,mul_pow]
  have hu := Nat.mul_le_mul h (Nat.pow_le_pow_left hd 128)
  rw [← pow_mul,← pow_add,show R+R*128 = 129*R by omega] at hu
  exact hu

theorem heavyRatio {H Y R : ℕ} (hr : 0 < R) (hy : 2^Y ≤ H)
    (hh : H^128 ≤ 3^(129*R)) : 5*Y < 8*R := by
  have h := (Nat.pow_le_pow_left hy 128).trans hh
  have hu := (Nat.pow_le_pow_left h 41).trans (show (3^(129*R))^41 ≤ 2^(65*(129*R)) by
    rw [← pow_mul,Nat.mul_comm (129*R),pow_mul 3 41,pow_mul 2 65]
    exact Nat.pow_le_pow_left (by decide : 3^41 ≤ 2^65) _)
  rw [← pow_mul,← pow_mul] at hu
  have hv : Y*(128*41) ≤ 65*(129*R) := by
    by_contra! hb
    exact (not_lt.mpr hu) (Nat.pow_lt_pow_right (by decide) hb)
  omega

theorem heavyShare {K D H i A B V F M Z d p x t a l W C : ℕ}
    (f : FactorForest K D H i A B V) (hh : H = F*d) (hf : F ≤ M)
    (hm : M^128 < 3^t) (hz : 0 < Z) (hx : x < p)
    (hd : d < 3^(l+a)) (he : d*p+x = 3^(t+a)*Z)
    (hp : p ≤ 3^C) (ha : a ≤ C) (hl : l ≤ W) :
    t < W+C ∧ 5*(A+B+W+C) < 13*(W+C) := by
  have ht := heavyExponent hz hx hd he hp
  have h := heavySidePower hh hf hm (show t ≤ W+C by omega)
    (hd.le.trans (Nat.pow_le_pow_right (by decide) (show l+a ≤ W+C by omega)))
  have h1 := heavyRatio (by omega : 0 < W+C) (forestSandwich f).1 h
  omega

theorem heavyLastLeaves {K D r i A B V p C : ℕ}
    (f : FactorForest K D r i A B V) (hr : r < p) (hp : p ≤ 3^C) :
    5*(A+B) < 8*C := by
  have hy := (forestSandwich f).1.trans_lt (hr.trans_le hp)
  have h := Nat.pow_lt_pow_left hy (by decide : 5 ≠ 0)
  rw [← pow_mul,← pow_mul, Nat.mul_comm (A+B),Nat.mul_comm C,pow_mul 3 5] at h
  have h1 := h.trans_le (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) C)
  rw [← pow_mul] at h1
  by_contra! hb
  exact (not_le.mpr h1) (Nat.pow_le_pow_right (by decide) hb)

theorem heavyOnlyOne {Y R S T i j : ℕ} (h : 5*Y < 8*R)
    (hs : R ≤ S) (ht : R ≤ T) (hi : S ≤ i) (hj : T ≤ j) : Y < i+j := by
  omega

theorem heavyAfterRival {Y R S i j : ℕ} (h : 5*Y < 8*R) (hs : R ≤ S)
    (hi : S ≤ i) (hj : i+j ≤ Y) : 5*j < 3*R := by
  omega

theorem heavyCombined {Y R C V i j : ℕ} (h : 5*Y < 8*R)
    (hi : R+V ≤ i) (hj : C ≤ j) (hv : j ≤ V) (hy : i+V ≤ Y) : 10*C < 3*R := by
  omega

theorem heavyRootBudget {K D H i A B V k R : ℕ}
    (f : FactorForest K D H i A B V) (h : 5*(A+B) < 8*R)
    (hk : k ≤ H.factorization 2) : 5*(k+V+B) < 8*R := by
  have := forestTwos f
  omega

theorem heavyProductLimit {H M F d Y R : ℕ} (hh : H = F*d) (hf : F ≤ M)
    (hd : d < 3^R) (hy : 5^Y ≤ H) (hm : M^128 < 3^R) : 10*Y < 7*R := by
  have h := heavySidePower hh hf hm (le_refl R) hd.le
  have h1 := (Nat.pow_le_pow_left hy 128).trans h
  have h2 := (Nat.pow_le_pow_left h1 16).trans (show (3^(129*R))^16 ≤ 5^(11*(129*R)) by
    rw [← pow_mul,Nat.mul_comm (129*R),pow_mul 3 16,pow_mul 5 11]
    exact Nat.pow_le_pow_left (by decide : 3^16 ≤ 5^11) _)
  rw [← pow_mul,← pow_mul] at h2
  have hv : Y*(128*16) ≤ 11*(129*R) := by
    by_contra! hb
    exact (not_lt.mpr h2) (Nat.pow_lt_pow_right (by decide) hb)
  have hr : 0 < R := by
    by_contra! hb
    have hu : R = 0 := by omega
    rw [hu,pow_zero] at hd
    have hd0 : d = 0 := by omega
    rw [hh,hd0,Nat.mul_zero] at hy
    exact (not_lt.mpr hy) (Nat.pow_pos (by decide))
  omega

/-- An affine score along a specified prefix. The first two fields of each
row count immediate leaves and alternative large children, respectively. -/
inductive HeavyTrace : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (C : ℕ) : HeavyTrace C 0 1 C
  | step {C S J y : ℕ} (s j : ℕ) : HeavyTrace C S J y →
      HeavyTrace C (s+S) ((j+1)*J) (s+(j+1)*y)

theorem heavyTraceBounds {C S J y : ℕ} (ht : HeavyTrace C S J y) :
    1 ≤ J ∧ S+J*C ≤ y := by
  induction ht with
  | nil => simp
  | @step S J y s j _ ih =>
    have h := Nat.mul_le_mul_left (j+1) ih.2
    have hf := Nat.le_mul_of_pos_left S (by omega : 0 < j+1)
    have hu := Nat.le_mul_of_pos_left J (by omega : 0 < j+1)
    rw [Nat.mul_add,← Nat.mul_assoc] at h
    omega

theorem heavyTraceShare {C S J y L R B V j W : ℕ} (ht : HeavyTrace (W+j*C) S J y)
    (hr : R = W+C) (hl : L = S+R+B+V) (hv : 5*V < 8*C)
    (hb : 5*(B+V) < 8*R) (hj : 1 ≤ j)
    (h1 : J = 1 → B = 0) (h2 : j = 1 → V = 0) :
    10*L < 13*y ∧ (3 ≤ J ∨ (J = 1 ∧ j ≠ 2) → L ≤ y) := by
  obtain ⟨hJ,hy⟩ := heavyTraceBounds ht
  have hc := Nat.le_mul_of_pos_left C hj
  have hd := Nat.le_mul_of_pos_left (W+j*C) hJ
  by_cases h : J = 1
  · have hh := h1 h
    by_cases h' : j = 1
    · have he := h2 h'
      omega
    have hu := Nat.mul_le_mul_right C (show 2 ≤ j by omega)
    refine ⟨by omega,fun hx => ?_⟩
    have hh' := Nat.mul_le_mul_right C (show 3 ≤ j by omega)
    omega
  have hu := Nat.mul_le_mul_right (W+j*C) (show 2 ≤ J by omega)
  refine ⟨by omega,fun hx => ?_⟩
  have hh' := Nat.mul_le_mul_right (W+j*C) (show 3 ≤ J by omega)
  omega

theorem heavyKnownSibling {L y s : ℕ} (h : 10*L < 13*y) (hl : 8 ≤ L) :
    s+4+L < s+2*y := by
  omega

theorem heavyFreeRoot {Y R L S J j C W y : ℕ} (ht : HeavyTrace (W+j*C) S J y)
    (hr : R = W+C) (hb : 5*Y < 8*R) (hl : L ≤ S+R+Y) (hj : 1 ≤ j)
    (hJ : 3 ≤ J) : L < y := by
  obtain ⟨_,hy⟩ := heavyTraceBounds ht
  have hc := Nat.le_mul_of_pos_left C hj
  have hu := Nat.mul_le_mul_right (W+j*C) hJ
  omega

theorem heavyFringeTest {L R B y z : ℕ} (hL : L ≤ 7+R) (hy : 10*R < 13*y)
    (hb : 7+B ≤ L) (hz : y ≤ z) : 10*B < 13*z := by
  omega

/-- A continuation at the same node after the prescribed choices. -/
inductive HeavyPrefix : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (D n : ℕ) : HeavyPrefix D n D n 0 1
  | step {D n p d m S J : ℕ} : p.Prime → 3 < p → p ∣ n →
      HeavyPrefix D (p-1) d m S J →
      HeavyPrefix (D+1) n d m (smallLeaves n + liveRoots n*S) (liveRoots n*J)

theorem heavyAppend {D n d m S J y : ℕ} (h : HeavyPrefix D n d m S J)
    (hs : ForestSpine d m y) : ForestSpine D n (S+J*y) := by
  induction h with
  | stop => simpa using hs
  | @step D n p d m S J hp hl hd _ ih =>
    have ht := ForestSpine.next hp hl hd (ih hs)
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc] at ht
    exact ht

theorem heavyComplete {K D n d m S J i A B V : ℕ} (h : HeavyPrefix D n d m S J)
    (f : FactorForest K d m i A B V) :
    ∃ y, ForestSpine d m y ∧ A+B ≤ y ∧ ForestSpine D n (S+J*y) ∧ S+J*(A+B) ≤ S+J*y := by
  obtain ⟨y,hy,hb⟩ := forestSingleSpine f
  exact ⟨y,hy,hb,heavyAppend h hy,Nat.add_le_add_left (Nat.mul_le_mul_left J hb) S⟩

theorem heavyPathChoice {K D n d m S J i A B V L : ℕ}
    (h : HeavyPrefix D n d m S J) (f : FactorForest K d m i A B V)
    (hl : L ≤ S+J*(A+B)) : ∃ z, ForestSpine D n z ∧ L ≤ z ∧
      ∃ y, ForestSpine d m y ∧ A+B ≤ y ∧ z = S+J*y := by
  obtain ⟨y,hy,hb,hz,hu⟩ := heavyComplete h f
  exact ⟨_,hz,hl.trans hu,y,hy,hb,rfl⟩

theorem heavySeedChoice {K D n d m S J i A B V L T y b : ℕ}
    (h : HeavyPrefix D n d m S J) (f : FactorForest K d m i A B V)
    (hb : 2 ≤ b) (h2 : b = 2 → L = 7+T ∧ 8 ≤ T ∧ 10*T < 13*y ∧ 3+2*y ≤ S+J*(A+B))
    (h3 : 3 ≤ b → L < S+J*(A+B)) :
    ∃ z, ForestSpine D n z ∧ L < z ∧ ∃ w, ForestSpine d m w ∧ A+B ≤ w ∧ z = S+J*w := by
  have hu : L+1 ≤ S+J*(A+B) := by
    rcases hb.eq_or_lt with he | he
    · obtain ⟨hl,ht,hr,hs⟩ := h2 he.symm
      have h1 := heavyKnownSibling (s:=3) hr ht
      omega
    exact h3 he
  exact heavyPathChoice h f hu

theorem heavySuffixBarrier {D n d m S J K i A B V L Z : ℕ}
    (h : HeavyPrefix D n d m S J) (f : FactorForest K d m i A B V)
    (hl : L < S+J*(A+B)) (hu : ∀ y, ForestSpine d m y → y ≤ Z) : L < S+J*Z := by
  obtain ⟨y,hy,ha,_,_⟩ := heavyComplete h f
  exact hl.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left J (ha.trans (hu y hy))) S)

theorem heavyFringeBarrier {D n d m S J K i A B V L j s e : ℕ}
    (h : HeavyPrefix D n d m S J) (f : FactorForest K d m i A B V)
    (hl : L < S+J*(A+B)) (hf : fringeFits j s e d m) : L < S+J*fringeBound j s e d := by
  exact heavySuffixBarrier h f hl (fun _ hy => forestSpineFringe hy hf)

end Googology.PFR
