module
public import GoogologyProofs.PFR.TernaryBlocks

@[expose] public section

namespace Googology.PFR

/-! ## Packing interior weights for all pairs of high ternary positions -/

/-- The extra factor two comes from the two even entries, including for empty interiors. -/
theorem peakCross {Q k i j u v B C R S A e : ℕ} {a x : ℕ → ℕ}
    (h : ColumnTrace Q k a x) (h1 : TernarySpan Q a x i j B R)
    (h2 : TernarySpan Q a x u v C S) (hi : i < u) (hu : u < k)
    (hl : A ≤ a i) (hm : A ≤ a u) (ha : A ≤ a j) (hb : A ≤ a v)
    (hr : 3^e ∣ R) (hs : 3^e ∣ S) :
    2*3^e*3^(A+A) < Q*max B C := by
  obtain ⟨_,hb1,hb2,_,hd⟩ := spanBounds h1
  obtain ⟨_,hc1,hc2,_,he⟩ := spanBounds h2
  have hn := spanCrossDistinct h hi hu.le hb1 hc1 hb2 hc2
  have even (r : ℕ) (ht : r < k) : 2 ∣ x r := by
    have hd := (columnOrders h (r+1) ht).2 r (by omega)
    have ht := Nat.pow_dvd_of_le_of_pow_dvd (by omega : 1 ≤ (x r).factorization 2) (Nat.ordProj_dvd (x r) 2)
    simpa using ht
  have h3 := (Nat.mul_dvd_mul hr (pow_dvd_pow 3 ha)).trans hd
  have h4 := (Nat.mul_dvd_mul hs (pow_dvd_pow 3 hb)).trans he
  have hx := Nat.mul_dvd_mul_left C h3
  have hy := Nat.mul_dvd_mul_left B h4
  have h5 : 3^e*3^A ∣ C*x i+C*B*Q := by
    rw [Nat.mul_assoc C B,← Nat.mul_add];exact (dvd_mul_left _ _).trans hx
  have h6 : 3^e*3^A ∣ B*x u+C*B*Q := by
    rw [Nat.mul_comm C B,Nat.mul_assoc,← Nat.mul_add];exact (dvd_mul_left _ _).trans hy
  have small (r z : ℕ) (hr : r ≤ k) (hv : A ≤ a r) (hz : z ≤ max B C) :
      z*x r*3^A < Q*max B C := by
    have h7 := (Nat.mul_le_mul_left (x r) (Nat.pow_le_pow_right (by decide : 0 < 3) hv)).trans_lt
      (columnSize h r hr).1
    rw [Nat.mul_assoc,Nat.mul_comm z]
    exact Nat.mul_lt_mul_of_lt_of_le h7 hz (by omega)
  have hs := small i C (by omega) hl (le_max_right _ _)
  have ht := small u B hu.le hm (le_max_left _ _)
  have cop : Nat.Coprime 2 (3^e*3^A) := by
    rw [← pow_add]
    exact (show Nat.Coprime 2 3 by decide).pow_right _
  have hi2 : 2 ∣ C*x i := dvd_mul_of_dvd_right (even i (by omega)) _
  have hu2 : 2 ∣ B*x u := dvd_mul_of_dvd_right (even u hu) _
  rw [pow_add,← Nat.mul_assoc,Nat.mul_assoc 2]
  rcases lt_or_gt_of_ne hn with hh|hh
  · have hg := Nat.dvd_sub h6 h5
    rw [Nat.add_sub_add_right] at hg
    have hh2 := cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hu2 hi2) hg
    exact (Nat.mul_le_mul_right _ ((Nat.le_of_dvd (by omega) hh2).trans (Nat.sub_le _ _))).trans_lt ht
  · have hg := Nat.dvd_sub h5 h6
    rw [Nat.add_sub_add_right] at hg
    have hh2 := cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hi2 hu2) hg
    exact (Nat.mul_le_mul_right _ ((Nat.le_of_dvd (by omega) hh2).trans (Nat.sub_le _ _))).trans_lt hs

/-- For a common entrance the earlier endpoint is inside the longer interval. -/
theorem peakSameStart {Q A c e f : ℕ} (hq : 3^A ≤ Q)
    (hc : 0 < c) (he : e+A ≤ f) :
    3^e*3^(A+A) ≤ 3^f*(Q*c) := by
  rw [← pow_add,← Nat.add_assoc,pow_add (3 : ℕ) (e+A)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he)
    (hq.trans (Nat.le_mul_of_pos_right Q hc))

/-- In an ordered pair of intervals, the price can be charged to the heavier one. -/
theorem peakOrdered {Q A e f b c : ℕ} (hq : Q^2 ≤ 3^(3*A))
    (hb : 3^A*b < Q)
    (h : 3^(A+A) < Q*b ∨ 3^e*3^(A+A) < 3^f*(Q*c)) :
    3^e*3^(A+A) ≤ 3^f*(Q*c) := by
  rcases h with h|h
  · have hd := Nat.mul_lt_mul_of_pos_right h (show 0 < 3^A by exact Nat.pow_pos (by decide))
    have hx := Nat.mul_lt_mul_of_pos_left hb (show 0 < Q by omega)
    rw [show 3*A=A+A+A by omega,pow_add (3 : ℕ) (A+A),pow_two] at hq
    rw [show Q*b*3^A=Q*(3^A*b) by ring] at hd
    exact False.elim ((not_lt_of_ge hq) (hd.trans hx))
  · exact h.le

/-- Pack any family, with ties allowed; each initial segment may be used separately. -/
theorem peakFamily {Q T r D M U : ℕ} {e z : ℕ → ℕ}
    (hq : 0 < Q) (hu : T*U ≤ Q) (hb : ∀ i ≤ r, 1 ≤ z i)
    (hp : ∀ i ≤ r, ∀ j ≤ r, i ≠ j → 3^(e i) ≤ 3^(e j) →
      T^2 ≤ Q*z i ∨ 3^(e i)*T^2 ≤ 3^(e j)*(Q*z j))
    (hm : ∀ i ≤ r, e i ≤ M) (hz : ∏ i ∈ Finset.range (r+1), z i ≤ U^D) :
    T^(2*r+D) ≤ 3^M*Q^(r+D) := by
  have hr (i : ℕ) (hi : i ∈ Finset.range (r+1)) : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  obtain ⟨j,hj,h⟩ := spanProduct (P:=T^2) (Q:=Q) (D:=1) (s:=Finset.range (r+1))
    (w:=fun i => 3^(e i)) (b:=z) (fun _ _ => Nat.pow_pos (by decide))
    (fun i hi => hb i (hr i hi)) (fun i hi j hj => hp i (hr i hi) j (hr j hj))
    (Finset.nonempty_range_iff.mpr (by omega))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,Nat.add_sub_cancel,
    Nat.one_mul,pow_succ Q,← pow_mul] at h
  rw [show ∀ a b c : ℕ, a*(b*Q*c)=Q*(a*b*c) from fun _ _ _ => by ring] at h
  have hh := Nat.le_of_mul_le_mul_left h hq
  rw [pow_add,pow_add Q]
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [Nat.mul_assoc (3^(e j)*Q^r),← Nat.mul_assoc (3^M)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hm j (hr j hj))))
    ((Nat.mul_le_mul_right _ hz).trans (by rw [← mul_pow,Nat.mul_comm U];exact Nat.pow_le_pow_left hu _))

/-- Charge each factor once per crossing interval, including overlapping interiors. -/
theorem peakOverlap {r n D : ℕ} {factors : ℕ → ℕ} {z : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hp : ∀ j < n, 0 < factors j)
    (hz : ∀ i < r, z i = ∏ j ∈ Finset.range n, (factors j)^(f i j))
    (hc : ∀ j < n, (∑ i ∈ Finset.range r, f i j) ≤ D) :
    (∏ i ∈ Finset.range r, z i) ≤ (∏ j ∈ Finset.range n, factors j)^D := by
  rw [Finset.prod_congr (rfl : Finset.range r = _) (fun i hi => hz i (Finset.mem_range.mp hi)),
    Finset.prod_comm,← Finset.prod_pow]
  apply Finset.prod_le_prod
  intro j hj
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (hp j (Finset.mem_range.mp hj)) (hc j (Finset.mem_range.mp hj))

theorem peakCut {l r m : ℕ} (h : l+r ≤ m) : l*r ≤ m^2/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  apply le_trans _ (Nat.pow_le_pow_left h 2)
  rcases le_total l r with hl|hl
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
    exact le_trans (Nat.le_add_right _ (d^2)) (le_of_eq (by ring))
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
    exact le_trans (Nat.le_add_right _ (d^2)) (le_of_eq (by ring))

/-- The endpoints themselves each consume at least A units. -/
theorem peakEnds {Q k l M A : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hl : 0 < l) (hk : l < k) (ha : A ≤ a l) (hb : A ≤ a k)
    (hm : M = ∑ i ∈ Finset.range (k-l-1), a (l+i+1)) :
    2*(M+A) ≤ k*Nat.log 3 Q := by
  let s := (Finset.range (k-l)).image (fun i => l+i)
  have hs : s ⊆ Finset.range k := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj;omega)
  have hv := selectedColumns h s hs
  have hin : Function.Injective (fun i : ℕ => l+i) := fun _ _ he => Nat.add_left_cancel he
  unfold s at hv
  rw [Finset.sum_image hin.injOn,Finset.card_image_of_injective _ hin,Finset.card_range,
    Finset.sum_add_distrib] at hv
  have hd := columnSumShift (fun i => a (l+i)) (k-l)
  simp only [← Nat.add_assoc,Nat.add_zero,show l+(k-l)=k by omega] at hd
  have hh : (∑ i ∈ Finset.range (k-l), a (l+i+1)) = M+a k := by
    have h1 := Finset.sum_range_succ (fun i => a (l+i+1)) (k-l-1)
    rw [show k-l-1+1=k-l by omega,show l+(k-l-1)+1=k by omega] at h1
    exact h1.trans (by rw [hm])
  have hu := Nat.mul_le_mul_right (Nat.log 3 Q) (show k-l+1 ≤ k by omega)
  omega

/-- Exponent comparison for each prefix of the sorted intervals. -/
theorem peakRank {Q A b c i D M : ℕ}
    (hp : (3^A)^(2*i+D) ≤ 3^M*Q^(i+D)) (ht : Q^b ≤ (3^A)^c) :
    (2*b*i+b*D)*A ≤ M*b+c*(i+D)*A := by
  have hx : ((3^A)^(2*i+D))^b ≤ (3^M)^b*((3^A)^c)^(i+D) := (Nat.pow_le_pow_left hp b).trans (by
    rw [mul_pow,← pow_mul Q,Nat.mul_comm (i+D),pow_mul Q]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht (i+D)))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add] at hx
  rw [show (2*b*i+b*D)*A = A*((2*i+D)*b) by ring,
    show c*(i+D)*A = A*(c*(i+D)) by ring]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hx

/-- Convert the multiplicative budget to an integral length test. -/
theorem peakScale {Q A b c r D M k : ℕ} (hq : 0 < Q) (ha : 0 < A)
    (hp : (3^A)^(2*r+D) ≤ 3^M*Q^(r+D)) (ht : Q^b ≤ (3^A)^c)
    (he : 2*(M+A) ≤ k*Nat.log 3 Q) :
    2*b*(2*r+D+1) ≤ c*(2*(r+D)+k) := by
  have hp1 := peakRank hp ht
  have hy := (Nat.pow_le_pow_left (Nat.pow_log_le_self 3 hq.ne') b).trans ht
  rw [← pow_mul,← pow_mul] at hy
  have hp2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hy
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = 2*(A*(2*r+D)*b)+2*A*b := by ring
    _ ≤ 2*(M*b+A*c*(r+D))+2*A*b := by
      rw [show A*(2*r+D)*b=(2*b*r+b*D)*A by ring,show A*c*(r+D)=c*(r+D)*A by ring];omega
    _ = 2*(M+A)*b+2*(A*c*(r+D)) := by ring
    _ ≤ k*Nat.log 3 Q*b+2*(A*c*(r+D)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right b he) _
    _ = k*(Nat.log 3 Q*b)+2*(A*c*(r+D)) := by ring
    _ ≤ k*(A*c)+2*(A*c*(r+D)) := Nat.add_le_add_right (Nat.mul_le_mul_left k hp2) _
    _ = _ := by ring

/-- Sum the rank bounds before paying for the total coverage of each position. -/
theorem peakRankSum {A b c N D M : ℕ} {e : ℕ → ℕ}
    (h : ∀ i < N, (2*b*i+b*D)*A ≤ e i*b+c*(i+D)*A)
    (hs : (∑ i ∈ Finset.range N, e i) ≤ D*M) :
    (2*b*(N*(N-1))+2*b*D*N)*A ≤ 2*D*M*b+c*(N*(N-1)+2*D*N)*A := by
  have ht : 2*(∑ i ∈ Finset.range N, i) = N*(N-1) := by
    clear h hs
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.mul_add,ih]
      cases n with
      | zero => decide
      | succ n => simp only [Nat.add_sub_cancel]; ring
  have hu := Finset.sum_le_sum (s:=Finset.range N) (fun i hi => h i (Finset.mem_range.mp hi))
  simp only [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,smul_eq_mul] at hu
  rw [← Finset.mul_sum, Nat.mul_assoc N b] at hu
  rw [← ht]
  calc
    _ = 2*((2*b*(∑ i ∈ Finset.range N, i)+N*(b*D))*A) := by ring
    _ ≤ 2*((∑ i ∈ Finset.range N, e i)*b+c*((∑ i ∈ Finset.range N, i)+N*D)*A) :=
      Nat.mul_le_mul_left _ hu
    _ ≤ 2*(D*M*b+c*((∑ i ∈ Finset.range N, i)+N*D)*A) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right b hs) _)
    _ = _ := by ring

/-- The ranked-interval test; a strict violation at k = d-1 rules out height at most d. -/
theorem peakWindow {Q A b c N D M k : ℕ} {e : ℕ → ℕ} (hq : 0 < Q) (ha : 0 < A)
    (ht : Q^b ≤ (3^A)^c) (he : 2*(M+A) ≤ k*Nat.log 3 Q)
    (hp : ∀ i < N, (3^A)^(2*i+D) ≤ 3^(e i)*Q^(i+D))
    (hs : (∑ i ∈ Finset.range N, e i) ≤ D*M) :
    2*b*(N*(N-1))+2*b*D*N+2*b*D ≤ c*(N*(N-1)+2*D*N+D*k) := by
  have hr := peakRankSum (fun i hi => peakRank (hp i hi) ht) hs
  have hy := (Nat.pow_le_pow_left (Nat.pow_log_le_self 3 hq.ne') b).trans ht
  rw [← pow_mul,← pow_mul] at hy
  have hz := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hy
  have hv : 2*D*(M+A)*b ≤ D*k*(A*c) := by
    rw [show 2*D*(M+A)*b = D*(2*(M+A))*b by ring]
    apply (Nat.mul_le_mul_right b (Nat.mul_le_mul_left D he)).trans
    rw [← Nat.mul_assoc D,Nat.mul_assoc (D*k)]
    exact Nat.mul_le_mul_left _ hz
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [Nat.add_mul]
  apply (Nat.add_le_add_right hr _).trans
  calc
    _ = 2*D*(M+A)*b+c*(N*(N-1)+2*D*N)*A := by ring
    _ ≤ D*k*(A*c)+c*(N*(N-1)+2*D*N)*A := Nat.add_le_add_right hv _
    _ = _ := by ring

/-- A fixed three-step window on the peak indices. -/
theorem peakThree {m k b c : ℕ} (hm : 3 ≤ m)
    (h : let N := 3*m-6
         2*b*(N*(N-1))+2*b*6*N+2*b*6 ≤ c*(N*(N-1)+2*6*N+6*k)) :
    (b = 2 → c = 3 → 9*m^2+138 ≤ 18*k+75*m) ∧
    (b = 3 → c = 4 → 18*m^2+192 ≤ 24*k+114*m) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  dsimp only at h
  rw [show 3*(3+t)-6=3+3*t by omega,show 3+3*t-1=2+3*t by omega] at h
  constructor <;> rintro rfl rfl <;> ring_nf at h ⊢ <;> omega

/-- The two endpoint weights make the root test independent of the chosen window. -/
theorem peakRootWeight {W M A b c D g : ℕ} (ha : 0 < A) (hc : c < 2*b)
    (hw : M+2*A ≤ W) (h : c*D*g*A < 2*b*D*(M+A)) :
    c*(g+1)*A < 2*b*W := by
  have hs : c*g*A < 2*b*(M+A) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    rwa [show D*(c*g*A)=c*D*g*A by ring,show D*(2*b*(M+A))=2*b*D*(M+A) by ring]
  calc
    _ = c*g*A+c*A := by ring
    _ < 2*b*(M+A)+2*b*A := Nat.add_lt_add hs (Nat.mul_lt_mul_of_pos_right hc ha)
    _ = 2*b*(M+2*A) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hw

theorem peakRoot {p q n Q W A b c g : ℕ} (hg : 0 < g) (hb : 0 < b)
    (hn : n = p*q) (hp : 3^W < p) (hq : q < Q) (ht : Q^b ≤ (3^A)^c)
    (hw : c*g*A < 2*b*W) : p^(g+2) > n^g := by
  have hq' : q^(b*g) < p^(2*b) := by
    calc
      _ < Q^(b*g) := Nat.pow_lt_pow_left hq (Nat.mul_pos hb hg).ne'
      _ ≤ ((3^A)^c)^g := by rw [pow_mul]; exact Nat.pow_le_pow_left ht _
      _ = 3^(c*g*A) := by rw [← pow_mul,← pow_mul]; congr 1;ring
      _ < 3^(2*b*W) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr hw
      _ = (3^W)^(2*b) := by rw [← pow_mul,Nat.mul_comm W]
      _ ≤ _ := Nat.pow_le_pow_left hp.le _
  rw [Nat.mul_comm b g,pow_mul,pow_mul] at hq'
  have hv : q^g < p^2 := lt_of_not_ge (fun h => hq'.not_ge (Nat.pow_le_pow_left h b))
  rw [hn,mul_pow,pow_add]
  exact Nat.mul_lt_mul_of_pos_left hv (Nat.pow_pos (Nat.zero_lt_of_lt hp))

end Googology.PFR
