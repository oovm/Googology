module
public import GoogologyProofs.PFR.PathPacking

@[expose] public section

namespace Googology.PFR

/-! ## Common ternary columns for different prime paths -/

/-- The first divergent choice is r on the left and a smaller prime on the right.
The common part is c; the factors after the split do not contain r. -/
def ForkPair (r g h p q : ℕ) : Prop :=
  r.Prime ∧ 3 < r ∧ 0 < p ∧ p ≤ r ∧ 0 < q ∧ q < r ∧
  ∃ c a b : ℕ, 0 < c ∧ 0 < a ∧ 0 < b ∧ ¬r ∣ a ∧ ¬r ∣ b ∧
    g = c*a ∧ h = c*(r*b)

theorem forkNumbers {r g h p q : ℕ} (hf : ForkPair r g h p q) :
    g ≠ h ∧ g.factorization r + 1 = h.factorization r := by
  obtain ⟨hr,_,_,_,_,_,c,a,b,hc,ha,hb,hra,hrb,rfl,rfl⟩ := hf
  have hn : c*a ≠ c*(r*b) := fun e => hra ⟨b,Nat.mul_left_cancel hc e⟩
  refine ⟨hn,?_⟩
  rw [Nat.factorization_mul hc.ne' ha.ne',Nat.factorization_mul hc.ne' (Nat.mul_pos hr.pos hb).ne',
    Nat.factorization_mul hr.ne_zero hb.ne', Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hra,Nat.factorization_eq_zero_of_not_dvd hrb,
    hr.factorization_self]
  omega

theorem forkIdentity {N Q g h p q x : ℕ} (hQ : 0 < Q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*Q = h*(q*Q+x)) :
    N*h+g*h*q = N*g+g*h*p := by
  apply Nat.mul_right_cancel hQ
  calc
    _ = h*(N*Q)+g*h*q*Q := by ring
    _ = h*(g*(p*Q+x))+g*h*q*Q := by rw [hg]
    _ = g*(h*(q*Q+x))+g*h*p*Q := by ring
    _ = g*(N*Q)+g*h*p*Q := by rw [← hh]
    _ = _ := by ring

theorem forkSameEnd {r N Q g h p x y : ℕ} (hf : ForkPair r g h p p) (hQ : 0 < Q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*Q = h*(p*Q+y)) : x ≠ y := by
  intro he
  subst y
  have hp := Nat.mul_pos hf.2.2.1 hQ
  exact (forkNumbers hf).1 (Nat.mul_right_cancel (by omega : 0 < p*Q+x) (hg.symm.trans hh))

theorem forkDifference {r N Q g h p q x : ℕ} (hf : ForkPair r g h p q) (hQ : 0 < Q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*Q = h*(q*Q+x)) :
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ¬ r ∣ b ∧ ¬ r ∣ d ∧ N*b = h*d := by
  have hn := (forkNumbers hf).1
  have he := forkIdentity hQ hg hh
  have hpq : p ≠ q := by
    intro e;subst q;exact forkSameEnd hf hQ hg hh rfl
  obtain ⟨hr,_,hp,hl,hq,hm,c,a,b,hc,ha,hb,hra,hrb,rfl,rfl⟩ := hf
  have hbg := Nat.mul_pos hc ha
  have hbh := Nat.mul_pos hc (Nat.mul_pos hr.pos hb)
  have hv := Nat.mul_pos hbh ha
  have hn' : 0 < N := by
    have := Nat.mul_pos hbg (Nat.add_pos_left (Nat.mul_pos hp hQ) x)
    rw [← hg] at this
    exact Nat.pos_of_mul_pos_right this
  let h := c*(r*b)
  have hz : N*(r*b)+h*a*q = N*a+h*a*p := by
    apply Nat.mul_left_cancel hc
    calc
      _ = N*(c*(r*b))+c*a*(c*(r*b))*q := by unfold h;ring
      _ = N*(c*a)+c*a*(c*(r*b))*p := he
      _ = _ := by unfold h;ring
  have hnr : r ∣ r*b := dvd_mul_right _ _
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · have hw := Nat.mul_lt_mul_of_pos_left hlt hv
    change h*a*p < h*a*q at hw
    have he' : r*b < a := Nat.lt_of_mul_lt_mul_left (by omega : N*(r*b) < N*a)
    refine ⟨a-r*b,a*(q-p),by omega,Nat.mul_pos ha (by omega),?_,?_,?_⟩
    · intro hd;exact hra ((Nat.dvd_sub_iff_left he'.le hnr).mp hd)
    · intro hd;exact (not_le.mpr (by omega : q-p < r))
        (Nat.le_of_dvd (by omega) ((hr.dvd_mul.mp hd).resolve_left hra))
    · change _ = h*_
      rw [← Nat.mul_assoc, Nat.mul_sub,Nat.mul_sub];omega
  · have hw := Nat.mul_lt_mul_of_pos_left hlt hv
    change h*a*q < h*a*p at hw
    have he' : a < r*b := Nat.lt_of_mul_lt_mul_left (by omega : N*a < N*(r*b))
    refine ⟨r*b-a,a*(p-q),by omega,Nat.mul_pos ha (by omega),?_,?_,?_⟩
    · intro hd;exact hra ((Nat.dvd_sub_iff_right he'.le hnr).mp hd)
    · intro hd;exact (not_le.mpr (by omega : p-q < r))
        (Nat.le_of_dvd (by omega) ((hr.dvd_mul.mp hd).resolve_left hra))
    · change _ = h*_
      rw [← Nat.mul_assoc, Nat.mul_sub,Nat.mul_sub];omega

theorem forkLoss {r N Q g h p q x : ℕ} (hf : ForkPair r g h p q) (hQ : 0 < Q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*Q = h*(q*Q+x)) :
    g.factorization r + 1 = N.factorization r ∧ h.factorization r = N.factorization r := by
  obtain ⟨b,d,hb,hd,hnb,hnd,he⟩ := forkDifference hf hQ hg hh
  have hn := (forkNumbers hf).2
  obtain ⟨hr,_,_,_,_,_,c,a,m,hc,_,hm,_,_,_,hm'⟩ := hf
  have hh0 : 0 < h := hm' ▸ Nat.mul_pos hc (Nat.mul_pos hr.pos hm)
  have hN : 0 < N := Nat.pos_of_mul_pos_right (he.symm ▸ Nat.mul_pos hh0 hd : 0 < N*b)
  have h1 := congrArg (fun k : ℕ => k.factorization r) he
  rw [Nat.factorization_mul hN.ne' hb.ne',Nat.factorization_mul hh0.ne' hd.ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnb,
    Nat.factorization_eq_zero_of_not_dvd hnd] at h1
  omega

theorem forkMember {r N Q g h p q x u : ℕ} (hf : ForkPair r g h p q) (hQ : 0 < Q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*Q = h*(q*Q+x)) (hn : N = 3^u*(2*u+6)) :
    r ∣ u+3 ∧ g.factorization r < N.factorization r ∧ h.factorization r = N.factorization r := by
  obtain ⟨ha,hb⟩ := forkLoss hf hQ hg hh
  have hd : r ∣ N := by
    by_contra hc
    rw [Nat.factorization_eq_zero_of_not_dvd hc] at ha
    omega
  have hr := hf.1
  have hl := hf.2.1
  refine ⟨?_,by omega,hb⟩
  rw [hn,show 2*u+6 = 2*(u+3) by omega] at hd
  rcases hr.dvd_mul.mp hd with hv | hv
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hr.dvd_of_dvd_pow hv);omega
  rcases hr.dvd_mul.mp hv with hv | hv
  · have := Nat.le_of_dvd (by decide : 0 < 2) hv;omega
  exact hv

theorem forkRetained {r N Q g h p q x y : ℕ} (hf : ForkPair r g h p q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*Q = h*(q*Q+y)) : r ∣ p*Q+x := by
  obtain ⟨hr,_,_,_,_,_,c,a,b,hc,_,_,hra,_,rfl,rfl⟩ := hf
  have he := hg.symm.trans hh
  rw [Nat.mul_assoc c,Nat.mul_assoc c] at he
  have ha := Nat.mul_left_cancel hc he
  apply (hr.coprime_iff_not_dvd.mpr hra).dvd_of_dvd_mul_left
  rw [ha]
  exact (dvd_mul_right r b).trans (dvd_mul_right _ _)

theorem forkAtEnd {p Q x l a : ℕ} (hp : 2*3^a < p) (hx : 0 < x)
    (hs : x*3^l < Q) (hd : p ∣ p*Q+x) : 2*3^(l+a) < Q := by
  have he := Nat.le_of_dvd hx ((Nat.dvd_add_right (dvd_mul_right p Q)).mp hd)
  have ht := (Nat.mul_le_mul_right (3^l) (hp.le.trans he)).trans_lt hs
  rw [show 2*3^a*3^l = 2*3^(l+a) by rw [pow_add];ring] at ht
  exact ht

theorem forkBelow {r p Q x l a : ℕ} (hr : r.Prime) (hl : 3 < r) (hp : 0 < p)
    (hx : 0 < x) (hs : x*3^l < Q) (hd : r ∣ p*Q+x) (ha : 3^a ∣ p*Q+x)
    (hparent : 2*3^l*p < r) : 3^(l+a) < Q := by
  have hc : r.Coprime (3^a) := hr.coprime_iff_not_dvd.mpr (by
    intro h;have := Nat.le_of_dvd (by decide : 0 < 3) (hr.dvd_of_dvd_pow h);omega)
  have hb := Nat.le_of_dvd (by omega : 0 < p*Q+x) (hc.mul_dvd_of_dvd_of_dvd hd ha)
  have h1 := Nat.le_mul_of_pos_right x (Nat.pow_pos (n:=l) (by decide : 0 < 3))
  have h2 := Nat.le_mul_of_pos_left Q hp
  have h3 := (Nat.mul_le_mul_right (3^a) hparent.le).trans hb
  rw [show 2*3^l*p*3^a = 2*(p*3^(l+a)) by rw [pow_add];ring] at h3
  exact Nat.lt_of_mul_lt_mul_left (by omega : p*3^(l+a) < p*Q)

/-- A competing path taking a smaller prime forces a strict common-denominator bound. -/
theorem forkExcluded {r N Q g h p q x y l a : ℕ} (hf : ForkPair r g h p q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*Q = h*(q*Q+y)) (hx : 0 < x)
    (hs : x*3^l < Q) (ha : 3^a ∣ p*Q+x) (hp : 2*3^a < p)
    (hd : r = p ∨ 2*3^l*p < r) : 3^(l+a) < Q := by
  have hv := forkRetained hf hg hh
  rcases hd with he | he
  · subst r
    have := forkAtEnd hp hx hs hv
    omega
  exact forkBelow hf.1 hf.2.1 hf.2.2.1 hx hs hv ha he

theorem forkExcludedLog {r N Q g h p q x y l a H : ℕ} (hf : ForkPair r g h p q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*Q = h*(q*Q+y)) (hx : 0 < x)
    (hs : x*3^l < Q) (ha : 3^a ∣ p*Q+x) (hp : 2*3^a < p)
    (hd : r = p ∨ 2*3^l*p < r) (hQ : Q < 3^(H+1)) : l+a ≤ H := by
  have h := forkExcluded hf hg hh hx hs ha hp hd
  by_contra! hn
  exact (not_lt.mpr (Nat.pow_le_pow_right (by decide : 0 < 3) hn)) (h.trans hQ)

/-- Different rows using one column must have equal scaled readings. -/
theorem forkColumn {Q H c x y l m a b : ℕ} (hQ : Q < 3^(H+1))
    (hx : x*3^l < Q) (hy : y*3^m < Q) (ha : 3^a ∣ x+Q) (hb : 3^b ∣ y+Q)
    (hl : H ≤ c+l) (hm : H ≤ c+m) (h1 : c < a) (h2 : c < b) (hc : c < H) :
    x = y := by
  by_contra h
  exact columnConflict hQ h hx hy hl hm ((pow_dvd_pow 3 h1).trans ha)
    ((pow_dvd_pow 3 h2).trans hb) hc.le

theorem forkRowSize {l a H : ℕ} (hl : l ≤ H) (ha : a ≤ H) :
    l+a-H ≤ ∑ c ∈ Finset.range H, (if c < a ∧ H ≤ c+l then 1 else 0) := by
  let u := (Finset.range H).filter (fun c => c < a ∧ H ≤ c+l)
  have hs : Finset.range a ⊆ Finset.range (H-l) ∪ u := by
    intro c hc
    have h := Finset.mem_range.mp hc
    by_cases ht : c < H-l
    · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr ht))
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (h.trans_le ha),h,by omega⟩))
  have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_range,Finset.card_range] at hh
  rw [Finset.sum_boole,Nat.cast_id]
  change _ ≤ u.card
  omega

theorem forkCount {H Q M : ℕ} {s : Finset ℕ} {l a x : ℕ → ℕ}
    (hq : Q < 3^(H+1)) (hx : ∀ i ∈ s, x i*3^(l i) < Q)
    (hd : ∀ i ∈ s, 3^(a i) ∣ x i+Q) (ha : ∀ i ∈ s, a i ≤ H)
    (hlow : ∀ i ∈ s, l i ≤ H)
    (hcap : ∀ t : Finset ℕ, t ⊆ s → (∀ i ∈ t, H < l i+a i) →
      (∀ i ∈ t, ∀ j ∈ t, x i = x j) → t.card ≤ M) :
    (∑ i ∈ s, (l i + a i - H)) ≤ H*M := by
  let f (i c : ℕ) : ℕ := if c < a i ∧ H ≤ c+l i then 1 else 0
  have hrow (i : ℕ) (hi : i ∈ s) : l i + a i - H ≤ ∑ c ∈ Finset.range H, f i c := by
    exact forkRowSize (hlow i hi) (ha i hi)
  have hcol (c : ℕ) (hc : c ∈ Finset.range H) : (∑ i ∈ s, f i c) ≤ M := by
    unfold f
    rw [Finset.sum_boole,Nat.cast_id]
    apply hcap _ (Finset.filter_subset _ _)
    · intro i hi
      obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hi
      omega
    intro i hi j hj
    obtain ⟨hi,h1,h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,h3,h4⟩ := Finset.mem_filter.mp hj
    exact forkColumn hq (hx i hi) (hx j hj) (hd i hi) (hd j hj) h2 h4 h1 h3
      (Finset.mem_range.mp hc)
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum hcol

/-- A witness for the larger side of a first divergence, with its terminal geometry. -/
def ForkSide (g h p q l : ℕ) : Prop :=
  ∃ r : ℕ, ForkPair r g h p q ∧ (r = p ∨ 2*3^l*p < r)

theorem sharedForkBudget {N Q H : ℕ} {s : Finset ℕ} {g p x l a : ℕ → ℕ}
    (hq : Q < 3^(H+1)) (hs : ∀ i ∈ s, N*Q = g i*(p i*Q+x i))
    (hx : ∀ i ∈ s, 0 < x i ∧ x i*3^(l i) < Q)
    (hd : ∀ i ∈ s, 3^(a i) ∣ x i+Q ∧ 3^(a i) ∣ p i*Q+x i)
    (hp : ∀ i ∈ s, 2*3^(a i) < p i)
    (ha : ∀ i ∈ s, a i ≤ H) (hl : ∀ i ∈ s, l i ≤ H)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i = x j →
      ForkSide (g i) (g j) (p i) (p j) (l i) ∨ ForkSide (g j) (g i) (p j) (p i) (l j)) :
    (∑ i ∈ s, (l i + a i - H)) ≤ H := by
  have hv (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s)
      (h : ForkSide (g i) (g j) (p i) (p j) (l i)) : l i+a i ≤ H := by
    obtain ⟨r,hr,hb⟩ := h
    exact forkExcludedLog hr (hs i hi) (hs j hj) (hx i hi).1 (hx i hi).2 (hd i hi).2 (hp i hi) hb hq
  refine (forkCount (M:=1) hq (fun i hi => (hx i hi).2) (fun i hi => (hd i hi).1)
    ha hl ?_).trans (by simp)
  intro t ht hb he
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hn
  rcases hf i (ht hi) j (ht hj) hn (he i hi j hj) with h | h
  · exact (hb i hi).not_ge (hv i (ht hi) j (ht hj) h)
  · exact (hb j hj).not_ge (hv j (ht hj) i (ht hi) h)

theorem activePathOrder {N r g p Q l a x : ℕ} (hr : r.Prime) (hl : 3 < r)
    (hn : 0 < N) (hg : 0 < g) (he : N*Q = g*(p*Q+x)) (hx : 0 < x)
    (hs : x*3^l < Q) (ha : 3^a ∣ p*Q+x) (hp : 2*3^a < p)
    (hd : r = p ∨ 2*3^l*p < r) (hc : Q ≤ 3^(l+a)) :
    g.factorization r = N.factorization r + Q.factorization r := by
  have hv : ¬ r ∣ p*Q+x := by
    intro h
    rcases hd with he' | he'
    · subst r;have := forkAtEnd hp hx hs h;omega
    exact (not_lt.mpr hc) (forkBelow hr hl (by omega) hx hs h ha he')
  have h1 := congrArg (fun k : ℕ => k.factorization r) he
  rw [Nat.factorization_mul hn.ne' (by omega : Q ≠ 0),
    Nat.factorization_mul hg.ne' (by omega : p*Q+x ≠ 0),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hv,Nat.add_zero] at h1
  exact h1.symm

theorem privateForkDivides {r N Q D g h p q x y l a : ℕ} (hf : ForkPair r g h p q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*D = h*(q*D+y)) (hx : 0 < x)
    (hs : x*3^l < Q) (ha : 3^a ∣ p*Q+x) (hp : 2*3^a < p)
    (hd : r = p ∨ 2*3^l*p < r) (hc : Q ≤ 3^(l+a)) : r ∣ D := by
  have hv : ¬ r ∣ p*Q+x := by
    intro h
    rcases hd with he | he
    · subst r;have := forkAtEnd hp hx hs h;omega
    exact (not_lt.mpr hc) (forkBelow hf.1 hf.2.1 hf.2.2.1 hx hs h ha he)
  have he : N*(Q*D) = g*(p*(Q*D)+x*D) := by
    rw [← Nat.mul_assoc,hg];ring
  have he' : N*(Q*D) = h*(q*(Q*D)+y*Q) := by
    rw [Nat.mul_comm Q D,← Nat.mul_assoc,hh];ring
  have hv' := forkRetained hf he he'
  rw [show p*(Q*D)+x*D = (p*Q+x)*D by ring] at hv'
  exact (hf.1.dvd_mul.mp hv').resolve_left hv

theorem privateForkStops {r N Q D g h p q x y l a m b : ℕ} (hf : ForkPair r g h p q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*D = h*(q*D+y)) (hx : 0 < x)
    (hs : x*3^l < Q) (ha : 3^a ∣ p*Q+x) (hp : 2*3^a < p)
    (hd : r = p ∨ 2*3^l*p < r) (hc : Q ≤ 3^(l+a))
    (hD : 0 < D) (hb : 2*3^b < q) (ht : D ≤ 3^(m+b)) : r < 2*3^m*q := by
  have hv := Nat.le_of_dvd hD (privateForkDivides hf hg hh hx hs ha hp hd hc)
  have hu := Nat.mul_le_mul_left (2*3^m) hb.le
  rw [show 2*3^m*(2*3^b) = 4*3^(m+b) by rw [pow_add];ring] at hu
  omega

/-- If the smaller path stops at the split, its reading is too small. -/
theorem smallSibling {r q y D m b : ℕ} (hy : 0 < y) (hr : q < r)
    (hb : 2*3^b < q) (hs : y*(3^m*r) < D) : 3^(m+b) < D := by
  have hh := Nat.mul_le_mul_left (3^m) (by omega : 3^b ≤ r)
  rw [pow_add]
  exact (hh.trans (Nat.le_mul_of_pos_left _ hy)).trans_lt hs

theorem privateForkChain {r N Q D g h p q x y l a m b : ℕ} (hf : ForkPair r g h p q)
    (hg : N*Q = g*(p*Q+x)) (hh : N*D = h*(q*D+y)) (hx : 0 < x)
    (hs : x*3^l < Q) (ha : 3^a ∣ p*Q+x) (hp : 2*3^a < p)
    (hd : r = p ∨ 2*3^l*p < r) (hy : 0 < y) (hD : 0 < D) (hb : 2*3^b < q)
    (hr : y*(3^m*r) < D ∨ 2*3^m*q < r) : 3^(l+a) < Q ∨ 3^(m+b) < D := by
  by_contra! h
  rcases hr with hr | hr
  · exact (not_lt.mpr h.2) (smallSibling hy hf.2.2.2.2.2.1 hb hr)
  exact lt_asymm hr (privateForkStops hf hg hh hx hs ha hp hd h.1 hD hb h.2)

/-- The chosen prime has one more copy before the step than at the terminal cofactor. -/
theorem activeChoice {N r g p Q l a x z : ℕ} (hr : r.Prime) (hl : 3 < r)
    (hn : 0 < N) (hg : 0 < g) (he : N*Q = g*(p*Q+x)) (hx : 0 < x)
    (hs : x*3^l < Q) (ha : 3^a ∣ p*Q+x) (hp : 2*3^a < p)
    (hd : r = p ∨ 2*3^l*p < r) (hc : Q ≤ 3^(l+a))
    (hz : z.factorization r = g.factorization r + 1) :
    N.factorization r < z.factorization r := by
  have := activePathOrder hr hl hn hg he hx hs ha hp hd hc
  omega

theorem activeLargest {N r g p Q l a x z : ℕ} (hn : 0 < N)
    (hg : 0 < g) (he : N*Q = g*(p*Q+x)) (hx : 0 < x) (hq : 0 < Q)
    (hp : 2*3^a < p) (hc : Q ≤ 3^(l+a)) (hz : z.factorization r ≤ g.factorization r)
    (hgeom : x*(3^l*r) < Q ∧ p < r ∨ 2*3^l*p < r) :
    z.factorization r ≤ N.factorization r := by
  rcases hgeom with ⟨h1,h2⟩ | hr'
  · exact (not_lt.mpr hc (smallSibling hx h2 hp h1)).elim
  have hd : ¬ r ∣ Q := by
    intro hv
    have h1 := Nat.le_of_dvd hq hv
    have h2 := Nat.mul_le_mul_left (2*3^l) hp.le
    rw [show 2*3^l*(2*3^a) = 4*3^(l+a) by rw [pow_add];ring] at h2
    omega
  have h1 := congrArg (fun k : ℕ => k.factorization r) he
  rw [Nat.factorization_mul hn.ne' hq.ne',Nat.factorization_mul hg.ne' (by omega : p*Q+x ≠ 0),
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd] at h1
  omega

theorem activeRootSize {P p Q l a n : ℕ} (hp : 2*3^a < p)
    (hd : 2*3^l*p < P) (hc : Q ≤ 3^(l+a)) (hn : n ≤ P*(6*Q)) :
    2*n < 3*(P*P) := by
  have h1 := Nat.mul_le_mul_left (2*3^l) hp.le
  rw [show 2*3^l*(2*3^a) = 4*3^(l+a) by rw [pow_add];ring] at h1
  have h2 : 4*Q < P := by omega
  have h3 := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < P)
  rw [show P*(4*Q) = 4*(P*Q) by ring] at h3
  rw [show P*(6*Q) = 6*(P*Q) by ring] at hn
  omega

theorem noExcessBudget {k H : ℕ} {a : ℕ → ℕ} (hz : a 0 = 0)
    (he : ∀ i < k, a i + a (i+1) ≤ H) :
    2*(∑ i ∈ Finset.range k, a (i+1)) ≤ k*H+a k := by
  have h1 := Finset.sum_le_sum (s:=Finset.range k) (fun i hi => he i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul] at h1
  have h2 := columnSumShift a k
  rw [hz] at h2
  omega

theorem nestedColumnConflict {H c Q x y l m a b z : ℕ}
    (hz : Q*z < 3^(H+1)) (hp : 0 < z) (hne : x*z ≠ y)
    (hx : x*3^l < Q) (hy : y*3^m < Q*z) (ha : 3^a ∣ x+Q) (hb : 3^b ∣ y+Q*z)
    (hl : H ≤ c+l) (hm : H ≤ c+m) (h1 : c < a) (h2 : c < b) (hc : c < H) : False := by
  have h3 := Nat.mul_lt_mul_of_pos_right hx hp
  rw [Nat.mul_right_comm] at h3
  have h4 : 3^a ∣ x*z+Q*z := by rw [← Nat.add_mul];exact dvd_mul_of_dvd_left ha _
  exact hne (forkColumn hz h3 hy h4 hb hl hm h1 h2 hc)

/-- No common multiple of the denominators of unrelated rows is required. -/
theorem privateForkBudget {H : ℕ} {s : Finset ℕ} {l a x Q : ℕ → ℕ}
    (hq : ∀ i ∈ s, Q i < 3^(H+1)) (hx : ∀ i ∈ s, x i*3^(l i) < Q i)
    (hd : ∀ i ∈ s, 3^(a i) ∣ x i+Q i) (ha : ∀ i ∈ s, a i ≤ H)
    (hlow : ∀ i ∈ s, l i ≤ H)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Q i ≤ 3^(l i+a i) → Q j ≤ 3^(l j+a j) →
      (∃ z : ℕ, 0 < z ∧ Q j = Q i*z ∧ x i*z ≠ x j) ∨
      (∃ z : ℕ, 0 < z ∧ Q i = Q j*z ∧ x j*z ≠ x i)) :
    (∑ i ∈ s, (l i + a i - H)) ≤ H := by
  let f (i c : ℕ) : ℕ := if c < a i ∧ H ≤ c+l i then 1 else 0
  have hrow (i : ℕ) (hi : i ∈ s) : l i + a i - H ≤ ∑ c ∈ Finset.range H, f i c := by
    exact forkRowSize (hlow i hi) (ha i hi)
  have hcol (c : ℕ) (hc : c ∈ Finset.range H) : (∑ i ∈ s, f i c) ≤ 1 := by
    unfold f
    rw [Finset.sum_boole,Nat.cast_id]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,h1,h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,h3,h4⟩ := Finset.mem_filter.mp hj
    by_contra hn
    have hi' := (hq i hi).le.trans (Nat.pow_le_pow_right (by decide) (by omega : H+1 ≤ l i+a i))
    have hj' := (hq j hj).le.trans (Nat.pow_le_pow_right (by decide) (by omega : H+1 ≤ l j+a j))
    have hc' := Finset.mem_range.mp hc
    rcases hpair i hi j hj hn hi' hj' with ⟨z,hp,he,hn⟩ | ⟨z,hp,he,hn⟩
    · have hz := hq j hj
      have hy := hx j hj
      have hb := hd j hj
      rw [he] at hz hy hb
      exact nestedColumnConflict hz hp hn (hx i hi) hy (hd i hi) hb h2 h4 h1 h3 hc'
    · have hz := hq i hi
      have hy := hx i hi
      have hb := hd i hi
      rw [he] at hz hy hb
      exact nestedColumnConflict hz hp hn (hx j hj) hy (hd j hj) hb h4 h2 h3 h1 hc'
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum hcol

theorem nestedDenominator {N g h p q d D x y : ℕ} (hgd : g ∣ h) (hg : 0 < g)
    (he : N*d = g*(p*d+x)) (ht : N*D = h*(q*D+y)) (hc : d.Coprime x) : d ∣ D := by
  have hd : g ∣ N*D := by rw [ht];exact hgd.trans (dvd_mul_right _ _)
  obtain ⟨c,hh⟩ := hd
  have hv : g*((p*d+x)*D) = g*(d*c) := by
    calc
      _ = N*d*D := by rw [← Nat.mul_assoc,← he]
      _ = d*(N*D) := by ring
      _ = _ := by rw [hh];ring
  have hk := Nat.mul_left_cancel hg hv
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.add_mul] at hk
  have hm : d ∣ p*d*D := (dvd_mul_left d p).trans (dvd_mul_right _ _)
  exact (Nat.dvd_add_right hm).mp ⟨c,hk⟩

end Googology.PFR
