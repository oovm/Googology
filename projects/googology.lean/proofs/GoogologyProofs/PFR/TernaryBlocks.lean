module
public import GoogologyProofs.PFR.PathPacking

@[expose] public section

namespace Googology.PFR

/-! ## Interior products between separated ternary weights -/

/-- Multiply by an even integer at each interior step; the last step pays
only its ternary power. B is the coefficient of the shared denominator. -/
inductive TernarySpan (Q : ℕ) (a x : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | one {i : ℕ} (h : 3^(a (i+1)) ∣ x i + Q) : TernarySpan Q a x i (i+1) 1 1
  | more {i j B R r : ℕ} (he : 2 ∣ r) (hr : 0 < r)
      (hx : x i + Q = r*x (i+1)) (ht : TernarySpan Q a x (i+1) j B R) :
      TernarySpan Q a x i j (1+r*B) (r*R)

theorem spanBounds {Q i j B R : ℕ} {a x : ℕ → ℕ} (h : TernarySpan Q a x i j B R) :
    i < j ∧ 0 < B ∧ ¬ 2 ∣ B ∧ B < 2*R ∧ R*3^(a j) ∣ x i+B*Q := by
  induction h with
  | one h => simp [h]
  | @more i j B R r he hr hx ht ih =>
    obtain ⟨h1,h2,_,h3,h4⟩ := ih
    have hv := Nat.mul_le_mul_left r (show B+1 ≤ 2*R from h3)
    rw [Nat.mul_add,Nat.mul_one,show r*(2*R) = 2*(r*R) by ring] at hv
    have hu := Nat.le_of_dvd hr he
    refine ⟨by omega,by omega,?_,by omega,?_⟩
    · intro h
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_left (he.trans (dvd_mul_right r B))).mp h)
    · rw [Nat.mul_assoc,show x i+(1+r*B)*Q = r*(x (i+1)+B*Q) by
        rw [show x i+(1+r*B)*Q=x i+Q+r*(B*Q) by ring,hx];ring]
      exact Nat.mul_dvd_mul_left _ h4

theorem spanExists {Q k : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    {i j : ℕ} (hi : i < j) (hj : j ≤ k) : ∃ B R, TernarySpan Q a x i j B R := by
  generalize hn : j-i = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have hd := h.2.2.2.2 i (by omega)
    by_cases he : j = i+1
    · subst j
      exact ⟨1,1,.one ((dvd_mul_left _ _).trans hd)⟩
    obtain ⟨B,R,hB⟩ := ih (j-(i+1)) (by omega) (i:=i+1) (by omega) rfl
    obtain ⟨r,hr⟩ := hd
    have hv : 0 < r := by
      by_contra! hu
      rw [show r = 0 by omega,Nat.mul_zero] at hr
      have := h.1;omega
    refine ⟨_,_,TernarySpan.more (r:=2*3^(a (i+1))*r) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hv) ?_ hB⟩
    rw [hr];ring

theorem spanCrossDistinct {Q k i j B C : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hi : i < j) (hj : j ≤ k) (hb : 0 < B) (hc : 0 < C) (hn : ¬ 2 ∣ B) (hm : ¬ 2 ∣ C) :
    C*x i ≠ B*x j := by
  intro he
  have hh := congrArg (fun z : ℕ => z.factorization 2) he
  have hl := (columnOrders h j hj).2 i hi
  simp only [Nat.factorization_mul hc.ne' (h.2.2.1 i (by omega)).ne',
    Nat.factorization_mul hb.ne' (h.2.2.1 j hj).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn,Nat.factorization_eq_zero_of_not_dvd hm] at hh
  omega

theorem spanReduced {Q k i j u v B C R S L A G : ℕ} {a x : ℕ → ℕ}
    (h : ColumnTrace Q k a x) (h1 : TernarySpan Q a x i j B R)
    (h2 : TernarySpan Q a x u v C S) (hi : i < u) (hu : u ≤ k)
    (hl : L ≤ a i) (hm : L ≤ a u) (ha : A ≤ a j) (hb : A ≤ a v) (hr : G ∣ R) (hs : G ∣ S) :
    G*3^(L+A) < Q*max B C := by
  obtain ⟨_,hb1,hb2,_,hd⟩ := spanBounds h1
  obtain ⟨_,hc1,hc2,_,he⟩ := spanBounds h2
  have hn := spanCrossDistinct h hi hu hb1 hc1 hb2 hc2
  have h3 := (Nat.mul_dvd_mul hr (pow_dvd_pow 3 ha)).trans hd
  have h4 := (Nat.mul_dvd_mul hs (pow_dvd_pow 3 hb)).trans he
  have hx := Nat.mul_dvd_mul_left C h3
  have hy := Nat.mul_dvd_mul_left B h4
  have h5 : G*3^A ∣ C*x i+C*B*Q := by
    rw [Nat.mul_assoc C B,← Nat.mul_add];exact (dvd_mul_left _ _).trans hx
  have h6 : G*3^A ∣ B*x u+C*B*Q := by
    rw [Nat.mul_comm C B,Nat.mul_assoc,← Nat.mul_add];exact (dvd_mul_left _ _).trans hy
  have small (r z : ℕ) (hr : r ≤ k) (hv : L ≤ a r) (hz : z ≤ max B C) :
      z*x r*3^L < Q*max B C := by
    have h7 := (Nat.mul_le_mul_left (x r) (Nat.pow_le_pow_right (by decide : 0 < 3) hv)).trans_lt
      (columnSize h r hr).1
    rw [Nat.mul_assoc,Nat.mul_comm z]
    exact Nat.mul_lt_mul_of_lt_of_le h7 hz (by omega)
  have hs := small i C (by omega) hl (le_max_right _ _)
  have ht := small u B hu hm (le_max_left _ _)
  rw [Nat.add_comm L,pow_add,← Nat.mul_assoc]
  rcases lt_or_gt_of_ne hn with hh|hh
  · have hg := Nat.dvd_sub h6 h5
    rw [Nat.add_sub_add_right] at hg
    exact (Nat.mul_le_mul_right _ ((Nat.le_of_dvd (by omega) hg).trans (Nat.sub_le _ _))).trans_lt ht
  · have hg := Nat.dvd_sub h5 h6
    rw [Nat.add_sub_add_right] at hg
    exact (Nat.mul_le_mul_right _ ((Nat.le_of_dvd (by omega) hg).trans (Nat.sub_le _ _))).trans_lt hs

theorem spanSeparation {Q k i j u v B C R S L A : ℕ} {a x : ℕ → ℕ}
    (h : ColumnTrace Q k a x) (h1 : TernarySpan Q a x i j B R)
    (h2 : TernarySpan Q a x u v C S) (hi : i < u) (hu : u ≤ k)
    (hl : L ≤ a i) (hm : L ≤ a u) (ha : A ≤ a j) (hb : A ≤ a v) :
    3^(L+A) < Q*max B C := by
  simpa using spanReduced h h1 h2 hi hu hl hm ha hb (one_dvd _) (one_dvd _)

theorem spanOriented {Q B C L A m n b c : ℕ}
    (hb : B < 2*(3^m*b)) (hc : C < 2*(3^n*c))
    (h : 2*3^m*3^(L+A) < Q*max B C) :
    3^(L+A) < Q*b ∨ 3^m*3^(L+A) < 3^n*(Q*c) := by
  rcases le_total B C with hh|hh
  · rw [max_eq_right hh] at h
    have hu := h.trans_le (Nat.mul_le_mul_left Q hc.le)
    rw [Nat.mul_assoc,show Q*(2*(3^n*c))=2*(3^n*(Q*c)) by ring] at hu
    exact Or.inr (Nat.lt_of_mul_lt_mul_left hu)
  · rw [max_eq_left hh] at h
    have hu := h.trans_le (Nat.mul_le_mul_left Q hb.le)
    rw [show Q*(2*(3^m*b))=2*3^m*(Q*b) by ring] at hu
    exact Or.inl (Nat.lt_of_mul_lt_mul_left hu)

/-- Remove a self-paying interval first; otherwise remove the largest weight. -/
theorem spanProduct {P Q D : ℕ} {s : Finset ℕ} {b w : ℕ → ℕ}
    (hw : ∀ i ∈ s, D ≤ w i) (hb : ∀ i ∈ s, 1 ≤ b i)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w i ≤ w j → P ≤ Q*b i ∨ w i*P ≤ w j*(Q*b j))
    (hs : s.Nonempty) : ∃ j ∈ s, D*Q*P^(s.card-1) ≤ w j*∏ t ∈ s, (Q*b t) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have step : ∃ j ∈ s, ∀ i ∈ s, i ≠ j → P ≤ Q*b j ∨ w i*P ≤ w j*(Q*b j) := by
      by_cases he : ∃ j ∈ s, P ≤ Q*b j
      · obtain ⟨j,hj,hp⟩ := he
        exact ⟨j,hj,fun _ _ _ => Or.inl hp⟩
      obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s w hs
      refine ⟨j,hj,fun i hi hn => Or.inr ((h i hi j hj hn (hm i hi)).resolve_left ?_)⟩
      exact fun e => he ⟨i,hi,e⟩
    obtain ⟨j,hj,ht⟩ := step
    have ht' := Finset.erase_ssubset hj
    by_cases he : (s.erase j).Nonempty
    · have hm := Finset.erase_subset j s
      obtain ⟨i,hi,hv⟩ := ih _ ht' (fun _ hh => hw _ (hm hh)) (fun _ hh => hb _ (hm hh))
        (fun _ ha _ hc => h _ (hm ha) _ (hm hc)) he
      have hn := Finset.card_erase_add_one hj
      have hh := Finset.card_pos.mpr he
      rw [show s.card-1=(s.erase j).card-1+1 by omega,pow_succ,← Nat.mul_assoc]
      have ha := Nat.mul_le_mul_right P hv
      rw [← Finset.mul_prod_erase s (fun t => Q*b t) hj]
      rcases ht i (hm hi) (Finset.mem_erase.mp hi).1 with ho|ho
      · refine ⟨i,hm hi,ha.trans ?_⟩
        rw [Nat.mul_comm (Q*b j) (∏ t ∈ s.erase j, Q*b t),← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ ho
      · refine ⟨j,hj,ha.trans ?_⟩
        rw [Nat.mul_right_comm (w i),← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ho
    · have hn := Finset.card_erase_add_one hj
      have hz := Finset.not_nonempty_iff_eq_empty.mp he
      rw [hz,Finset.card_empty] at hn
      refine ⟨j,hj,?_⟩
      rw [← hn,← Finset.mul_prod_erase s (fun t => Q*b t) hj,hz]
      simp only [Finset.prod_empty,Nat.mul_one,Nat.zero_add,Nat.sub_self,pow_zero]
      exact Nat.mul_le_mul (hw j hj) (Nat.le_mul_of_pos_right Q (hb j hj))

theorem spanLocalCost {A a b q r Q : ℕ} (ha : A ≤ a)
    (hq : 3^(a+b) ≤ q) (hr : q*r ≤ Q) : 3^A*(3^b*r) ≤ Q := by
  rw [← Nat.mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_right r ((Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right ha b)).trans hq)).trans hr

theorem spanLocalLimit {Q B C R S A : ℕ} (h : 2*3^(A+A) < Q*max B C)
    (hb : B < 2*R) (hc : C < 2*S) (hr : 3^A*R ≤ Q) (hs : 3^A*S ≤ Q) : 3^(3*A) < Q^2 := by
  have hu : 3^A*max B C ≤ 2*Q := by
    rcases le_total B C with he|he
    · rw [max_eq_right he]
      have hh := Nat.mul_le_mul_left (3^A) hc.le
      rw [Nat.mul_left_comm] at hh
      omega
    · rw [max_eq_left he]
      have hh := Nat.mul_le_mul_left (3^A) hb.le
      rw [Nat.mul_left_comm] at hh
      omega
  have hv := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (n:=A) (by decide : 0 < 3))
  rw [Nat.mul_left_comm,← pow_add,show A+(A+A)=3*A by omega,Nat.mul_left_comm (3^A) Q] at hv
  have hh := hv.trans_le (Nat.mul_le_mul_left Q hu)
  rw [Nat.mul_left_comm Q,← pow_two] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem spanShort {Q k i r : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hi : i+2 ≤ k) (hr : 2 ∣ r) (hp : 0 < r) (hx : x i+Q = r*x (i+1)) :
    TernarySpan Q a x i (i+2) (1+r) r := by
  have hd := h.2.2.2.2 (i+1) hi
  have ht := TernarySpan.one (Q:=Q) (a:=a) (x:=x) (i:=i+1) ((dvd_mul_left _ _).trans hd)
  simpa using TernarySpan.more hr hp hx ht

theorem spanShortPair {Q k i j R S A : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hi : i < j) (hj : j+2 ≤ k) (hr : 2 ∣ R) (hs : 2 ∣ S) (hp : 0 < R) (hq : 0 < S)
    (hx : x i+Q = R*x (i+1)) (hy : x j+Q = S*x (j+1)) (ha : A ≤ a i) (hb : A ≤ a (i+2))
    (hc : A ≤ a j) (hd : A ≤ a (j+2)) (hm : 3^A*R ≤ Q) (hn : 3^A*S ≤ Q) : 3^(3*A) < Q^2 := by
  have h1 := spanShort h (by omega : i+2 ≤ k) hr hp hx
  have h2 := spanShort h hj hs hq hy
  have h3 := spanReduced h h1 h2 hi (by omega) ha hc hb hd hr hs
  exact spanLocalLimit h3 (spanBounds h1).2.2.2.1 (spanBounds h2).2.2.2.1 hm hn

theorem spanPeakMiddle {Q k i j A : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hi : i < j) (hj : j < k) (ha : A ≤ a i) (hb : A ≤ a j) :
    3^(A+a (i+1)) < Q ∨ 3^(A+a (j+1)) < Q := by
  have h1 := TernarySpan.one (Q:=Q) (a:=a) (x:=x) (i:=i)
    ((dvd_mul_left _ _).trans (h.2.2.2.2 i (by omega)))
  have h2 := TernarySpan.one (Q:=Q) (a:=a) (x:=x) (i:=j)
    ((dvd_mul_left _ _).trans (h.2.2.2.2 j hj))
  have hs := spanSeparation h h1 h2 hi hj.le ha hb (min_le_left _ (a (j+1))) (min_le_right _ _)
  rw [max_self,Nat.mul_one] at hs
  rcases le_total (a (i+1)) (a (j+1)) with he|he
  · rw [min_eq_left he] at hs;exact Or.inl hs
  · rw [min_eq_right he] at hs;exact Or.inr hs

theorem spanSmallMiddle {A b Q r : ℕ} (ha : Q^3 ≤ 3^(4*A))
    (hb : 3^(A+b) < Q) (hr : 3^A*r ≤ Q) : Q*(3^b*r) ≤ 3^(A+A) := by
  have h := Nat.mul_le_mul_left Q (Nat.mul_le_mul hb.le hr)
  rw [pow_add,show Q*(3^A*3^b*(3^A*r))=3^(A+A)*(Q*(3^b*r)) by rw [pow_add];ring,
    show Q*(Q*Q)=Q^3 by ring] at h
  have hh := h.trans ha
  rw [show 4*A = (A+A)+(A+A) by omega,pow_add 3 (A+A)] at hh
  exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide))

theorem spanProductPair {Q k i j R S A : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hi : i < j) (hj : j+2 ≤ k) (hr : 2 ∣ R) (hs : 2 ∣ S) (hp : 0 < R) (hq : 0 < S)
    (hx : x i+Q = R*x (i+1)) (hy : x j+Q = S*x (j+1)) (ha : A ≤ a i) (hb : A ≤ a (i+2))
    (hc : A ≤ a j) (hd : A ≤ a (j+2)) : 3^(A+A) < Q*R ∨ 3^(A+A) < Q*S := by
  have h1 := spanShort h (by omega : i+2 ≤ k) hr hp hx
  have h2 := spanShort h hj hs hq hy
  have h3 := spanReduced h h1 h2 hi (by omega) ha hc hb hd hr hs
  have h4 := (spanBounds h1).2.2.2.1
  have h5 := (spanBounds h2).2.2.2.1
  rcases le_total (1+R) (1+S) with he | he
  · rw [max_eq_right he] at h3
    have hv := h3.trans_le (Nat.mul_le_mul_left Q h5.le)
    rw [Nat.mul_left_comm Q] at hv
    exact Or.inr (Nat.lt_of_mul_lt_mul_left hv)
  · rw [max_eq_left he] at h3
    have hv := h3.trans_le (Nat.mul_le_mul_left Q h4.le)
    rw [Nat.mul_left_comm Q] at hv
    exact Or.inl (Nat.lt_of_mul_lt_mul_left hv)

theorem spanTwoClasses {s : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → (p i ∨ p j) ∧ (¬p i ∨ ¬p j)) : s.card ≤ 2 := by
  have ha : (s.filter p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hq⟩ := Finset.mem_filter.mp hj
    rcases lt_trichotomy i j with he|he|he
    · exact False.elim (((h i hi j hj he).2.resolve_left (not_not.mpr hp)) hq)
    · exact he
    · exact False.elim (((h j hj i hi he).2.resolve_left (not_not.mpr hq)) hp)
  have hb : (s \ s.filter p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hp⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hj,hq⟩ := Finset.mem_sdiff.mp hj
    have hm : ¬p i := fun h => hp (Finset.mem_filter.mpr ⟨hi,h⟩)
    have hn : ¬p j := fun h => hq (Finset.mem_filter.mpr ⟨hj,h⟩)
    rcases lt_trichotomy i j with he|he|he
    · exact False.elim (hn ((h i hi j hj he).1.resolve_left hm))
    · exact he
    · exact False.elim (hm ((h j hj i hi he).1.resolve_left hn))
  rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hb
  omega

def SpanPeaks (Q k A : ℕ) (a x r : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, i+2 ≤ k ∧ A ≤ a i ∧ A ≤ a (i+2) ∧ 2 ∣ r i ∧ 0 < r i ∧
    x i+Q = 3^(a (i+1))*r i*x (i+1) ∧ 3^A*r i ≤ Q

theorem spanTwoPeaks {Q k A : ℕ} {a x r : ℕ → ℕ} {s : Finset ℕ}
    (h : ColumnTrace Q k a x) (hp : SpanPeaks Q k A a x r s) (ha : Q^3 ≤ 3^(4*A)) :
    s.card ≤ 2 := by
  apply spanTwoClasses (p:=fun i => 3^(A+a (i+1)) < Q)
  intro i hi j hj hij
  obtain ⟨hi',hi1,hi2,hdi,hpi,hxi,hri⟩ := hp i hi
  obtain ⟨hj',hj1,hj2,hdj,hpj,hxj,hrj⟩ := hp j hj
  refine ⟨spanPeakMiddle h hij (by omega) hi1 hj1,?_⟩
  have hv := spanProductPair h hij hj' (dvd_mul_of_dvd_right hdi _) (dvd_mul_of_dvd_right hdj _)
    (Nat.mul_pos (Nat.pow_pos (by decide)) hpi) (Nat.mul_pos (Nat.pow_pos (by decide)) hpj)
    hxi hxj hi1 hi2 hj1 hj2
  rcases hv with hv|hv
  · exact Or.inl (fun he => (not_lt.mpr (spanSmallMiddle ha he hri)) hv)
  · exact Or.inr (fun he => (not_lt.mpr (spanSmallMiddle ha he hrj)) hv)

theorem spanMixedSize {A b Q r : ℕ} (hp : 0 < r) (ha : Q^3 ≤ 3^(4*A))
    (hb : 3^(A+b) < Q) (hr : 3^A*(2*r) ≤ Q) : Q*(1+3^b*r) ≤ 3^(A+A) := by
  have h := spanSmallMiddle ha hb hr
  have ht : 0 < 3^b*r := Nat.mul_pos (Nat.pow_pos (by decide)) hp
  rw [Nat.mul_left_comm (3^b) 2] at h
  exact (Nat.mul_le_mul_left Q (by omega : 1+3^b*r ≤ 2*(3^b*r))).trans h

theorem spanMixed {Q k i j A r : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hi : i < k) (hj : j+2 ≤ k) (hne : i ≠ j) (ha : A ≤ a i) (hb : A ≤ a (i+1))
    (hc : A ≤ a j) (hd : A ≤ a (j+2)) (hr : 2 ∣ r) (hp : 0 < r)
    (hy : x j+Q = 3^(a (j+1))*r*x (j+1)) (hm : 3^A*(2*r) ≤ Q)
    (ht : Q^3 ≤ 3^(4*A)) (hl : Q ≤ 3^(A+A)) : False := by
  have h1 := TernarySpan.one (Q:=Q) (a:=a) (x:=x) (i:=i)
    ((dvd_mul_left _ _).trans (h.2.2.2.2 i hi))
  have h2 := spanShort h hj (dvd_mul_of_dvd_right hr _) (Nat.mul_pos (Nat.pow_pos (by decide)) hp) hy
  have hs : 3^(A+a (j+1)) < Q ∧ 3^(A+A) < Q*(1+3^(a (j+1))*r) := by
    have hv := hl.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hb A))
    rcases lt_or_gt_of_ne hne with he|he
    · have hu := spanSeparation h h1 h2 he (by omega) ha hc hb hd
      rw [max_eq_right (by omega : 1 ≤ 1+3^(a (j+1))*r)] at hu
      exact ⟨(spanPeakMiddle h he (by omega) ha hc).resolve_left (not_lt.mpr hv),hu⟩
    · have hu := spanSeparation h h2 h1 he hi.le hc ha hd hb
      rw [max_eq_left (by omega : 1 ≤ 1+3^(a (j+1))*r)] at hu
      exact ⟨(spanPeakMiddle h he hi hc ha).resolve_right (not_lt.mpr hv),hu⟩
  exact (not_lt.mpr (spanMixedSize hp ht hs.1 hm)) hs.2

theorem spanNoExcess {Q k A : ℕ} {a x r : ℕ → ℕ} {s : Finset ℕ}
    (h : ColumnTrace Q k a x) (hp : SpanPeaks Q k A a x r s) (ha : Q^2 ≤ 3^(3*A))
    (hlocal : ∀ i ∈ s, 3^(A+a (i+1))*r i ≤ Q) : s.card ≤ 1 := by
  have hf (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i < j) : False := by
    obtain ⟨_,hi1,hi2,hdi,hpi,hxi,_⟩ := hp i hi
    obtain ⟨hj',hj1,hj2,hdj,hpj,hxj,_⟩ := hp j hj
    have hr := hlocal i hi
    have hs := hlocal j hj
    rw [pow_add,Nat.mul_assoc] at hr hs
    exact (not_lt.mpr ha) (spanShortPair h hij hj' (dvd_mul_of_dvd_right hdi _)
      (dvd_mul_of_dvd_right hdj _) (Nat.mul_pos (Nat.pow_pos (by decide)) hpi)
      (Nat.mul_pos (Nat.pow_pos (by decide)) hpj) hxi hxj hi1 hi2 hj1 hj2 hr hs)
  apply Finset.card_le_one.mpr
  intro i hi j hj
  rcases lt_trichotomy i j with he|he|he
  · exact False.elim (hf i hi j hj he)
  · exact he
  · exact False.elim (hf j hj i hi he)

theorem spanLength {p : ℕ → ℕ} {N : ℕ}
    (hp : ∀ i < N, p i < p (i+1)) :
    3*(N+1)+p 0 ≤ p N+3+2*((Finset.range N).filter (fun i => p (i+1)=p i+1)).card+
      ((Finset.range N).filter (fun i => p (i+1)=p i+2)).card := by
  induction N with
  | zero => simp;omega
  | succ N ih =>
    have hu := ih (fun i hi => hp i (by omega))
    have hv := hp N (by omega)
    rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert]
    have hn (q : ℕ → Prop) [DecidablePred q] : N ∉ (Finset.range N).filter q := by simp
    split_ifs <;> try simp only [Finset.card_insert_of_notMem (hn _)]
    all_goals omega

theorem spanThreshold {m k d e : ℕ} (h : 3*m ≤ k+2+e) (hm : d+1+e < 3*m) : d < k+1 := by
  omega

theorem spanAnchor {Q k i j T B R : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hs : TernarySpan Q a x i j B R) (hi : 0 < i) (hk : i < k)
    (ht : T ∣ 3^(a 1)) (hu : T ∣ 3^(a j)) (ho : Nat.Coprime 2 T)
    (hx : x i < 2*T) (hb : B*x 0 < 2*T) : False := by
  obtain ⟨_,hp,hn,_,hd⟩ := spanBounds hs
  have hne := spanCrossDistinct (B:=1) (C:=B) h hi hk.le (by decide) hp (by decide) hn
  rw [Nat.one_mul] at hne
  have he : 2*T ∣ B*x 0+B*Q := by
    rw [← Nat.mul_add]
    apply dvd_mul_of_dvd_right
    exact (Nat.mul_dvd_mul (dvd_mul_right _ _) ht).trans (h.2.2.2.2 0 (by omega))
  have hv : T ∣ x i+B*Q := (hu.trans (dvd_mul_left _ _)).trans hd
  have hq : 2 ∣ Q := (dvd_mul_right _ _).trans h.2.2.2.1
  have hi2 : 2 ∣ x i := (Nat.dvd_add_left hq).mp
    ((dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans (h.2.2.2.2 i hk))
  have hh := ho.mul_dvd_of_dvd_of_dvd (dvd_add hi2 (dvd_mul_of_dvd_right hq B)) hv
  rcases lt_or_gt_of_ne hne with hl|hl
  · have ha := Nat.dvd_sub hh he
    rw [Nat.add_sub_add_right] at ha
    have := Nat.le_of_dvd (by omega) ha;omega
  · have ha := Nat.dvd_sub he hh
    rw [Nat.add_sub_add_right] at ha
    have := Nat.le_of_dvd (by omega) ha;omega

theorem spanAnchorSize {T Q R q X : ℕ} (ht : 9 ≤ T) (hq : 2*T ≤ q+2)
    (hx : q*X = 2*Q) (hm : 2*Q ≤ T^2) (hr : Q*R ≤ T^2) : (1+R)*X < 2*T := by
  have hh := Nat.mul_le_mul_right ((1+R)*X) hq
  rw [Nat.add_mul q,show q*((1+R)*X)=2*Q+2*(Q*R) by rw [show q*((1+R)*X)=(q*X)*(1+R) by ring,hx];ring] at hh
  have hv := Nat.mul_le_mul_right T ht
  rw [pow_two] at hm hr
  by_contra! hn
  have hu := Nat.mul_le_mul_left (2*T-2) hn
  rw [Nat.sub_mul,Nat.sub_mul] at hu
  rw [show 2*T*(2*T)=4*(T*T) by ring] at hu
  omega

theorem spanLengthOffset {m k d i e : ℕ} (hl : 3*m+i ≤ k+3+e) (hi : 1 ≤ i)
    (hp : i = 1 → e = 0) (he : e ≤ 2) (hm : d+2 < 3*m) : d < k+1 := by
  by_cases h : i=1
  · have := hp h; omega
  omega

theorem spanLengthQuiet {m k d i e : ℕ} (hl : 3*m+i ≤ k+3+e) (hi : 1 ≤ i)
    (hp : i = 1 → e = 0) (he : e ≤ 1) (hm : d+1 < 3*m) : d < k+1 := by
  by_cases h : i=1
  · have := hp h;omega
  omega

theorem spanAnchorMiddle {Q k i T b : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hi : 0 < i) (hk : i < k) (hb : b = a (i+1)) (ht : T ∣ 3^(a 1))
    (ho : Nat.Coprime 2 (min T (3^b))) (hm : min T (3^b) ∣ T)
    (hn : min T (3^b) ∣ 3^b) (hs : T*x i < Q) (hx : T*x 0 < 2*Q)
    (hq : Q ≤ T^2) : T*3^b < Q := by
  have h1 := TernarySpan.one (Q:=Q) (a:=a) (x:=x) (i:=i)
    ((dvd_mul_left _ _).trans (h.2.2.2.2 i hk))
  by_contra! he
  have h2 : Q ≤ T*min T (3^b) := by
    rcases le_total T (3^b) with h'|h'
    · rw [min_eq_left h',← pow_two];exact hq
    · rw [min_eq_right h'];exact he
  have hi' : x i < 2*min T (3^b) := by
    have hv := Nat.lt_of_mul_lt_mul_left (hs.trans_le h2)
    omega
  have hx' : 1*x 0 < 2*min T (3^b) := by
    have hv := hx.trans_le (Nat.mul_le_mul_left 2 h2)
    rw [Nat.mul_left_comm 2 T] at hv
    simpa using Nat.lt_of_mul_lt_mul_left hv
  exact spanAnchor h h1 hi hk (hm.trans ht) (hn.trans (by rw [hb])) ho hi' hx'

end Googology.PFR
