module
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Googology.PFR

/-! ## Disjoint columns for the excess of consecutive ternary orders -/

set_option maxRecDepth 4096

/-- The terminal entry x k is a positive integer too; the last multiplier can be one. -/
def ColumnTrace (Q k : ℕ) (a x : ℕ → ℕ) : Prop :=
  0 < Q ∧ a 0 = 0 ∧ (∀ i ≤ k, 0 < x i) ∧ 2*x 0 ∣ Q ∧
  ∀ i < k, 2*x (i+1)*3^(a (i+1)) ∣ x i+Q

theorem columnDrop {Q x y : ℕ} (hx : 0 < x) (hq : 0 < Q)
    (hl : x.factorization 2 < Q.factorization 2) (hd : 2*y ∣ x+Q) :
    y.factorization 2 < x.factorization 2 := by
  by_contra! h
  have hq' : 2^(x.factorization 2+1) ∣ Q :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hq.ne').mpr hl
  have hy : 2^(x.factorization 2+1) ∣ 2*y := by
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_of_le_of_pow_dvd h (Nat.ordProj_dvd y 2))
  have hh := (Nat.dvd_add_left hq').mp (hy.trans hd)
  have := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp hh
  omega

theorem columnOrders {Q k : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x) :
    ∀ j ≤ k, (x j).factorization 2 < Q.factorization 2 ∧
      ∀ i < j, (x j).factorization 2 < (x i).factorization 2 := by
  obtain ⟨hq,_,hx,h0,hs⟩ := h
  have hv (j : ℕ) (hj : j ≤ k) : (x j).factorization 2 < Q.factorization 2 ∧
      ∀ i < j, (x j).factorization 2 < (x i).factorization 2 := by
    induction j with
    | zero =>
      have hd : 2^((x 0).factorization 2+1) ∣ 2*x 0 := by
        rw [pow_succ,Nat.mul_comm]
        exact Nat.mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd _ _)
      exact ⟨(Nat.prime_two.pow_dvd_iff_le_factorization hq.ne').mp (hd.trans h0),fun _ h => by omega⟩
    | succ j ih =>
      obtain ⟨hh,hi⟩ := ih (by omega)
      have hd := (dvd_mul_right (2*x (j+1)) (3^(a (j+1)))).trans (hs j hj)
      have hl := columnDrop (hx j (by omega)) hq hh hd
      refine ⟨hl.trans hh,?_⟩
      intro i he
      by_cases h1 : i = j
      · subst i;exact hl
      exact hl.trans (hi i (by omega))
  exact hv

theorem columnDistinct {Q k : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x) :
    ∀ i ≤ k, ∀ j ≤ k, i ≠ j → x i ≠ x j := by
  have hv := columnOrders h
  intro i hi j hj hn he
  rcases lt_or_gt_of_ne hn with hl | hl
  · have hh := (hv j hj).2 i hl
    rw [he] at hh;exact lt_irrefl _ hh
  · have hh := (hv i hi).2 j hl
    rw [he] at hh;exact lt_irrefl _ hh

theorem columnSize {Q k : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x) :
    ∀ i ≤ k, x i*3^(a i) < Q ∧ a i ≤ Nat.log 3 Q := by
  obtain ⟨hq,ha,hx,h0,hs⟩ := h
  have hb (i : ℕ) (hi : i ≤ k) : x i*3^(a i) < Q := by
    induction i with
    | zero =>
      have hv := Nat.le_of_dvd hq h0
      have hh := hx 0 (by omega)
      rw [ha,pow_zero,Nat.mul_one];omega
    | succ i ih =>
      have h1 := ih (by omega)
      have h2 := Nat.le_mul_of_pos_right (x i) (Nat.pow_pos (n:=a i) (by decide : 0 < 3))
      have h3 := Nat.le_of_dvd (by omega : 0 < x i+Q) (hs i hi)
      rw [Nat.mul_assoc] at h3
      omega
  intro i hi
  have h1 := hb i hi
  exact ⟨h1,Nat.le_log_of_pow_le (by decide)
    ((Nat.le_mul_of_pos_left _ (hx i hi)).trans h1.le)⟩

theorem columnConflict {Q H r x y l m : ℕ} (hQ : Q < 3^(H+1)) (hne : x ≠ y)
    (hx : x*3^l < Q) (hy : y*3^m < Q) (hl : H ≤ r+l) (hm : H ≤ r+m)
    (hd : 3^(r+1) ∣ x+Q) (he : 3^(r+1) ∣ y+Q) (hr : r ≤ H) : False := by
  let d := H-r
  have h1 : x*3^d < Q := (Nat.mul_le_mul_left x (Nat.pow_le_pow_right (by decide)
    (show d ≤ l by unfold d;omega))).trans_lt hx
  have h2 : y*3^d < Q := (Nat.mul_le_mul_left y (Nat.pow_le_pow_right (by decide)
    (show d ≤ m by unfold d;omega))).trans_lt hy
  have hs : ∃ b : ℕ, 0 < b ∧ 3^(r+1) ∣ b ∧ b*3^d < Q := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · refine ⟨y-x,by omega,?_,(Nat.mul_le_mul_right _ (Nat.sub_le y x)).trans_lt h2⟩
      rw [show y-x = (y+Q)-(x+Q) by omega];exact Nat.dvd_sub he hd
    · refine ⟨x-y,by omega,?_,(Nat.mul_le_mul_right _ (Nat.sub_le x y)).trans_lt h1⟩
      rw [show x-y = (x+Q)-(y+Q) by omega];exact Nat.dvd_sub hd he
  obtain ⟨b,hb,hv,hlt⟩ := hs
  have hh := (Nat.mul_le_mul_right _ (Nat.le_of_dvd hb hv)).trans_lt hlt
  rw [← pow_add,show r+1+d = H+1 by unfold d;omega] at hh
  exact lt_asymm hh hQ

/-- Removing a row only consumes columns that no remaining row can use. -/
theorem packColumns {H : ℕ} {a : ℕ → ℕ} {s : Finset ℕ}
    (hc : ∀ i ∈ s, a i ≤ H)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ r : ℕ, r < a (i+1) → H ≤ r+a i →
      r < a (j+1) → H ≤ r+a j → False)
    (free : Finset ℕ) (hf : ∀ i ∈ s, ∀ r : ℕ, r < a (i+1) → H ≤ r+a i → r ∈ free) :
    (∑ i ∈ s, (a (i+1)+a i)) ≤ s.card*H + free.card := by
  induction s using Finset.induction_on generalizing free with
  | empty => simp
  | @insert i s hi ih =>
    have h0 := Finset.mem_insert_self i s
    have hm (j : ℕ) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    let used := free.filter (fun r => r < a (i+1) ∧ H ≤ r+a i)
    have hsub : used ⊆ free := Finset.filter_subset _ _
    have hh : Finset.range (a (i+1)) ⊆ Finset.range (H-a i) ∪ used := by
      intro r hr
      have hr' := Finset.mem_range.mp hr
      by_cases ht : r < H-a i
      · exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr ht))
      have hn : H ≤ r+a i := by omega
      exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hf i h0 r hr' hn,hr',hn⟩))
    have hrow := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
    rw [Finset.card_range,Finset.card_range] at hrow
    have hrem : ∀ j ∈ s, ∀ r : ℕ, r < a (j+1) → H ≤ r+a j → r ∈ free \ used := by
      intro j hj r hr hl
      refine Finset.mem_sdiff.mpr ⟨hf j (hm j hj) r hr hl,?_⟩
      intro hbad
      obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hbad
      exact hd i h0 j (hm j hj) (fun e => hi (e.symm ▸ hj)) r h1 h2 hr hl
    have htail := ih (fun j hj => hc j (hm j hj))
      (fun j hj l hl => hd j (hm j hj) l (hm l hl)) (free \ used) hrem
    rw [Finset.card_sdiff_of_subset hsub] at htail
    have hcard := Finset.card_le_card hsub
    have hbound := hc i h0
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul]
    omega

theorem selectedColumns {Q k : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (s : Finset ℕ) (hs : s ⊆ Finset.range k) :
    (∑ i ∈ s, (a (i+1)+a i)) ≤ (s.card+1)*Nat.log 3 Q := by
  let H := Nat.log 3 Q
  have hq : Q < 3^(H+1) := Nat.lt_pow_succ_log_self (by decide) Q
  have he (i : ℕ) (hi : i ∈ s) := Finset.mem_range.mp (hs hi)
  have ha (i : ℕ) (hi : i ∈ s) := (columnSize h i (he i hi).le).2
  have hb (i : ℕ) (hi : i ∈ s) := (columnSize h (i+1) (he i hi)).2
  have hd (i : ℕ) (hi : i ∈ s) (r : ℕ) (hr : r < a (i+1)) :
      3^(r+1) ∣ x i+Q := by
    have hh := h.2.2.2.2 i (he i hi)
    exact (pow_dvd_pow 3 (show r+1 ≤ a (i+1) from hr)).trans ((dvd_mul_left _ _).trans hh)
  have hp := packColumns (H:=H) (s:=s) (a:=a) ha
    (fun i hi j hj hn r h1 h2 h3 h4 => columnConflict hq
      (columnDistinct h i (he i hi).le j (he j hj).le hn)
      (columnSize h i (he i hi).le).1 (columnSize h j (he j hj).le).1
      h2 h4 (hd i hi r h1) (hd j hj r h3) (h1.le.trans (hb i hi)))
    (Finset.range H) (fun i hi r hr _ => Finset.mem_range.mpr (hr.trans_le (hb i hi)))
  rw [Finset.card_range] at hp
  rw [Nat.add_mul,Nat.one_mul];exact hp

/-- A common divisor of the prefix can be removed without changing any order. -/
theorem divideColumns {Q k j d : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hj : j ≤ k) (hd : 0 < d) (hq : d ∣ Q) (hx : ∀ i ≤ j, d ∣ x i) :
    ColumnTrace (Q/d) j a (fun i => x i / d) := by
  have eq (i : ℕ) (hi : i ≤ j) := Nat.mul_div_cancel' (hx i hi)
  have eQ := Nat.mul_div_cancel' hq
  refine ⟨Nat.div_pos (Nat.le_of_dvd h.1 hq) hd,h.2.1,?_,?_,?_⟩
  · intro i hi
    exact Nat.div_pos (Nat.le_of_dvd (h.2.2.1 i (hi.trans hj)) (hx i hi)) hd
  · apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [Nat.mul_left_comm,eq 0 (by omega),eQ]
    exact h.2.2.2.1
  · intro i hi
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [← Nat.mul_assoc,Nat.mul_left_comm d 2,eq (i+1) hi,Nat.mul_add,eq i hi.le,eQ]
    exact h.2.2.2.2 i (hi.trans_le hj)

theorem trimColumns {Q k j : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hj : j ≤ k) : ColumnTrace (Q/2^(k-j)) j a (fun i => x i / 2^(k-j)) := by
  have hl (i : ℕ) (hi : i ≤ k) : k-i ≤ (x i).factorization 2 := by
    induction hi using Nat.decreasingInduction with
    | self => omega
    | of_succ i hi ih =>
      have hh := (columnOrders h (i+1) hi).2 i (by omega)
      omega
  have hq := (Nat.prime_two.pow_dvd_iff_le_factorization h.1.ne').mpr
    ((hl j hj).trans (columnOrders h j hj).1.le)
  have hx (i : ℕ) (hi : i ≤ j) : 2^(k-j) ∣ x i := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (h.2.2.1 i (hi.trans hj)).ne').mpr
    have := hl i (hi.trans hj)
    omega
  exact divideColumns h hj (Nat.pow_pos (by decide)) hq hx

theorem prefixColumns {Q k j : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hj : j ≤ k) (s : Finset ℕ) (hs : s ⊆ Finset.range j) :
    (∑ i ∈ s, (a (i+1)+a i)) ≤ (s.card+1)*Nat.log 3 (Q/2^(k-j)) := by
  exact selectedColumns (trimColumns h hj) s hs

theorem columnSumShift (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, a (i+1))+a 0 = (∑ i ∈ Finset.range n, a i)+a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ];omega

theorem consecutiveBudget {Q k : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x) :
    2*(∑ i ∈ Finset.range k, a (i+1)) ≤ (k+1)*Nat.log 3 Q + a k := by
  have hp := selectedColumns h (Finset.range k) (fun _ hi => hi)
  rw [Finset.sum_add_distrib,Finset.card_range] at hp
  have hm := columnSumShift a k
  rw [h.2.1] at hm
  omega

/-- Repeatedly remove at most 27*d rows from the end, lowering the log cap by 17*d. -/
theorem blockColumns {d r Q k : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hq : Q < 3^(17*d*r)) :
    2*(∑ i ∈ Finset.range k, (a (i+1)+a i)) ≤ (27*d+1)*(17*d)*(r*(r+1)) := by
  induction r generalizing Q k x with
  | zero => simp at hq; exact (h.1.ne' hq).elim
  | succ r ih =>
    let j := k-27*d
    have hj : j ≤ k := Nat.sub_le _ _
    have hh : 2*(∑ i ∈ Finset.range j, (a (i+1)+a i)) ≤ (27*d+1)*(17*d)*(r*(r+1)) := by
      by_cases hm : k ≤ 27*d
      · have he : j = 0 := Nat.sub_eq_zero_of_le hm
        simp [he]
      have hcut : k-j = 27*d := by unfold j;omega
      have he : 3^(17*d) ≤ 2^(k-j) := by
        rw [hcut,pow_mul,pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      have ht : Q/2^(k-j) < 3^(17*d*r) := by
        apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
        rw [Nat.mul_succ,pow_add] at hq
        exact hq.trans_le (Nat.mul_le_mul_left _ he)
      exact ih (trimColumns h hj) ht
    have hs : Finset.range j ⊆ Finset.range k := Finset.range_mono hj
    let s := Finset.range k \ Finset.range j
    have hc : s.card ≤ 27*d := by
      unfold s
      rw [Finset.card_sdiff_of_subset hs,Finset.card_range,Finset.card_range]
      unfold j;omega
    have hb := selectedColumns h s (Finset.sdiff_subset)
    have hl := Nat.log_lt_of_lt_pow h.1.ne' hq
    have he := hb.trans (Nat.mul_le_mul (Nat.add_le_add_right hc 1) hl.le)
    have ht := Finset.sum_sdiff hs (f:=fun i => a (i+1)+a i)
    change (∑ i ∈ s, (a (i+1)+a i)) + _ = _ at ht
    rw [← ht, Nat.mul_add]
    have hn := Nat.mul_le_mul_left 2 he
    refine (Nat.add_le_add hn hh).trans ?_
    apply le_of_eq
    ring

theorem quadraticColumns {Q k d : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hq : Q < 3^(4352*d)) :
    2*(∑ i ∈ Finset.range k, a (i+1)) ≤ 15099264*(d*d)+563584*d := by
  have hb := blockColumns (r:=256) (d:=d) h (by rw [show 17*d*256 = 4352*d by omega];exact hq)
  have ha := (columnSize h k le_rfl).2.trans_lt (Nat.log_lt_of_lt_pow h.1.ne' hq)
  have he : (27*d+1)*(17*d)*(256*(256+1)) = 2*(15099264*(d*d)+559232*d) := by ring
  rw [he,Finset.sum_add_distrib] at hb
  have hm := columnSumShift a k
  rw [h.2.1] at hm
  omega

theorem columnScale {u t : ℕ} (hu : 2^64 ≤ u) (ht : u < 9*(t*t)) :
    2^30 ≤ t ∧ 4096*(Nat.log 3 (u+2)+1) ≤ t := by
  constructor
  · by_contra! h
    have h1 := Nat.mul_le_mul h.le h.le
    omega
  let j := Nat.log 3 (u+2)
  have hj : 40 ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
  have hh (n : ℕ) (hn : 40 ≤ n) : 9*(4096*(n+1)*(4096*(n+1)))+2 ≤ 3^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      have h2 : (n+1+1)*(n+1+1) ≤ (n+1)*(n+1)*3 := by
        have he : (n+1+1)*(n+1+1) = n*n+4*n+4 := by ring
        have he' : (n+1)*(n+1)*3 = 3*(n*n)+6*n+3 := by ring
        rw [he,he'];omega
      have h3 := Nat.mul_le_mul_left (4096*4096) h2
      rw [show 4096*(n+1+1)*(4096*(n+1+1)) = 4096*4096*((n+1+1)*(n+1+1)) by ring]
      rw [show 4096*(n+1)*(4096*(n+1)) = 4096*4096*((n+1)*(n+1)) by ring] at ih
      rw [← Nat.mul_assoc _ _ 3] at h3
      refine le_trans ?_ (Nat.mul_le_mul_right 3 ih)
      rw [Nat.add_mul _ 2 3, Nat.mul_assoc 9 _ 3]
      exact Nat.add_le_add (Nat.mul_le_mul_left 9 h3) (by decide)
  have h1 := (hh j hj).trans (Nat.pow_log_le_self 3 (by omega : u+2 ≠ 0))
  change 4096*(j+1) ≤ t
  by_contra! h
  have h2 := Nat.mul_le_mul h.le h.le
  omega

theorem squareMarginColumns {Q k u t : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hu : u = 1+(∑ i ∈ Finset.range k, a (i+1))+t) (hl : 2^64 ≤ u)
    (hmarg : u < 9*(t*t)) (hq : Q < 3^t*(u+3)) :
    5*u < 2*(t*t) := by
  obtain ⟨ht,hj⟩ := columnScale hl hmarg
  let B := t+Nat.log 3 (u+2)+1
  let d := (B+4351)/4352
  have h1 : u+3 ≤ 3^(Nat.log 3 (u+2)+1) := Nat.lt_pow_succ_log_self (by decide) (u+2)
  have hh := hq.trans_le (Nat.mul_le_mul_left _ h1)
  rw [← pow_add,← Nat.add_assoc] at hh
  have hb : B ≤ 4352*d := by unfold d; omega
  have h2 := quadraticColumns h (hh.trans_le (Nat.pow_le_pow_right (by decide) hb))
  have hd : 4349*d ≤ t := by unfold d B;omega
  have hm : 32 ≤ d := by unfold B at hb;omega
  have hp := Nat.mul_le_mul hd hd
  rw [show 4349*d*(4349*d) = 18913801*(d*d) by ring] at hp
  have ht' := Nat.mul_le_mul_right d hm
  unfold B at hb
  omega

theorem columnLength {Q k t u D : ℕ} {a x : ℕ → ℕ} (h : ColumnTrace Q k a x)
    (hq : Q < 3^t*(u+3))
    (hw : (D+2)*(t+Nat.log 3 (u+2)) < 2*(∑ i ∈ Finset.range k, a (i+1))) : D < k := by
  have h1 : u+3 ≤ 3^(Nat.log 3 (u+2)+1) := Nat.lt_pow_succ_log_self (by decide) (u+2)
  have hh := hq.trans_le (Nat.mul_le_mul_left _ h1)
  rw [← pow_add,← Nat.add_assoc] at hh
  have hl : Nat.log 3 Q ≤ t+Nat.log 3 (u+2) := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow h.1.ne' hh)
  have h2 := consecutiveBudget h
  have h3 := (columnSize h k le_rfl).2
  have h4 : 2*(∑ i ∈ Finset.range k, a (i+1)) ≤ (k+2)*Nat.log 3 Q := by
    rw [Nat.add_mul,Nat.one_mul] at h2
    rw [Nat.add_mul];omega
  by_contra! hk
  exact (not_le.mpr hw) (h4.trans (Nat.mul_le_mul (by omega) hl))

theorem oldColumnTest {u t W D J : ℕ} (hu : u = 1+W+t) (ht : 2 < t) (hj : J ≤ t)
    (hold : 2*(D+2)*t ≤ u) : (D+2)*(t+J) < 2*W := by
  have hh := Nat.mul_le_mul_left (D+2) hj
  have he : 2*t ≤ (D+2)*t := Nat.mul_le_mul_right t (by omega)
  rw [Nat.mul_assoc] at hold
  rw [Nat.mul_add]
  omega

end Googology.PFR
