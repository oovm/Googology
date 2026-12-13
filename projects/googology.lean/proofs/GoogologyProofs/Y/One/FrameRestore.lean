import GoogologyProofs.Y.One.FrameRebase

namespace Googology.Y.One.Level.Rebase
open Spine Graft BM4
variable {s : Word} {n i j r : ℕ} {a b : Tape} {f g : ℕ → ℕ}

/-- A bottom read visits the old origin exactly once. All summands
coming from higher rows are independent of its value. -/
theorem read (cols : Layout.Maps (1+·) a b n)
    (cap : ∀ i, 0 < i → i < n → g (1+i) = f i)
    (base : integrate b g 1 0 = integrate a f 0 0 + 1)
    (bottom : ∀ i, 0 < i → i < n → Within 0 (cell a i) i)
    (safe : ∀ i, i < n → ∀ r, r < (cell a i).height → (cell a i).parent r = 0 → r = 0)
    {i : ℕ} (u : i < n) (r : ℕ) (use : i = 0 → r = 0) :
    integrate b g (1+i) r = integrate a f i r + (if r = 0 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos i with rfl|l
  · rw [use rfl];exact base
  have c := cols i l u
  rw [integrate,integrate.eq_1 a f i r,c.ht]
  by_cases p : r < (cell a i).height ∧ (cell a i).parent r < i
  · rw [c.par _ p.1,dite_eq_left ⟨p.1,Nat.add_lt_add_left p.2 1⟩,dite_eq_left p,
      read cols cap base bottom safe u (r+1) (by omega),
      read cols cap base bottom safe (p.2.trans u) r (safe _ u _ p.1)]
    simp [Nat.add_assoc]
  · have nz : r ≠ 0 := by
      rintro rfl
      exact p ⟨(bottom i l u).1,(bottom i l u).2.2⟩
    have no : ¬ (r < (cell a i).height ∧ (cell b (1+i)).parent r < 1+i) := by
      rintro ⟨q,v⟩
      rw [c.par r q] at v
      exact p ⟨q,Nat.lt_of_add_lt_add_left v⟩
    rw [dite_eq_right no,dite_eq_right p,cap i l u,ite_eq_right nz,Nat.add_zero]
termination_by (i, (cell a i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem ground (h : Tail s) : Bottom (src s) 0 (endAt s) := by
  intro i l u
  have a : Anchored (src s) (endAt s) := anchored h.legal (by simp [endAt])
  have ht : 0 < ((src s).col i).height := by
    rcases (show 1 ≤ i from l).eq_or_lt with rfl|lt
    · exact a.active u (Nat.lt_succ_self 1)
    · exact ((wall h).edge _ lt u).1
  exact ⟨ht,Nat.zero_le _,(src s).backward i _ ht⟩

theorem protectedRow (s : Word) (i r : ℕ) (u : r < ((src s).col i).height)
    (z : ((src s).col i).parent r = 0) : r = 0 := by
  have l := (src s).parent_height i r u
  have ht : ((src s).col 0).height = 0 := by
    unfold Layer.col
    rw [Layer.climb,Layer.stop (show (src s).value 0 ≤ 1 from le_rfl)];rfl
  rw [z,ht] at l;omega

private theorem asc (h : Tail s) (l : 0 < j) (u : i ≤ endAt s) (r : ℕ) :
    ascends (dst s) r (1+j) (1+i) = ascends (src s) r j i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [ascends,ascends.eq_1 (src s)]
    simp only [Nat.add_le_add_iff_left,Nat.add_left_cancel_iff]
    by_cases le : i ≤ j
    · rw [ite_eq_left le,ite_eq_left le]
    have c := (summit h (show 0 < i by omega) u).2
    have e : link (dst s).col r (1+i) = 1 + link (src s).col r i := by
      rw [link,link,c.ht]
      split
      · exact c.par _ (by assumption)
      · rfl
    simp only [e,Nat.add_lt_add_iff_left,ite_eq_right le]
    split
    next lt => exact ih _ lt (lt.le.trans u)
    · rfl

theorem lift (h : Tail s) (l : 0 < j) (lt : j < endAt s) (pos : 0 < i) :
    Offset.Moved 1 (lifted (src s) (endAt s) j i)
      (lifted (dst s) (1+endAt s) (1+j) (1+i)) ∧
    ∀ r, r < (lifted (src s) (endAt s) j i).height →
      (lifted (src s) (endAt s) j i).parent r = 0 → r = 0 := by
  let n := endAt s
  let x := origin n j i
  by_cases old : i < n
  · simp only [lifted,Nat.add_lt_add_iff_left,ite_eq_left (show i < endAt s from old)]
    exact ⟨(summit h pos old.le).2,protectedRow s i⟩
  have lx : j ≤ x := by simp [x,origin,old]
  have ux : x < n := origin_lt lt i
  have jh := (summit h l lt.le).2
  have nh := (summit h (l.trans lt) le_rfl).2
  let r := ((src s).col j).height
  have rp : 0 < r := (ground h l lt.le).1
  have stretch_ok {y : ℕ} (yl : 0 < y) (yu : y ≤ n) (w e : ℕ)
      (bound : 0 < e → r < ((src s).col y).height) :
      Offset.Moved 1 (stretch ((src s).col y) j w r e)
        (stretch ((dst s).col (1+y)) (1+j) w r e) ∧
      ∀ k, k < (stretch ((src s).col y) j w r e).height →
        (stretch ((src s).col y) j w r e).parent k = 0 → k = 0 := by
    refine ⟨Offset.elongated (summit h yl yu).2 _ _ _ _ bound,?_⟩
    intro k hk eq
    change k < ((src s).col y).height + e at hk
    let q := if k < r then k else max r (k-e)
    have b : q < ((src s).col y).height := by unfold q;split <;> omega
    have z : ((src s).col y).parent q = 0 := by
      change bump j w (((src s).col y).parent q) = 0 at eq
      unfold bump at eq;split at eq <;> omega
    have key := protectedRow s y q b z
    unfold q at key;split at key <;> omega
  change ¬ i < endAt s at old
  simp only [lifted,Nat.add_lt_add_iff_left,Nat.add_sub_add_left,Offset.source,jh.ht,nh.ht,
    Nat.add_left_cancel_iff,asc h l (origin_lt lt i).le,ite_eq_right old]
  split
  · apply stretch_ok (l.trans lt) le_rfl
    intro pos
    by_contra! le
    rw [Nat.sub_eq_zero_of_le le,Nat.mul_zero] at pos
    omega
  next ne =>
    apply stretch_ok (l.trans_le lx) ux.le
    intro pos
    split at pos
    next up =>
      rw [ascends] at up
      split at up
      · simp [ne] at up
      split at up
      next b =>
        unfold link at b
        split at b
        · assumption
        · omega
      · contradiction
    · omega

end Googology.Y.One.Level.Rebase
