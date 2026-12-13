import GoogologyProofs.Y.One.SpineWindowCopy

namespace Googology.Y.One.Spine.Insert
open BM4
variable {m t : Layer} {c k n j i : ℕ}

private theorem stretched (pair : Pair c k m t) (lo : j < c) (le : c ≤ n)
    (old : i < c) (r e : ℕ) (live : 0 < e → r < (m.col i).height) :
    Match c k (stretch (m.col i) j (n-j) r e)
      (stretch (t.col i) j (k+n-j) r e) := by
  have src := (pair.summit i).2
  rw [before _ old] at src
  refine ⟨by simp [stretch,src.ht],fun l hl => ?_⟩
  change l < (m.col i).height + e at hl
  have row : (if l < r then l else max r (l-e)) < (m.col i).height := by split <;> omega
  simp only [stretch,src.par _ row,early_bump lo le k ((m.backward _ _ row).trans old)]

/-- The quotient in the first window is zero on both sides. The head
keeps the old tip; later columns may still acquire extra rows. -/
theorem early_lift (pair : Pair c k m t) (lo : j < c) (le : c ≤ n)
    (hi : i < n+(c-j)) :
    Match c k (lifted m n j i) (lifted t (k+n) j (move c k i)) := by
  by_cases b : i < n
  · have u := bound c k i
    rw [lifted,ite_eq_left b,lifted,ite_eq_left (by omega)]
    exact (pair.summit i).2
  have old : j+(i-n) < c := by omega
  have up := pair_ascends pair (m.col j).height j (j+(i-n))
  have root := (pair.summit j).2
  have tip := (pair.summit n).2
  rw [before _ lo,before _ old] at up
  rw [before _ lo] at root
  rw [after _ le] at tip
  simp only [after k (show c ≤ i by omega),lifted,origin,Nat.add_lt_add_iff_left,
    Nat.add_sub_add_left,ite_eq_right b,Nat.mod_eq_of_lt (show i-n < n-j by omega),
    Nat.mod_eq_of_lt (show i-n < k+n-j by omega),Nat.div_eq_of_lt (show i-n < n-j by omega),
    Nat.div_eq_of_lt (show i-n < k+n-j by omega),root.ht,tip.ht,up,Nat.zero_mul,Nat.zero_add,
    Nat.one_mul]
  split
  · refine ⟨tip.ht,fun l hl => ?_⟩
    simp only [stretch,Nat.add_zero] at hl ⊢
    have row : (if l < (m.col j).height then l else max (m.col j).height (l-0)) = l := by
      split <;> omega
    simp only [row,tip.par l hl,bump]
    simp
  next ne =>
    apply stretched pair lo le old
    intro pos
    split at pos
    next hit =>
      rw [ascends] at hit
      split at hit
      · omega
      split at hit
      next l =>
        unfold link at l
        split at l
        · assumption
        · omega
      · contradiction
    · omega

def Window (c k n : ℕ) (p q : Output) :=
  q.root = p.root ∧ ∀ i, i < n+(c-p.root) → q.value (move c k i) = p.value i

theorem early_terminal (pair : Pair c k m t) (le : c ≤ n) (live : 0 < (m.col n).height)
    (lo : (terminal m n 1).root < c) :
    Window c k n (terminal m n 1) (terminal t (k+n) 1) := by
  let r := (m.col n).height-1
  let j := (m.col n).parent r
  have small : j < c := lo
  have tip := (pair.summit n).2
  rw [after _ le] at tip
  have eq : (t.col (k+n)).parent ((t.col (k+n)).height-1) = j := by
    rw [tip.ht,tip.par _ (by omega),before _ small]
  refine ⟨eq,fun i hi => ?_⟩
  simp only [terminal,eq]
  apply read_eq (early_columns pair small le (r := r) (by unfold r;omega) rfl) _ hi
  intro x hx
  rw [early_source small le hx]
  exact (pair.summit _).1

theorem early_rebuild {p q : Output} (pair : Pair c k m t) (le : c ≤ n) (lo : p.root < c)
    (e : Window c k n p q) : Window c k n (rebuild m n 1 p) (rebuild t (k+n) 1 q) := by
  refine ⟨e.1,fun i hi => ?_⟩
  simp only [rebuild,e.1,Nat.one_mul]
  refine read_eq ?_ e.2 hi 0
  intro x hx
  have b := bound c k x
  rw [read_tab (by omega),read_tab (by omega)]
  exact early_lift pair lo le hx

theorem early_resolve {m t : Layer} {p q : Output} (pair : Pair c k m t) (le : c ≤ n)
    (e : resolve m n 1 = some p) (f : resolve t (k+n) 1 = some q) (lo : p.root < c) :
    Window c k n p q := by
  have tip := pair.summit n
  rw [after _ le] at tip
  rw [resolve] at e f
  split at e
  next active =>
    rw [dite_eq_left (by rw [tip.2.ht];exact active),tip.1] at f
    split at e
    next one =>
      rw [ite_eq_left one] at f
      obtain rfl := Option.some.inj e
      obtain rfl := Option.some.inj f
      exact early_terminal pair le active lo
    next ne =>
      rw [ite_eq_right ne] at f
      obtain ⟨o,a,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨v,b,rfl⟩ := Option.map_eq_some_iff.mp f
      exact early_rebuild pair le lo (early_resolve (p := o) (q := v) (pair_extract pair) le a b lo)
  · contradiction
termination_by m.value n
decreasing_by exact Layer.extract_lt (by assumption)

end Googology.Y.One.Spine.Insert
