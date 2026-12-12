import GoogologyProofs.Y.Splice

namespace Googology.Y.Zero
open BM4

/-- A self pointer ends the inherited chain. No state of the matrix VM
is needed to compute a row or to run the search. -/
structure Row where
  val : ℕ → ℕ
  prev : ℕ → ℕ

namespace Row

def scan (d : Row) (i z : ℕ) : Option ℕ :=
  if _h : d.prev i < i then
    if d.val (d.prev i) < z then some (d.prev i) else d.scan (d.prev i) z
  else none
termination_by i

def parent (d : Row) (i : ℕ) := d.scan i (d.val i)

def diff (d : Row) : Row where
  val i := match d.parent i with
    | some p => d.val i - d.val p
    | none => 1
  prev i := (d.parent i).getD i

/-- Lowering the threshold can reuse the search up to the first hit. -/
theorem reroute {d : Row} {i z p y : ℕ} (e : d.scan i z = some p) (le : y ≤ z) :
    d.scan i y = if d.val p < y then some p else d.scan p y := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [scan] at e
    rw [scan]
    split
    next h =>
      rw [dite_eq_left h] at e
      split at e
      · obtain rfl := Option.some.inj e
        rfl
      next hn =>
        rw [ite_eq_right (by omega)]
        exact ih _ h e
    next h => simp [h] at e

theorem no_hit {d : Row} {i} (pos : ∀ a, a < i → 0 < d.val a) :
    d.scan i 1 = none := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [scan]
    split
    next h =>
      have := pos _ h
      rw [ite_eq_right (by omega)]
      exact ih _ h (fun a ha => pos a (ha.trans h))
    · rfl

end Row

def row (w : List ℕ) : ℕ → Row
  | 0 => ⟨fun i => w[i]?.getD 1,fun i => i-1⟩
  | r+1 => (row w r).diff

def inherited (s : Tape) (i : ℕ) : ℕ → ℕ
  | 0 => i-1
  | r+1 => if r < ht s i then par s i r else i

structure Matches (d : Row) (s : Tape) (r : ℕ) : Prop where
  value : ∀ i, i < s.length → d.val i = read s i r
  prev : ∀ i, i < s.length → d.prev i = inherited s i r

namespace Matches
variable {d : Row} {s : Tape} {r i : ℕ} {f : Room.Clock}
  (m : Marked s f) (st : Stacked s) (v : Matches d s r)
include m st v

theorem hit (hi : i < s.length) (u : r < ht s i) :
    d.parent i = some (par s i r) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have back : par s i r < i := (m.back i hi r u).1
    have small : d.val (par s i r) < d.val i := by
      rw [v.value _ (back.trans hi),v.value i hi,active m hi u]
      exact Nat.lt_add_of_pos_left (positive s i (r+1))
    have cand : d.prev i = candidate s i r := by
      rw [v.prev i hi]
      cases r with
      | zero => rfl
      | succ r => simp [inherited,candidate,show r < ht s i by omega]
    have prior : candidate s i r < i := by
      cases r with
      | zero => simp only [candidate];omega
      | succ r => exact (m.back i hi r (by unfold ht at u;omega)).1
    have skip (a : ℕ) (lt : a < i) (h : Above s r i a) :
        d.scan a (d.val i) = some (par s i r) := by
      induction a using Nat.strongRecOn with
      | ind a go =>
        have ha := lt.trans hi
        have le : d.val i ≤ d.val a := by
          rw [v.value _ hi,v.value _ ha]
          exact h.le m hi ha
        cases h with
        | top z => omega
        | peer _ w e _ =>
          rw [Row.reroute (ih a lt ha w) le,← e,ite_eq_left small]
        | skip w more =>
          have b : par s a r < a := (m.back a ha r w).1
          have no : ¬ d.val (par s a r) < d.val i := by
            rw [v.value _ (b.trans ha),v.value _ hi]
            exact not_lt.mpr (more.le m hi (b.trans ha))
          rw [Row.reroute (ih a lt ha w) le,ite_eq_right no]
          exact go _ b (b.trans lt) more
    rw [Row.parent,Row.scan,cand,dite_eq_left prior]
    rcases st i hi r u with e | h
    · rw [e,ite_eq_left small]
    · have no : ¬ d.val (candidate s i r) < d.val i := by
        rw [v.value _ (prior.trans hi),v.value _ hi]
        exact not_lt.mpr (h.le m hi (prior.trans hi))
      rw [ite_eq_right no]
      exact skip _ prior h

omit m st in
theorem miss (hi : i < s.length) (z : ht s i ≤ r) : d.parent i = none := by
  rw [Row.parent,v.value i hi,past z]
  exact Row.no_hit fun a ha => (v.value a (ha.trans hi)).symm ▸ positive s a r

theorem next : Matches d.diff s (r+1) := by
  constructor
  · intro a ha
    by_cases u : r < ht s a
    · have lt : par s a r < a := (m.back a ha r u).1
      simp only [Row.diff,v.hit m st ha u,v.value a ha,v.value _ (lt.trans ha)]
      rw [active m ha u]
      exact Nat.add_sub_cancel _ _
    · simp only [Row.diff,v.miss ha (le_of_not_gt u)]
      exact (past (show ht s a ≤ r+1 by omega)).symm
  · intro a ha
    by_cases u : r < ht s a
    · simp [Row.diff,inherited,u,v.hit m st ha u]
    · simp [Row.diff,inherited,u,v.miss ha (le_of_not_gt u)]

end Matches

theorem matches_word (x : State) (r : ℕ) : Matches (row (word x.val) r) x.val r := by
  induction r with
  | zero =>
    refine ⟨?_,fun _ _ => rfl⟩
    intro i hi
    change (word x.val)[i]?.getD 1 = _
    rw [List.getElem?_eq_getElem (by simpa using hi),word_get];rfl
  | succ r ih =>
    obtain ⟨_,m⟩ := marked x
    exact ih.next m (stacked x)

theorem recover_parent (x : State) (r i : ℕ) (hi : i < x.val.length) :
    (row (word x.val) r).parent i =
      if r < ht x.val i then some (par x.val i r) else none := by
  have v := matches_word x r
  obtain ⟨_,m⟩ := marked x
  split
  next u => exact v.hit m (stacked x) hi u
  next u => exact v.miss hi (le_of_not_gt u)

end Googology.Y.Zero
