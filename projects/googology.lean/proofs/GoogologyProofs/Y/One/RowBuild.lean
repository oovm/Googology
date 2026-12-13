import GoogologyProofs.Y.One.RowProbe

namespace Googology.Y.One.RowScan
open BM4

structure Line where
  value : ℕ → ℕ
  parent : ℕ → Option ℕ

def view (m : Layer) : Line := ⟨m.value,m.parent⟩

def back (v : ℕ → ℕ) (z : ℕ) : ℕ → Option ℕ
  | 0 => none
  | j+1 => if v j < z then some j else back v z j

def base (w : List ℕ) : Line :=
  let v := fun i => w[i]?.getD 1
  ⟨v,fun i => back v (v i) i⟩

theorem back_eq (w : List ℕ) (legal : Sequence.Legal w) (z i : ℕ) :
    back (initial w).value z i = (initial w).seek i z := by
  induction i with
  | zero => rw [back,Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
  | succ j ih =>
    have pos : 0 < (initial w).value j := by
      change 0 < w[j]?.getD 1
      by_cases b : j < w.length
      · rw [List.getElem?_eq_getElem b]
        exact legal.1 _ (List.getElem_mem b)
      · simp [List.getElem?_eq_none (le_of_not_gt b)]
    rw [back,Layer.seek,show (initial w).prior (j+1) = j from rfl,
      dite_eq_left (Nat.lt_succ_self _),ih]
    simp only [pos,true_and]

theorem base_eq (w : List ℕ) (legal : Sequence.Legal w) : base w = view (initial w) := by
  exact congrArg (Line.mk (initial w).value) (funext fun i => back_eq w legal _ i)

def Line.difference (l : Line) (i : ℕ) :=
  match l.parent i with
  | none => 0
  | some p => l.value i - l.value p

/-- Each address in the window 0..n uses endpoint n. Extending the window
for larger queries makes the row a total function without adding a sentinel. -/
def Line.rise (n : ℕ) (l : Line) : Line :=
  ⟨l.difference,fun i => probe l.parent l.difference (max n i) i (l.difference i)⟩

theorem rise_eq {m : Layer} (f : First m) (n : ℕ) :
    Line.rise n (view m) = view m.next := by
  exact congrArg (Line.mk m.next.value) (funext fun i => parent_eq f (le_max_right n i))

theorem rows {m : Layer} (f : First m) (n r : ℕ) :
    (Line.rise n)^[r] (view m) = view (m.atRow r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih,rise_eq (f.row r),
      show m.atRow (r+1) = (m.atRow r).next from Function.iterate_succ_apply' _ _ _]

/-- Read one vertical column of an independently generated row sequence.
Zero budget is an error, not a terminal cell. -/
def scan (n i : ℕ) : ℕ → Line → Option Layer.Summit
  | 0, _ => none
  | fuel+1, l =>
    match l.parent i with
    | none => some ⟨blank,l.value i⟩
    | some p => (scan n i fuel (l.rise n)).map fun c =>
        ⟨⟨c.tower.height+1,fun r => if r = 0 then p else c.tower.parent (r-1)⟩,c.top⟩

theorem scan_eq {m : Layer} (f : First m) (n i : ℕ) {fuel}
    (enough : m.value i < fuel) : scan n i fuel (view m) = some (m.climb i) := by
  induction fuel generalizing m with
  | zero => omega
  | succ k ih =>
    rw [scan,Layer.climb]
    have parent : (view m).parent i = m.parent i := rfl
    rw [parent]
    cases h : m.parent i with
    | none => rfl
    | some p =>
      have lt := (Layer.decreases h).2
      rw [rise_eq f,ih f.next (by omega)]
      rfl

def summit (l : Line) (n i : ℕ) : Option Layer.Summit := scan n i (l.value i + 1) l

theorem summit_eq {m : Layer} (f : First m) (n i : ℕ) :
    summit (view m) n i = some (m.climb i) :=
  scan_eq f n i (Nat.lt_succ_self _)

theorem built (w : List ℕ) (legal : Sequence.Legal w) (n r i : ℕ) :
    (Line.rise n)^[r] (base w) = view ((initial w).atRow r) ∧
    summit (base w) n i = some ((initial w).climb i) := by
  rw [base_eq w legal]
  exact ⟨rows (initial_first w legal) n r,summit_eq (initial_first w legal) n i⟩

end Googology.Y.One.RowScan
