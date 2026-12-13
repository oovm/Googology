import GoogologyProofs.Y.One.RowBuild
import GoogologyProofs.Y.One.RootSearch

namespace Googology.Y.One.RowScan
open BM4

/-- A route across row r+1, described using only reconstructed columns. -/
def across (c : ℕ → Column) (r i : ℕ) : ℕ :=
  let p := (c i).parent r
  if _h : r < (c i).height ∧ p < i then
    if r+1 < (c p).height then across c r p else p
  else i
termination_by i
decreasing_by exact _h.2

theorem across_eq (m : Layer) (r i : ℕ) : across m.col r i = Diagonal.walk m r i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [across,Diagonal.walk]
    dsimp only
    by_cases e : r < (m.col i).height
    · have lt := m.backward i r e
      rw [dite_eq_left ⟨e,lt⟩,dite_eq_left e,ih _ lt]
    · rw [dite_eq_right (fun h => e h.1),dite_eq_right e]

def diagonal (c : ℕ → Layer.Summit) : Layer where
  value i := (c i).top
  prior i := match (c i).tower.height with
    | 0 => i
    | r+1 => across (fun j => (c j).tower) r i

theorem diagonal_eq (m : Layer) : diagonal m.climb = Diagonal.sparse m := by
  unfold diagonal Diagonal.sparse
  congr 1
  funext i
  change (match (m.col i).height with
    | 0 => i
    | r+1 => across m.col r i) = _
  cases (m.col i).height with
  | zero => rfl
  | succ r => exact across_eq m r i

/-- A parent agreeing with the backward scan may be omitted; an explicit
missing parent is different from an omitted parent. -/
def overrides (a : Layer) (i : ℕ) : Option (Option ℕ) :=
  if a.parent i = back a.value (a.value i) i then none else some (a.parent i)

def decode (a : Layer) : Line :=
  ⟨a.value,fun i => (overrides a i).getD (back a.value (a.value i) i)⟩

theorem decode_eq (a : Layer) : decode a = view a := by
  unfold decode view
  congr 1
  funext i
  rw [overrides]
  split
  next e => exact e.symm
  · rfl

/-- The height bound is checked separately at every extraction and column
by 'all_columns'. The dummy value is unreachable there. -/
def columns (n : ℕ) (l : Line) (i : ℕ) : Layer.Summit :=
  (summit l n i).getD ⟨blank,0⟩

def transfer (n : ℕ) (l : Line) : Line := decode (diagonal (columns n l))

theorem columns_eq {m : Layer} (f : First m) (n : ℕ) : columns n (view m) = m.climb := by
  funext i
  rw [columns,summit_eq f]
  rfl

theorem transfer_eq {m : Layer} (f : First m) (n : ℕ) :
    transfer n (view m) = view (Diagonal.sparse m) := by
  rw [transfer,columns_eq f,diagonal_eq,decode_eq]

theorem all_lines {m : Layer} (f : First m) (n k : ℕ) :
    (transfer n)^[k] (view m) = view (Diagonal.sparse^[k] m) ∧
    First (Diagonal.sparse^[k] m) := by
  induction k with
  | zero => exact ⟨rfl,f⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' Diagonal.sparse,
      ih.1,transfer_eq ih.2]
    exact ⟨rfl,ih.2.sparse⟩

theorem all_columns {w : List ℕ} (legal : Sequence.Legal w) (n k r i : ℕ) :
    let l := (transfer n)^[k] (base w)
    let m := Diagonal.sparse^[k] (initial w)
    (Line.rise n)^[r] l = view (m.atRow r) ∧ summit l n i = some (m.climb i) := by
  obtain ⟨eq,f⟩ := all_lines (initial_first w legal) n k
  dsimp only
  rw [base_eq w legal,eq]
  exact ⟨rows f n r,summit_eq f n i⟩

end Googology.Y.One.RowScan
