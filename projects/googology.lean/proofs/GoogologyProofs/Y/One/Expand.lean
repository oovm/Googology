import GoogologyProofs.Y.One.Sparse

namespace Googology.Y.One
open BM4

def Layer.col (m : Layer) (i : ℕ) := (m.climb i).tower
def Layer.roof (m : Layer) (i : ℕ) := (m.climb i).top
def Layer.diagram (m : Layer) (n : ℕ) := tab (n+1) m.col

/-- At a terminal layer the top value of the pending column is one.
The upper boundary of the other columns is copied periodically. -/
def origin (n j i : ℕ) := if i < n then i else j + (i-n) % (n-j)

structure Output where
  root : ℕ
  value : ℕ → ℕ

def integrate (s : Tape) (cap : ℕ → ℕ) (i r : ℕ) : ℕ :=
  if _h : r < (cell s i).height ∧ (cell s i).parent r < i then
    integrate s cap i (r+1) + integrate s cap ((cell s i).parent r) r
  else cap i
termination_by (i, (cell s i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

def terminal (m : Layer) (n d : ℕ) : Output :=
  let j := (m.col n).parent ((m.col n).height-1)
  let s := BM4.expand (m.diagram n) d
  ⟨j,fun i => integrate s (fun l => m.roof (origin n j l)) i 0⟩

/-- Follow edges at the reference row only until reaching or passing the root. -/
def ascends (m : Layer) (r j i : ℕ) : Bool :=
  if i ≤ j then decide (i = j)
  else if _h : link m.col r i < i then ascends m r j (link m.col r i)
  else false
termination_by i

/-- Insert extra references at the indicated level, translating internal
addresses only. Columns outside the ascending part keep their height. -/
def stretch (c : Column) (j offset r extra : ℕ) : Column :=
  ⟨c.height + extra,fun l =>
    let src := if l < r then l else max r (l-extra)
    bump j offset (c.parent src)⟩

def lifted (m : Layer) (n j i : ℕ) : Column :=
  if i < n then m.col i else
  let w := n-j
  let x := origin n j i
  let r := (m.col j).height
  let gap := (m.col n).height-r
  let k := (i-n) / w
  if x = j then stretch (m.col n) j (k*w) r (k*gap)
  else
    let extra := if ascends m r j x then (k+1)*gap else 0
    stretch (m.col x) j ((k+1)*w) r extra

def rebuild (m : Layer) (n d : ℕ) (up : Output) : Output :=
  let s := tab (n+d*(n-up.root)) (lifted m n up.root)
  ⟨up.root,fun i => integrate s up.value i 0⟩

/-- The recursive call is on a smaller last value. An exhausted
chain is reported separately from a successful expansion. -/
def resolve (m : Layer) (n d : ℕ) : Option Output :=
  if _h : 0 < (m.col n).height then
    if m.roof n = 1 then some (terminal m n d)
    else (resolve m.extract n d).map (rebuild m n d)
  else none
termination_by m.value n
decreasing_by exact Layer.extract_lt _h

def emit (n d : ℕ) (o : Output) : List ℕ :=
  (List.range (n+d*(n-o.root))).map o.value

def instruction (w : List ℕ) (d : ℕ) : Option (List ℕ) :=
  let n := w.length-1
  if w[n]?.getD 1 = 1 then some w.dropLast
  else (resolve (initial w) n d).map (emit n d)

def raw : VM (List ℕ) ℕ where
  exec w d v := w ≠ [] ∧ instruction w d = some v

theorem integrate_one {s : Tape} {cap : ℕ → ℕ} (hc : ∀ i, i < s.length → cap i = 1)
    {i : ℕ} (hi : i < s.length) (r : ℕ) : integrate s cap i r = Zero.read s i r := by
  rw [integrate,Zero.read]
  split
  next h => rw [integrate_one hc hi (r+1),integrate_one hc (h.2.trans hi) r]
  · exact hc i hi
termination_by (i, (cell s i).height-r)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

theorem origin_lt {n j} (lt : j < n) (i) : origin n j i < n := by
  unfold origin
  split
  · assumption
  · have := Nat.mod_lt (i-n) (by omega : 0 < n-j)
    omega

theorem terminal_word {m : Layer} {n d : ℕ} (tops : ∀ i, i < n → m.roof i = 1)
    (lt : (terminal m n d).root < n)
    (len : (BM4.expand (m.diagram n) d).length = n+d*(n-(terminal m n d).root)) :
    emit n d (terminal m n d) = Zero.word (BM4.expand (m.diagram n) d) := by
  unfold emit Zero.word
  rw [← len]
  apply List.map_congr_left
  intro i hi
  exact integrate_one (fun l _ => tops _ (origin_lt lt l)) (List.mem_range.mp hi) 0

end Googology.Y.One
