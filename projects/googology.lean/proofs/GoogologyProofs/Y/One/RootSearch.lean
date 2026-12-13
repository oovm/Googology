import GoogologyProofs.Y.One.Diagonal

namespace Googology.Y.One.RootSearch

/-- The innermost layer determines the root. Frames are kept in the order
in which their top boundaries will be filled, independently of copy count. -/
inductive Plan where
  | base (layer : Layer)
  | push (layer : Layer) (inner : Plan)

def Plan.root (n : ℕ) : Plan → ℕ
  | .base m => (m.col n).parent ((m.col n).height-1)
  | .push _ t => t.root n

def Plan.depth : Plan → ℕ
  | .base _ => 0
  | .push _ t => t.depth+1

def Plan.run (n d : ℕ) : Plan → Output
  | .base m => terminal m n d
  | .push m t => rebuild m n d (t.run n d)

theorem Plan.run_root (n d : ℕ) (t : Plan) : (t.run n d).root = t.root n := by
  induction t with
  | base => rfl
  | push _ _ ih => exact ih

def search (m : Layer) (n : ℕ) : Option Plan :=
  if _h : 0 < (m.col n).height then
    if m.roof n = 1 then some (.base m)
    else (search (Diagonal.sparse m) n).map (.push m)
  else none
termination_by m.value n
decreasing_by exact Layer.extract_lt (m := m) (i := n) _h

private theorem same (m : Layer) (n d : ℕ) :
    resolve (Diagonal.sparse m) n d = resolve m.extract n d := by
  have cols : (Diagonal.sparse m).col = m.extract.col :=
    funext fun i => congrArg Layer.Summit.tower (Diagonal.diagram m i)
  have roofs : (Diagonal.sparse m).roof = m.extract.roof :=
    funext fun i => congrArg Layer.Summit.top (Diagonal.diagram m i)
  have up : (Diagonal.sparse m).extract = m.extract.extract := by
    simp only [Layer.extract,Diagonal.diagram]
  have asc (r j i : ℕ) : ascends (Diagonal.sparse m) r j i = ascends m.extract r j i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rw [ascends, ascends.eq_1 m.extract, cols]
      split
      · rfl
      split
      next h => exact ih _ h
      · rfl
  have fill : rebuild (Diagonal.sparse m) n d = rebuild m.extract n d := by
    funext o
    have lift : lifted (Diagonal.sparse m) n o.root = lifted m.extract n o.root := by
      funext i
      simp only [lifted,asc,cols]
    simp only [rebuild,lift]
  rw [resolve, resolve.eq_1 m.extract n d, up, fill]
  simp only [terminal, Layer.diagram, cols, roofs]

/-- The two-stage evaluator agrees even on failure. -/
theorem run (m : Layer) (n d : ℕ) :
    (search m n).map (Plan.run n d) = resolve m n d := by
  rw [search,resolve]
  split
  next u =>
    split
    · rfl
    · have lt : (Diagonal.sparse m).value n < m.value n :=
        Layer.extract_lt (m := m) (i := n) u
      rw [← same m n d, ← run (Diagonal.sparse m) n d]
      cases search (Diagonal.sparse m) n <;> rfl
  · rfl
termination_by m.value n
decreasing_by assumption

theorem root (m : Layer) (n d : ℕ) :
    (resolve m n d).map Output.root = (search m n).map (Plan.root n) := by
  rw [← run]
  cases search m n with
  | none => rfl
  | some t => exact congrArg some (t.run_root n d)

theorem depth {m : Layer} {n} {t : Plan} (found : search m n = some t) :
    t.depth + 2 ≤ m.value n := by
  rw [search] at found
  split at found
  next u =>
    have lt : (Diagonal.sparse m).value n < m.value n :=
      Layer.extract_lt (m := m) (i := n) u
    split at found
    next one =>
      obtain rfl := Option.some.inj found
      change m.roof n < m.value n at lt
      change 0 + 2 ≤ m.value n
      omega
    next =>
      obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp found
      have b := depth ok
      rw [Plan.depth]
      omega
  · contradiction
termination_by m.value n
decreasing_by assumption

theorem active {w : List ℕ} {n : ℕ} (legal : Sequence.Legal w) (len : w.length = n+1)
    (lo : 1 < (initial w).value n) :
    ∃ t, search (initial w) n = some t ∧ t.root n < n ∧
      t.depth + 2 ≤ (initial w).value n ∧ ∀ d,
        instruction w d = some (emit n d (t.run n d)) ∧
        (emit n d (t.run n d)).length = n+d*(n-t.root n) := by
  obtain ⟨o,e,lt⟩ := resolve_ok 0 (anchored legal len) lo
  rw [← run] at e
  obtain ⟨t,h,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [Plan.run_root] at lt
  refine ⟨t,h,lt,depth h,fun d => ⟨?_,by simp [emit,Plan.run_root]⟩⟩
  have ne : w[n]?.getD 1 ≠ 1 := ne_of_gt lo
  simp only [instruction,len,Nat.add_sub_cancel,ite_eq_right ne,← run,h,Option.map_some]

end Googology.Y.One.RootSearch
