import GoogologyProofs.Y.One.RowTransfer

namespace Googology.Y.One.RowScan

/-- Read the last column of successive sparse diagrams. The budget is
internal to this single instruction; it is not a limit on a VM run. -/
def locate (n : ℕ) : ℕ → Line → Option ℕ
  | 0, _ => none
  | fuel+1, l =>
    match summit l n n with
    | none => none
    | some c =>
      if 0 < c.tower.height then
        if c.top = 1 then some (c.tower.parent (c.tower.height-1))
        else locate n fuel (transfer n l)
      else none

theorem locate_eq {m : Layer} (f : First m) (n : ℕ) {fuel}
    (bound : m.value n < fuel) :
    locate n fuel (view m) = (RootSearch.search m n).map (RootSearch.Plan.root n) := by
  induction fuel generalizing m with
  | zero => omega
  | succ k ih =>
    rw [locate,summit_eq f,RootSearch.search]
    change (if 0 < (m.col n).height then
      if m.roof n = 1 then some ((m.col n).parent ((m.col n).height-1))
      else locate n k (transfer n (view m))
      else none) = _
    split
    next u =>
      split
      · rfl
      · have lt : (Diagonal.sparse m).value n < m.value n :=
          Layer.extract_lt (m := m) (i := n) u
        rw [transfer_eq f,ih f.sparse (by omega)]
        cases RootSearch.search (Diagonal.sparse m) n <;> rfl
    · rfl

def root (w : List ℕ) : Option ℕ :=
  let n := w.length-1
  locate n ((base w).value n + 1) (base w)

theorem root_eq {w : List ℕ} (legal : Sequence.Legal w) (d : ℕ) :
    root w = (resolve (initial w) (w.length-1) d).map Output.root := by
  rw [root,RootSearch.root]
  rw [base_eq w legal]
  exact locate_eq (initial_first w legal) _ (Nat.lt_succ_self _)

theorem active {w : List ℕ} {n : ℕ} (legal : Sequence.Legal w)
    (len : w.length = n+1) (lo : 1 < (initial w).value n) :
    ∃ j, root w = some j ∧ j < n ∧ ∀ d, ∃ v, instruction w d = some v ∧
      v.length = n + d * (n-j) := by
  obtain ⟨t,e,lt,_,out⟩ := RootSearch.active legal len lo
  refine ⟨t.root n,?_,lt,fun d => ⟨_,out d⟩⟩
  rw [root_eq legal 0,RootSearch.root,len,Nat.add_sub_cancel,e]
  rfl

theorem no_root {w : List ℕ} (legal : Sequence.Legal w) :
    root w = none ↔ (initial w).value (w.length-1) = 1 := by
  let n := w.length-1
  constructor
  · intro missing
    by_cases live : w = []
    · simp [live,initial]
    have len : w.length = n+1 := by
      have := List.length_pos_iff.mpr live
      omega
    have pos := (anchored legal len).pos n le_rfl
    by_contra ne
    change (initial w).value n ≠ 1 at ne
    obtain ⟨j,found,_⟩ := active legal len (by omega)
    rw [missing] at found
    contradiction
  · intro one
    have stop : (initial w).parent n = none := Layer.stop (le_of_eq one)
    have h : ((initial w).col n).height = 0 := by
      unfold Layer.col
      rw [Layer.climb,stop]
      rfl
    rw [root_eq legal 0,resolve,dite_eq_right (not_lt_of_ge h.le)]
    rfl

end Googology.Y.One.RowScan
