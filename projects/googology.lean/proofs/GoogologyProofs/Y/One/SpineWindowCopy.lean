import GoogologyProofs.Y.One.SpineMismatchTrace

namespace Googology.Y.One.Spine.Insert
open BM4

variable {m t : Layer} {c k n j i r : ℕ}

/-- An internal reference in the first copy moves by the change of width.
A reference outside that copy stays in the old prefix. -/
theorem early_bump (lo : j < c) (le : c ≤ n) (k : ℕ) (lt : i < c) :
    bump j (k+n-j) (move c k i) = move c k (bump j (n-j) i) := by
  rw [before _ lt]
  unfold bump move
  split
  · rfl
  · split <;> omega

theorem early_source (lo : j < c) (le : c ≤ n) (hi : i < n+(c-j)) (k : ℕ) :
    origin (k+n) j (move c k i) = move c k (origin n j i) := by
  by_cases b : i < n
  · have h := bound c k i
    simp only [origin,ite_eq_left b,ite_eq_left (show move c k i < k+n by omega)]
  rw [after _ (by omega : c ≤ i)]
  simp only [origin,Nat.add_lt_add_iff_left,ite_eq_right b,Nat.add_sub_add_left,
    Nat.mod_eq_of_lt (show i-n < n-j by omega),
    Nat.mod_eq_of_lt (show i-n < k+n-j by omega),before k (show j+(i-n) < c by omega)]

private theorem first_cell (m : Layer) (h : (m.col n).height = r+1)
    (root : (m.col n).parent r = j) (hi : i < n+(n-j)) :
    cell (BM4.expand (m.diagram n) 1) i =
      if i < n then m.col i
      else if i = n then splice r (m.col j) (m.col n)
      else shift j (n-j) (m.col (i-(n-j))) := by
  have last : cell (m.diagram n) n = m.col n := read_tab (by omega)
  have e : grow (m.diagram n) = BM4.insert (m.diagram n) n j r := by
    simp only [grow,show (m.diagram n).length = n+1 from tab_length _ _,
      Nat.add_sub_cancel,last,h,root]
  have lt : j < n := root ▸ m.backward n r (by omega)
  rw [BM4.expand,Function.iterate_one,e]
  have drop : ∀ s : Tape, i < s.length-1 → cell s.dropLast i = cell s i := by
    intro s hi
    simp only [cell,List.getElem?_dropLast,ite_eq_left hi]
  rw [drop _ (by simp [BM4.insert];omega)]
  unfold BM4.insert
  rw [read_tab (by omega),last]
  split
  · exact read_tab (by omega)
  · rw [show cell (m.diagram n) j = m.col j from read_tab (by omega),
      show cell (m.diagram n) (i-(n-j)) = m.col (i-(n-j)) from read_tab (by omega)]

theorem early_columns (pair : Pair c k m t) (lo : j < c) (le : c ≤ n)
    (h : (m.col n).height = r+1) (root : (m.col n).parent r = j) :
    Maps c k (BM4.expand (m.diagram n) 1) (BM4.expand (t.diagram (k+n)) 1) (n+(c-j)) := by
  have tip := (pair.summit n).2
  have src := (pair.summit j).2
  rw [after _ le] at tip
  rw [before _ lo] at src
  have root' := tip.par r (by omega)
  rw [root,before _ lo] at root'
  intro i hi
  have b := bound c k i
  rw [first_cell m h root (by omega),first_cell t (tip.ht.trans h) root' (by omega)]
  by_cases sm : i < n
  · rw [ite_eq_left sm,ite_eq_left (by omega)]
    exact (pair.summit i).2
  rw [after _ (by omega : c ≤ i),ite_eq_right sm,ite_eq_right (by omega : ¬k+i < k+n)]
  by_cases eq : i = n
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    refine ⟨by simp [splice,src.ht],fun l hl => ?_⟩
    simp only [splice] at hl ⊢
    split
    · exact tip.par _ (by omega)
    · exact src.par _ (by omega)
  have old : i-(n-j) < c := by omega
  have copy := (pair.summit (i-(n-j))).2
  rw [before _ old] at copy
  rw [ite_eq_right eq,ite_eq_right (by omega),show k+i-(k+n-j) = i-(n-j) by omega]
  refine ⟨copy.ht,fun l hl => ?_⟩
  simp only [shift] at hl ⊢
  rw [copy.par _ hl,early_bump lo le k ((m.backward _ _ hl).trans old)]

end Googology.Y.One.Spine.Insert
