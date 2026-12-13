import GoogologyProofs.Y.One.SpineStable

namespace Googology.Y.One.Spine

variable {w v : Word} {x : ℕ → Word} {i b : ℕ → ℕ} {n j : ℕ}

theorem Node.last_boundary (g : Node w) (seen : 2 ∈ w.dropLast) :
    ∃ j, Boundary w j ∧ j < w.length-1 ∧ (initial w).value j = 2 := by
  obtain ⟨p,t,eq,miss⟩ := last_two seen
  let j := p.length
  have pre : p ++ (2 :: t) <+: w := eq ▸ List.dropLast_prefix w
  have len := congrArg List.length eq
  simp only [List.length_dropLast,List.length_append,List.length_cons] at len
  have l : j < w.length-1 := by unfold j;omega
  have two : (initial w).value j = 2 := by
    rw [prefix_value_eq pre (by simp [j])]
    simp [initial,j]
  refine ⟨j,boundary_of_two g (by omega) two ?_,l,two⟩
  intro k lo hi
  by_cases e : k = w.length-1
  · rw [e];exact g.high
  have u : k < (p ++ (2 :: t)).length := by simp [j] at lo ⊢;omega
  have h := g.single.2 k (by omega) hi
  have ne : (initial w).value k ≠ 2 := by
    rw [prefix_value_eq pre u]
    have ix : k-j-1 < t.length := by simp [j] at lo ⊢;omega
    change (p ++ (2 :: t))[k]?.getD 1 ≠ 2
    rw [List.getElem?_append_right lo.le,show k-p.length = (k-j-1)+1 by unfold j at *;omega,
      List.getElem?_cons_succ,List.getElem?_eq_getElem ix,Option.getD_some]
    exact fun id => miss (id ▸ List.getElem_mem ix)
  omega

theorem Trace.four_gate (t : Trace x i b) (z : x 0 = [1,n+3]) {m l : ℕ} (lt : m < l)
    (seen : 2 ∈ (x m).dropLast) (first : tip (x m) = 4) (last : tip (x l) = 4)
    (hard : ¬Plain (x l)) : ∃ s, m < s ∧ s < l ∧ tip (x s) = 3 := by
  obtain ⟨j,g,u,v⟩ := (t.node z m).last_boundary seen
  obtain ⟨s,lo,hi,h⟩ := t.return_below z lt g u v first last hard
  have l := (t.node z s).tip_large
  exact ⟨s,lo,hi,by omega⟩

theorem Trace.noncopy_four (t : Trace x i b) (z : x 0 = [1,n+3]) {m l : ℕ} (lt : m < l)
    (first : tip (x m) = 4) (last : tip (x l) = 4) (hard : ¬Plain (x l)) :
    2 ∈ (x l).dropLast := by
  have s := t.fixed_tip z lt
  have h := t.grows z lt
  change (x m).length < (x l).length at h
  have live := List.length_pos_iff.mpr (t.node z m).single.1
  have bound : (x m).length-1 < (x l).dropLast.length := by rw [List.length_dropLast];omega
  rw [prefix_value_eq (List.dropLast_prefix (x l)) bound] at s
  have three : 3 ∈ (x l).dropLast := by
    simp only [initial,List.getElem?_eq_getElem bound,Option.getD_some] at s
    have eq : (x l).dropLast[(x m).length-1] = 3 := by omega
    exact eq ▸ List.getElem_mem bound
  have g := t.node z l
  generalize x l = y at g last hard three ⊢
  cases y using List.reverseRecOn with
  | nil => exact (g.single.1 rfl).elim
  | append_singleton p a =>
    rw [tip_end] at last
    subst a
    rw [List.dropLast_concat] at three ⊢
    by_contra miss
    exact no_three (p := []) (by simpa using g) miss (by simpa using hard) three

theorem Trace.four_returns (t : Trace x i b) (z : x 0 = [1,n+3])
    (h : ∀ m, ∃ l ≥ m, tip (x l) = 4 ∧ ¬Plain (x l)) (m : ℕ) :
    ∃ s ≥ m, tip (x s) = 3 ∧ Plain (x s) := by
  obtain ⟨a,lo,f,_⟩ := h m
  obtain ⟨c,l,g,p⟩ := h (a+1)
  obtain ⟨d,k,u,q⟩ := h (c+1)
  have seen := t.noncopy_four z l f g p
  obtain ⟨s,before,_,eq⟩ := t.four_gate z k seen g u q
  have mem := (t.keep z before.le).mem seen
  refine ⟨s,by omega,eq,?_⟩
  have live := t.node z s
  generalize x s = y at live eq mem ⊢
  cases y using List.reverseRecOn with
  | nil => exact (live.single.1 rfl).elim
  | append_singleton v r =>
    rw [tip_end] at eq
    subst r
    rw [List.dropLast_concat] at mem
    exact plain_three live mem

end Googology.Y.One.Spine
