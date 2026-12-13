import GoogologyProofs.Y.One.SpineBoundary

namespace Googology.Y.One.Spine

def tip (w : Word) := (initial w).value (w.length-1)

variable {w v p t : Word} {a j k : ℕ} {x : ℕ → Word} {i b : ℕ → ℕ} {n : ℕ}

theorem tip_end (p : Word) (a : ℕ) : tip (p ++ [a]) = a := by simp [tip,initial]

theorem Node.tip_large (g : Node w) : 2 < tip w := g.high

theorem Node.settle (g : Node w) (e : machine.Step v w) :
    w.dropLast ++ [tip w - 1] <+: v.dropLast := by
  cases w using List.reverseRecOn with
  | nil => exact (g.single.1 rfl).elim
  | append_singleton p a =>
    have l := g.tip_large
    rw [tip_end] at l
    obtain ⟨⟨d,c⟩,pos,_,_,rfl⟩ := e
    rw [List.dropLast_concat,List.dropLast_concat,tip_end]
    have s : read (p ++ [a]) 1 = p ++ [a-1] := by
      have e : a-1+1 = a := by omega
      have h : Standard (p ++ [a-1+1]) := by rw [e];exact g.std
      have y := one h (by omega)
      rwa [e] at y
    rw [← s]
    exact nested g.std g.active pos

/-- The old pending position is fixed after a single step. -/
theorem Node.fixed_tip (g : Node w) (e : machine.Step v w) :
    (initial v).value (w.length-1) + 1 = tip w := by
  have p := (g.settle e).trans (List.dropLast_prefix _)
  have hi : w.length-1 < (w.dropLast ++ [tip w - 1]).length := by simp
  rw [prefix_value_eq p hi,← List.length_dropLast]
  have l := g.tip_large
  simp only [initial,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.getD_some]
  omega

theorem Trace.fixed_tip (t : Trace x i b) (z : x 0 = [1,n+3]) {m l : ℕ} (lt : m < l) :
    (initial (x l)).value ((x m).length-1) + 1 = tip (x m) := by
  have a := (t.node z m).fixed_tip (t.step m)
  have h := t.grows z (Nat.lt_succ_self m)
  have live := List.length_pos_iff.mpr (t.node z m).single.1
  have k : (x m).length-1 < (x (m+1)).dropLast.length := by
    rw [List.length_dropLast];change (x m).length < (x (m+1)).length at h;omega
  rw [prefix_value_eq ((t.keep z lt).trans (List.dropLast_prefix _)) k,
    ← prefix_value_eq (List.dropLast_prefix (x (m+1))) k]
  exact a

theorem Trace.column (t : Trace x i b) (z : x 0 = [1,n+3]) {m l : ℕ} (le : m ≤ l)
    (live : j < (x m).length-1) : (initial (x l)).value j = (initial (x m)).value j := by
  have u : j < (x m).dropLast.length := by rwa [List.length_dropLast]
  rw [prefix_value_eq ((t.keep z le).trans (List.dropLast_prefix _)) u]
  exact (prefix_value_eq (List.dropLast_prefix _) u).symm

theorem Trace.preserves (t : Trace x i b) (z : x 0 = [1,n+3]) {m l : ℕ} (le : m ≤ l)
    (base : Boundary (x m) j) (live : j < (x m).length-1)
    (val : (initial (x m)).value j = a)
    (big : ∀ s, m ≤ s → s < l → a+1 < tip (x s))
    (last : a < tip (x l)) : Boundary (x l) j := by
  induction l, le using Nat.le_induction with
  | base => exact base
  | succ l le ih =>
    have h := big l le (Nat.lt_succ_self _)
    have u := ih (fun s lo hi => big s lo (by omega)) (by omega)
    have k : j < (x l).length-1 := by
      have r := (t.grows z).monotone le
      change (x m).length ≤ (x l).length at r
      omega
    have q := (t.column z le live).trans val
    exact u.step (t.node z l) k (by rw [q];exact h) (t.step l) (by rw [q];exact last)

theorem Boundary.force_plain (g : Boundary w j) (l : j < w.length-1)
    (v : (initial w).value j = a)
    (endval : tip w = a+2) (lt : j < k) (hi : k < w.length-1)
    (hit : (initial w).value k = a+1) : Plain w := by
  cases w using List.reverseRecOn with
  | nil => simp at l
  | append_singleton p c =>
    rw [tip_end] at endval
    subst c
    have before : p <+: p ++ [a+2] := ⟨_,rfl⟩
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel] at hi
    have mem : a+1 ∈ p := by
      rw [prefix_value_eq before hi] at hit
      simp only [initial,List.getElem?_eq_getElem hi,Option.getD_some] at hit
      exact hit ▸ List.getElem_mem hi
    have pick (u : Word) (h : a+1 ∈ u) :
        ∃ q s : Word, u = q ++ ((a+1) :: s) ∧ a+1 ∉ s := by
      induction u using List.reverseRecOn with
      | nil => simp at h
      | append_singleton u d ih =>
        by_cases e : d = a+1
        · exact ⟨u,[],by rw [e],by simp⟩
        obtain ⟨q,s,rfl,f⟩ := ih (by simpa [Ne.symm e] using h)
        exact ⟨q,s ++ [d],by simp,by simp [f,Ne.symm e]⟩
    obtain ⟨q,s,eq,no⟩ := pick p mem
    have right : k ≤ q.length := by
      by_contra! bad
      have eq' : p = (q ++ [a+1]) ++ s := by simp [eq]
      have ix : k-(q ++ [a+1]).length < s.length := by simp only [eq',List.length_append,List.length_singleton] at hi ⊢;omega
      rw [prefix_value_eq before hi] at hit
      simp only [initial,eq',List.getElem?_append_right
        (show (q ++ [a+1]).length ≤ k by simp;omega),
        List.getElem?_eq_getElem ix,Option.getD_some] at hit
      exact no (hit ▸ List.getElem_mem ix)
    rw [eq]
    refine ⟨q,a+1,s,by omega,?_,rfl⟩
    intro d h
    obtain ⟨u,b,rfl⟩ := List.mem_iff_getElem.mp h
    let y := (q ++ [a+1]).length+u
    have len : y < p.length := by simp [y,eq];omega
    have e := g.above y (by simp [y];omega) (by simp;omega)
    rw [v,prefix_value_eq before len] at e
    have eq' : p = (q ++ [a+1]) ++ s := by simp [eq]
    change a < p[y]?.getD 1 at e
    rw [eq',List.getElem?_append_right (show (q ++ [a+1]).length ≤ y by unfold y;omega)] at e
    unfold y at e
    rw [Nat.add_sub_cancel_left,List.getElem?_eq_getElem b,Option.getD_some] at e
    have ne : s[u] ≠ a+1 := fun id => no (id ▸ List.getElem_mem b)
    omega

theorem Trace.return_below (t : Trace x i b) (z : x 0 = [1,n+3]) {m l : ℕ} (lt : m < l)
    (base : Boundary (x m) j) (live : j < (x m).length-1)
    (val : (initial (x m)).value j = a) (first : tip (x m) = a+2)
    (last : tip (x l) = a+2) (hard : ¬Plain (x l)) :
    ∃ s, m < s ∧ s < l ∧ tip (x s) ≤ a+1 := by
  by_contra! avoid
  have big (s : ℕ) (lo : m ≤ s) (hi : s < l) : a+1 < tip (x s) := by
    rcases lo.eq_or_lt with rfl|le
    · omega
    · exact avoid s le hi
  have atEnd := t.preserves z lt.le base live val big (by omega)
  have eq := (t.column z lt.le live).trans val
  have grow := t.grows z lt
  change (x m).length < (x l).length at grow
  have settle := t.fixed_tip z lt
  exact hard (atEnd.force_plain (by omega) eq last live (by omega) (by omega))

end Googology.Y.One.Spine
