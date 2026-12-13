import GoogologyProofs.Y.One.SpineInsertLift

namespace Googology.Y.One.Spine.Insert

variable {p u s w v : Word} {i j a b : ℕ}

theorem value (p u s : Word) (i : ℕ) :
    (initial (p ++ u ++ s)).value (move p.length u.length i) =
    (initial (p ++ s)).value i := by
  by_cases l : i < p.length
  · rw [before _ l,List.append_assoc]
    simp only [initial,List.getElem?_append_left l]
  rw [after _ (by omega)]
  rw [show u.length+i = (p ++ u).length+(i-p.length) by simp;omega]
  simp only [initial,List.getElem?_append_right (by omega : p.length ≤ i),
    List.getElem?_append_right (Nat.le_add_right (p ++ u).length (i-p.length)),Nat.add_sub_cancel_left]

theorem above (h : ∀ x ∈ s, a < x) (l : p.length < i)
    (b : i < (p ++ a :: s).length) : a < (initial (p ++ a :: s)).value i := by
  obtain ⟨r,rfl⟩ : ∃ r, i = p.length + (r+1) := ⟨i-p.length-1,by omega⟩
  have u : r < s.length := by simp at b;omega
  simpa [initial,List.getElem?_append_right,List.getElem?_eq_getElem u] using
    h s[r] (List.getElem_mem u)

theorem skip (h : ∀ x ∈ u, a ≤ x) (v : Word) :
    (initial (p ++ u ++ v)).seek (p ++ u).length a = (initial (p ++ v)).seek p.length a := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u b ih =>
    rw [List.forall_mem_append] at h
    have ge := h.2 b (by simp)
    have l : (p ++ (u ++ [b])).length = (p ++ u).length + 1 := by simp [← List.append_assoc]
    rw [l,← List.append_assoc p u,List.append_assoc (p ++ u),Layer.seek]
    have prev : (initial (p ++ u ++ ([b] ++ v))).prior ((p ++ u).length+1) = (p ++ u).length := rfl
    rw [prev,dite_eq_left (by omega)]
    have eq : (initial (p ++ u ++ ([b] ++ v))).value (p ++ u).length = b := by
      simp [initial]
    rw [eq,ite_eq_right (by omega),ih h.1]
    have aux (t : Word) : (initial (p ++ t)).seek p.length a =
        (initial (p ++ [a])).seek p.length a := by
      induction p using List.reverseRecOn with
      | nil => simp [Layer.seek,initial]
      | append_singleton p c _ =>
        have f (z : Word) : (initial (p ++ [c] ++ z)).prior (p ++ [c]).length = p.length := by
          simp [initial]
        have lt : p.length < (p ++ [c]).length := by simp
        have pre (z : Word) : p ++ [c] <+: p ++ [c] ++ z := ⟨_,rfl⟩
        rw [Layer.seek,Layer.seek.eq_1 (initial (p ++ [c] ++ [a])),f,f,
          prefix_value_eq (pre t) lt,prefix_value_eq (pre [a]) lt,
          prefix_seek_eq (pre t) lt,prefix_seek_eq (pre [a]) lt]
    exact (aux _).trans (aux _).symm

theorem fixed (l : i ≤ p.length) (b : ℕ) (u s : Word) :
    ((initial (p ++ s)).seek i b).map (move p.length u.length) =
      (initial (p ++ s)).seek i b := by
  cases e : (initial (p ++ s)).seek i b with
  | none => rfl
  | some t => rw [Option.map_some,before _ ((Layer.seek_spec e).1.trans_le l)]

theorem search (p u s : Word) (hi : p.length < i) (pos : 0 < a) (hu : a < b) :
    (initial (p ++ u ++ a :: s)).seek (move p.length u.length i) b =
      ((initial (p ++ a :: s)).seek i b).map (move p.length u.length) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have f : (initial (p ++ u ++ a :: s)).prior (move p.length u.length (i+1)) =
        move p.length u.length i := by
      change move p.length u.length (i+1)-1 = _
      rw [after _ (by omega),after _ (by omega)]
      omega
    have g : (initial (p ++ a :: s)).prior (i+1) = i := rfl
    rw [Layer.seek,Layer.seek.eq_1 (initial (p ++ a :: s)),f,g,
      dite_eq_left (mono _ _ (by omega)),dite_eq_left (by omega),value]
    split
    · rfl
    next no =>
      apply ih
      by_contra! l
      rw [show i = p.length by omega,show (initial (p ++ a :: s)).value p.length = a by
        simp [initial]] at no
      exact no ⟨pos,hu⟩

theorem aligned (p : Word) (pos : 0 < a) (h : ∀ x ∈ s, a < x) (ins : ∀ x ∈ u, a ≤ x) :
    Pair p.length u.length (initial (p ++ a :: s)) (initial (p ++ u ++ a :: s)) := by
  refine ⟨value _ _ _,fun i => ?_⟩
  rw [Layer.parent,Layer.parent,value]
  rcases lt_trichotomy i p.length with l|eq|gt
  · rw [fixed l.le,before _ l,List.append_assoc,
      prefix_seek_eq (show p <+: p ++ (u ++ a :: s) from ⟨_,rfl⟩) l,
      prefix_seek_eq (show p <+: p ++ a :: s from ⟨_,rfl⟩) l]
  · subst i
    rw [fixed le_rfl,after _ le_rfl,show u.length+p.length = (p ++ u).length by simp [Nat.add_comm],
      show (initial (p ++ a :: s)).value p.length = a by simp [initial],skip ins]
  by_cases inside : i < (p ++ a :: s).length
  · exact search p u s gt pos (above h gt inside)
  have sm : (initial (p ++ a :: s)).value i ≤ 1 := by
    simp [initial,List.getElem?_eq_none (not_lt.mp inside)]
  have sm' := (value p u (a :: s) i).trans_le sm
  rw [← Layer.parent,← value p u (a :: s) i,← Layer.parent,Layer.stop sm,Layer.stop sm']
  rfl

end Googology.Y.One.Spine.Insert
