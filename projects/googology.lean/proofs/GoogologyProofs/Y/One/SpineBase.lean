import GoogologyProofs.Y.One.SpinePair

namespace Googology.Y.One.Spine
open Graft

def Tail (u : Word) := ∀ x ∈ u, 2 < x

variable {s : Word} {p : Prime.State} {i n d : ℕ}

theorem Tail.legal (h : Tail s) : Sequence.Legal (1 :: 2 :: s) := by
  refine ⟨fun x mem => ?_,.inr rfl⟩
  simp only [List.mem_cons] at mem
  rcases mem with rfl|rfl|m
  · decide
  · decide
  · exact lt_trans (by decide) (h x m)

theorem Tail.above (h : Tail s) (l : 1 < i) (u : i < (1 :: 2 :: s).length) :
    2 < (initial (1 :: 2 :: s)).value i := by
  obtain ⟨i,rfl⟩ : ∃ r, i = r+2 := ⟨i-2,by omega⟩
  have b : i < s.length := by simp at u;omega
  simp only [initial,List.getElem?_cons_succ,List.getElem?_eq_getElem b,Option.getD_some]
  exact h _ (List.getElem_mem b)

theorem Tail.boundary (h : Tail s) : Boundary (1 :: 2 :: s) 1 := by
  refine ⟨by simp,?_,fun _ l b => h.above l b⟩
  have v : (initial (1 :: 2 :: s)).parent 1 = some 0 := by
    rw [Layer.parent,Layer.seek]
    simp [initial]
  simp only [Layer.next,v];rfl

theorem base_value (p : Prime.State) (s : Word) (i : ℕ) :
    (initial (word p ++ 2 :: s)).value (addr (gap p) i) =
      (initial (1 :: 2 :: s)).value i := by
  cases i with
  | zero =>
    rw [Graft.zero,prefix_value_eq (show word p <+: word p ++ 2 :: s from ⟨_,rfl⟩)
      (List.length_pos_iff.mpr p.property.1),Graft.first]
    rfl
  | succ i =>
    rw [Graft.positive _ (by omega),show gap p + (i+1) = (word p).length+i by
      have := size p;omega]
    simp [initial,List.getElem?_append_right]

theorem base_two (p : Prime.State) (s : Word) :
    (initial (word p ++ 2 :: s)).parent (word p).length = some 0 := by
  let w := word p ++ 2 :: s
  have one : (initial w).value 0 = 1 := base_value p s 0
  have small : ∀ i, 0 < i → i < (word p).length → 1 < (initial w).value i :=
    fun i l b => (prefix_value_eq (show word p <+: w from ⟨_,rfl⟩) b).symm ▸ p.property.2 i l b
  have two : (initial w).value (word p).length = 2 := by simp [initial,w]
  change (initial w).parent _ = _
  rw [Layer.parent,two]
  exact seek_at (List.length_pos_iff.mpr p.property.1) one (by decide) small

theorem base_search (p : Prime.State) (s : Word) (i u : ℕ) (hi : 1 < i) (hu : 2 < u) :
    (initial (word p ++ 2 :: s)).seek (addr (gap p) i) u =
      ((initial (1 :: 2 :: s)).seek i u).map (addr (gap p)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have f : (initial (word p ++ 2 :: s)).prior (addr (gap p) (i+1)) = addr (gap p) i := by
      change addr (gap p) (i+1)-1 = _
      rw [Graft.positive _ (by omega),Graft.positive _ (by omega)]
      omega
    have g : (initial (1 :: 2 :: s)).prior (i+1) = i := rfl
    rw [Layer.seek,Layer.seek.eq_1 (initial (1 :: 2 :: s)),f,g,
      dite_eq_left (strict _ (by omega)),dite_eq_left (by omega),base_value]
    split
    · rfl
    next no =>
      apply ih
      by_contra! l
      rw [show i = 1 by omega] at no
      exact no ⟨(by decide : 0 < 2),hu⟩

theorem Tail.pair (h : Tail s) (p : Prime.State) :
    Pair (gap p) (initial (1 :: 2 :: s)) (initial (word p ++ 2 :: s)) := by
  refine ⟨base_value p s,fun i => ?_⟩
  by_cases sm : (initial (1 :: 2 :: s)).value i ≤ 1
  · rw [Layer.stop (by rw [base_value];exact sm),Layer.stop sm];rfl
  have inside : i < (1 :: 2 :: s).length := by
    by_contra! u
    simp [initial,List.getElem?_eq_none u] at sm
  have pos : 0 < i := by
    by_contra! z
    rw [show i = 0 by omega] at sm
    exact sm le_rfl
  rcases (show 1 ≤ i from pos).eq_or_lt with rfl|lt
  · rw [Graft.positive _ (by decide : 0 < 1),← size p,base_two]
    have q : (initial (1 :: 2 :: s)).parent 1 = some 0 := by
      rw [Layer.parent,Layer.seek];simp [initial]
    rw [q];rfl
  rw [Layer.parent,Layer.parent,base_value]
  exact base_search p s i _ lt (h.above lt inside)

theorem Tail.root (h : Tail s) {o : Output} (len : (1 :: 2 :: s).length = n+1)
    (big : 2 < (initial (1 :: 2 :: s)).value n)
    (e : resolve (initial (1 :: 2 :: s)) n d = some o) : 0 < o.root := by
  have a := anchored h.legal len
  have u := a.active le_rfl (by omega : 1 < (initial (1 :: 2 :: s)).value n)
  have l : 1 < n := by
    by_contra! sm
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · exact (by decide : ¬2 < 1) big
    · exact (lt_irrefl 2 big)
  rw [resolve,dite_eq_left u] at e
  split at e
  next one =>
    obtain rfl := Option.some.inj e
    exact Graft.nonzero big rfl u one
  next =>
    obtain ⟨z,k,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ((h.boundary.wall h.legal len).extract a).resolve (o := z) l.le k

end Googology.Y.One.Spine
