import GoogologyProofs.Y.One.Panel

namespace Googology.Y.One.Panel
open Prime Graft

variable {x : State} (p : List ℕ) (l : word x < [1,3]) {i : ℕ}
include l

theorem diff (i) : (dst p x).next.value (addr (off p) i) = (src x).next.value i := by
  by_cases zero : i = 0
  · subst i
    have stop (m : Layer) : m.parent 0 = none := by rw [Layer.parent,Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
    simp [Layer.next,stop]
  have pos := Nat.pos_of_ne_zero zero
  have f : addr (off p) i = atCol (off p) i := by rw [Graft.positive _ pos,(layout _).pos _ pos]
  rw [f]
  by_cases h : i < (word x).length
  · simp only [Layer.next,bottom p l pos]
    cases eq : (src x).parent i with
    | none => rfl
    | some j =>
      have b := (Layer.hit eq).1.trans h
      simp only [Option.map_some,value p h,value p b]
      omega
  obtain ⟨a,b⟩ := outside p (le_of_not_gt h)
  simp [Layer.next,Layer.stop a.le,Layer.stop b.le]

omit l in
theorem active (hi : 0 < i) (h : i < (word x).length) : 0 < (src x).next.value i := by
  have a := anchored (legal x.val.property) (size x)
  obtain ⟨j,e⟩ := seek_hit a (i := i) (by have := size x;omega) (x.property.2 _ hi h) le_rfl
  exact (Layer.decreases e).1

theorem parent_pos (big : 1 < (src x).next.value i) :
    ∃ j, (src x).parent i = some j ∧ 0 < j ∧ 0 < (src x).next.value j := by
  cases e : (src x).parent i with
  | none => simp [Layer.next,e] at big
  | some j =>
    have h : i < (word x).length := by
      by_contra! z
      have a : (src x).value i = 1 := by simp [src,initial,List.getElem?_eq_none z]
      rw [Layer.stop a.le] at e;contradiction
    have u : 0 < j := by
      by_contra! z
      have a : (src x).next.prior i = 0 := by simp [Layer.next,e,show j = 0 by omega]
      have b : (src x).next.value 0 = 0 := by simp [Layer.next,Layer.stop (first x).le,src]
      have no : (src x).next.parent i = none := by
        have lt := (Layer.hit e).1
        rw [Layer.parent,Layer.seek,a,dite_eq_left (by omega),b,ite_eq_right (by omega),
          Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
      have t : (src x).roof i = 1 := roof l i h
      unfold Layer.roof at t
      rw [Layer.climb,e] at t
      simp only at t
      rw [Layer.climb,no] at t
      change (src x).next.value i = 1 at t
      omega
    exact ⟨j,rfl,u,active u ((Layer.hit e).1.trans h)⟩

theorem raised (i z) (hz : 1 < z) (h : z ≤ (src x).next.value i) :
    (dst p x).next.seek (addr (off p) i) z =
      ((src x).next.seek i z).map (addr (off p)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨j,e,u,pos⟩ := parent_pos l (hz.trans_le h)
    have lt := (Layer.hit e).1
    have a : (src x).next.prior i = j := by simp [Layer.next,e]
    have b : (dst p x).next.prior (addr (off p) i) = addr (off p) j := by
      have same (k) (g : 0 < k) : addr (off p) k = atCol (off p) k := by
        rw [Graft.positive _ g,(layout _).pos _ g]
      rw [same i (by omega),same j u]
      change ((dst p x).parent (atCol (off p) i)).getD _ = _
      rw [bottom p l (u.trans lt),e];rfl
    rw [Layer.seek,Layer.seek.eq_1 (src x).next,b,a,dite_eq_left (strict _ lt),dite_eq_left lt,diff p l]
    split
    · rfl
    next no => exact ih j lt (by omega)

theorem aligned : Pair (off p) (src x).next (dst p x).next := by
  refine ⟨diff p l,fun i => ?_⟩
  by_cases h : 1 < (src x).next.value i
  · rw [Layer.parent,Layer.parent,diff p l]
    exact raised p l i _ h le_rfl
  · rw [Layer.stop (by rw [diff p l];omega),Layer.stop (by omega)];rfl

theorem summit (pos : 0 < i) (hi : i < (word x).length) :
    (dst p x).roof (atCol (off p) i) = 1 ∧
    Along (atCol (off p)) ((src x).col i) ((dst p x).col (atCol (off p) i)) := by
  let k := off p
  have eq : addr k i = atCol k i := by rw [Graft.positive _ pos,(layout _).pos _ pos]
  obtain ⟨v,c⟩ := (aligned p l).summit i
  rw [eq] at v c
  have one : (src x).roof i = 1 := roof l i hi
  obtain ⟨q,h⟩ := seek_hit (anchored (legal x.val.property) (size x)) (i := i)
    (by have := size x;omega) (x.property.2 _ pos hi) le_rfl
  change (src x).parent i = some q at h
  have r := bottom p l pos
  rw [h] at r
  have nz (j) (g : j < ((src x).next.col i).height) :
      0 < ((src x).next.col i).parent j := by
    have z : j+1 < ((src x).col i).height := by
      unfold Layer.col
      rw [Layer.climb,h]
      exact Nat.succ_lt_succ g
    have up := (src x).parent_height i _ z
    have par : ((src x).col i).parent (j+1) = ((src x).next.col i).parent j := by
      unfold Layer.col
      rw [Layer.climb,h];rfl
    rw [par] at up
    apply Nat.pos_of_ne_zero
    intro b
    have ht : ((src x).col 0).height = 0 := by
      unfold Layer.col
      rw [Layer.climb,Layer.stop (first x).le];rfl
    rw [b,ht] at up;omega
  unfold Layer.col Layer.roof at one ⊢
  rw [Layer.climb,h] at one
  rw [Layer.climb,r,Layer.climb.eq_1 (src x),h]
  refine ⟨v.trans one,congrArg Nat.succ c.ht,?_⟩
  intro j g
  cases j with
  | zero => rfl
  | succ j =>
    have b : j < ((src x).next.col i).height := Nat.lt_of_succ_lt_succ g
    have f := c.par j b
    rw [Graft.positive _ (nz j b),← (layout k).pos _ (nz j b)] at f
    exact f

end Googology.Y.One.Panel
