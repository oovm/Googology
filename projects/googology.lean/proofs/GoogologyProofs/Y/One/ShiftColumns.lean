import GoogologyProofs.Y.One.ShiftRows

namespace Googology.Y.One.ShiftRows
open BM4 Period Offset
variable {s : Tape} {i : ℕ} (p : Prime.State) (c : Chart s)
include c

theorem active (h : i < s.length) (u : 0 < Zero.ht s i) :
    (dst p s).next.value (off p+i) = (src s).next.value i := by
  have b : Zero.par s i 0 < i := (c.marked.choose_spec.back _ h _ u).1
  simp only [Layer.next,(bottom p c h u).1,(bottom p c h u).2,
    at_dst p h,at_dst p (b.trans h),at_zero h,at_zero (b.trans h)]
  omega

theorem second (h : i < s.length) (u : 1 < Zero.ht s i) :
    (src s).next.parent i = some (Zero.par s i 1) ∧
    (dst p s).next.parent (off p+i) = some (off p+Zero.par s i 1) := by
  have a := (c.column h).1
  have f := (src s).edge i 1 (by rw [a.height];exact u)
  rw [a.parent 1 u] at f
  have e := (dense c).hit c.marked.choose_spec c.stack h u
  rw [Zero.Row.parent,(dense c).value _ h] at e
  exact ⟨f,by rw [Layer.parent,diff p c h];exact scan p c h e⟩

theorem stopped (l : ¬ i < s.length ∨ Zero.ht s i ≤ 1) :
    (src s).next.parent i = none ∧ (dst p s).next.parent (off p+i) = none := by
  have stop {m : Layer} {k} (h : m.value k ≤ 1) : m.next.parent k = none :=
    Layer.stop (by simp [Layer.next,Layer.stop h])
  by_cases h : i < s.length
  · have z := l.resolve_left (not_not.mpr h)
    have g : (dst p s).next.value (off p+i) = 1 := (diff p c h).trans (Zero.past z)
    refine ⟨?_,Layer.stop g.le⟩
    by_cases u : 0 < Zero.ht s i
    · exact Layer.stop ((active p c h u).symm.trans_le g.le)
    exact stop ((at_zero h).trans_le (Zero.past (le_of_not_gt u)).le)
  · constructor
    · exact stop (by simp [src,initial,List.getElem?_eq_none (by simp;omega : (Zero.word s).length ≤ i)])
    · have b : (push (head p) (Zero.word s)).length ≤ off p+i := by simp [push,off];omega
      exact stop (by simp only [dst,initial,List.getElem?_eq_none b];exact le_rfl)

theorem aligned : Aligned (off p) (src s).next.next (dst p s).next.next := by
  apply Aligned.of_prior
  · intro i
    by_cases h : i < s.length ∧ 1 < Zero.ht s i
    · obtain ⟨f,g⟩ := second p c h.1 h.2
      have b : Zero.par s i 1 < i := (c.marked.choose_spec.back _ h.1 _ h.2).1
      have k : 0 < Zero.ht s (Zero.par s i 1) := c.support i h.1 1 h.2
      change (match (dst p s).next.parent (off p+i) with
        | none => 0 | some q => (dst p s).next.value (off p+i) - (dst p s).next.value q) =
        (match (src s).next.parent i with
        | none => 0 | some q => (src s).next.value i - (src s).next.value q)
      rw [g,f]
      simp only [active p c h.1 (by omega),active p c (b.trans h.1) k]
    · obtain ⟨f,g⟩ := stopped p c (i := i) (by omega)
      change (match (dst p s).next.parent (off p+i) with
        | none => 0 | some q => (dst p s).next.value (off p+i) - (dst p s).next.value q) =
        (match (src s).next.parent i with
        | none => 0 | some q => (src s).next.value i - (src s).next.value q)
      rw [g,f]
  · intro i
    change ((dst p s).next.parent (off p+i)).getD (off p+i) =
      off p + ((src s).next.parent i).getD i
    by_cases h : i < s.length ∧ 1 < Zero.ht s i
    · obtain ⟨f,g⟩ := second p c h.1 h.2
      rw [g,f];rfl
    · obtain ⟨f,g⟩ := stopped p c (i := i) (by omega)
      rw [g,f];rfl

omit c in
theorem link_up {m t : Layer} {i j k q : ℕ} (h : m.parent i = some q)
    (g : t.parent j = some (k+q))
    (r : t.next.roof j = m.next.roof i ∧ Moved k (m.next.col i) (t.next.col j)) :
    t.roof j = m.roof i ∧ Moved k (m.col i) (t.col j) := by
  unfold Layer.roof Layer.col
  rw [Layer.climb,Layer.climb.eq_1 m,g,h]
  simp only
  refine ⟨r.1,congrArg Nat.succ r.2.ht,?_⟩
  intro n l
  cases n with
  | zero => rfl
  | succ n => exact r.2.par n (Nat.lt_of_succ_lt_succ l)

theorem moved (h : i < s.length) (u : 0 < Zero.ht s i) :
    (dst p s).roof (off p+i) = 1 ∧ Moved (off p) (cell s i) ((dst p s).col (off p+i)) := by
  obtain ⟨a,b⟩ := bottom p c h u
  have next : (dst p s).next.roof (off p+i) = (src s).next.roof i ∧
      Moved (off p) ((src s).next.col i) ((dst p s).next.col (off p+i)) := by
    by_cases g : 1 < Zero.ht s i
    · obtain ⟨f,k⟩ := second p c h g
      exact link_up f k ((aligned p c).summit i)
    · obtain ⟨f,k⟩ := stopped p c (i := i) (.inr (le_of_not_gt g))
      unfold Layer.roof Layer.col
      rw [peak_of_none f,peak_of_none k]
      exact ⟨active p c h u,rfl,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  obtain ⟨r,v⟩ := link_up a b next
  obtain ⟨k,t⟩ := c.column h
  exact ⟨r.trans t,v.ht.trans k.height,fun j l =>
    (v.par j (by rw [k.height];exact l)).trans (congrArg (off p+·) (k.parent j l))⟩

end Googology.Y.One.ShiftRows
