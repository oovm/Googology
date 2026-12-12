import GoogologyProofs.Y.One.FlatStrip

namespace Googology.Y.One.ShiftRows
open BM4 Period

abbrev src (s : Tape) := initial (Zero.word s)
abbrev head (p : Prime.State) := p.val.val
abbrev off (p : Prime.State) := (head p).length
abbrev dst (p : Prime.State) (s : Tape) := initial (push (head p) (Zero.word s))

variable {s : Tape} {i : ℕ} (p : Prime.State) (c : Chart s)

theorem at_zero (h : i < s.length) : (src s).value i = Zero.read s i 0 := by
  simp only [src,initial,List.getElem?_eq_getElem (by simpa using h : i < (Zero.word s).length),
    Option.getD_some,Zero.word_get]

theorem at_dst (h : i < s.length) : (dst p s).value (off p+i) = Zero.read s i 0 + 1 :=
  (value _ _ (by simpa using h : i < (Zero.word s).length)).trans (congrArg Nat.succ (at_zero h))

theorem first (s : Tape) : (dst p s).value 0 = 1 := by
  have e := (legal p.val.property).2.resolve_left p.property.1
  simp [dst,initial,push,head,← List.head?_eq_getElem?,List.head?_append,e]

theorem root (h : i < s.length) (z : Zero.ht s i = 0) :
    (dst p s).parent (off p+i) = some 0 := by
  have v := at_dst p h
  rw [Zero.past z.le] at v
  have a : Anchored (dst p s) (off p+s.length-1) := by
    refine ⟨?_,?_⟩
    · intro k b
      by_cases l : k < off p
      · have u : 0 < (initial p.val.val).value k := by
          simp only [initial,List.getElem?_eq_getElem l,Option.getD_some]
          exact (legal p.val.property).1 _ (List.getElem_mem _)
        simpa only [dst,initial,push,head,List.getElem?_append_left l] using u
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
      rw [at_dst p (by omega : k < s.length)]
      omega
    · intro k _ t
      have q := first p s
      change k-1 < k
      cases k with
      | zero => omega
      | succ k => omega
  obtain ⟨q,b⟩ := seek_hit a (i := off p+i) (z := 2) (by omega) (by decide) v.ge
  have lt := Layer.seek_spec b
  have e : q = 0 := by
    by_contra! l
    by_cases u : q < off p
    · have g := p.property.2 q (by omega) u
      have same : (dst p s).value q = (initial p.val.val).value q := by
        simp only [dst,initial,push,head,List.getElem?_append_left u]
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt u)
    have d := at_dst p (by omega : j < s.length)
    have pos := Zero.positive s j 0
    omega
  rw [Layer.parent,v,b,e]

include c

theorem bottom (h : i < s.length) (u : 0 < Zero.ht s i) :
    (src s).parent i = some (Zero.par s i 0) ∧
    (dst p s).parent (off p+i) = some (off p+Zero.par s i 0) := by
  have a := (c.column h).1
  have b : (src s).parent i = some (Zero.par s i 0) := by
    have f := (src s).edge i 0 (by rw [a.height];exact u)
    rw [a.parent 0 u] at f
    exact f
  refine ⟨b,?_⟩
  rw [Layer.parent,at_dst p h,← at_zero h]
  exact Period.seek _ _ (fun k l => by
    rw [Zero.word_length] at l
    rw [at_zero l];exact Zero.positive _ _ _) (by simpa using h) _ b

theorem diff (h : i < s.length) :
    (dst p s).next.value (off p+i) = Zero.read s i 1 := by
  by_cases u : 0 < Zero.ht s i
  · have m := c.marked.choose_spec
    have b : Zero.par s i 0 < i := (m.back _ h _ u).1
    simp only [Layer.next,(bottom p c h u).2,at_dst p h,at_dst p (b.trans h)]
    rw [Zero.active m h u]
    simp [Zero.par]
  · have z : Zero.ht s i = 0 := by omega
    simp only [Layer.next,root p h z,at_dst p h,first,Zero.past z.le,
      Zero.past (show Zero.ht s i ≤ 1 by omega)]

theorem dense : Zero.Matches (Zero.row (Zero.word s) 1) s 1 := by
  have init : Zero.Matches (Zero.row (Zero.word s) 0) s 0 :=
    ⟨fun _ l => at_zero l,fun _ _ => rfl⟩
  exact init.next c.marked.choose_spec c.stack

theorem scan {q z : ℕ} (h : i < s.length) (b : (Zero.row (Zero.word s) 1).scan i z = some q) :
    (dst p s).next.seek (off p+i) z = some (off p+q) := by
  have d := dense c
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [Zero.Row.scan,d.prev i h,Zero.inherited] at b
    by_cases u : 0 < Zero.ht s i
    · have l : Zero.par s i 0 < i := (c.marked.choose_spec.back i h _ u).1
      have v : (dst p s).next.prior (off p+i) = off p+Zero.par s i 0 := by
        simp [Layer.next,(bottom p c h u).2]
      rw [ite_eq_left u,dite_eq_left l,d.value _ (l.trans h)] at b
      rw [Layer.seek,v,dite_eq_left (by omega),diff p c (l.trans h)]
      split at b
      next lt => rw [ite_eq_left ⟨Zero.positive _ _ _,lt⟩,Option.some.inj b]
      next no => rw [ite_eq_right (fun g => no g.2)];exact ih _ l (l.trans h) b
    · simp [u] at b

end Googology.Y.One.ShiftRows
