import GoogologyProofs.Y.One.SpineBracket

namespace Googology.Y.One.Spine

variable {p u s : Word} {a b n : ℕ}

/-- Removing a block before a supported column preserves accessibility
in the reverse direction, whenever the shortened word is standard. -/
theorem Critical.no_erase (c : Critical (p ++ u ++ a :: s)) (f : Chain p a)
    (ins : ∀ x ∈ u, a ≤ x) (tail : ∀ y ∈ s, a < y)
    (lt : p ++ a :: s < p ++ u ++ a :: s) : ¬Standard (p ++ a :: s) := by
  intro g
  have short := (c.shorter g (by simp)).mpr lt
  have sub : p ++ [a] <+: p ++ a :: s := ⟨s,by simp⟩
  have unit := f.unit (prefix_standard g sub)
  have high : 0 < a := by have := f.large;omega
  have carries := Insert.carries_of_acc high f.closes unit ⟨_,g⟩ ((ready_iff g).mp short) s tail rfl
  have pre : p ++ u <+: p ++ u ++ a :: s := ⟨_,rfl⟩
  have r := (c.shorter (prefix_standard c.std pre) pre.length_le).mpr
    (lt_of_le_of_ne (prefix_le pre) (by intro e;have := congrArg List.length e;simp at this))
  exact c.fails (carries u ins r c.std)

theorem Critical.no_delayed_hit (c : Critical (p ++ (b :: u) ++ a :: s)) (f : Chain p a)
    (gt : a < b) (ins : ∀ x ∈ u, a ≤ x) (tail : ∀ y ∈ s, a < y) :
    ¬Standard (p ++ a :: s) := by
  apply c.no_erase f (List.forall_mem_cons.mpr ⟨gt.le,ins⟩) tail
  rw [List.append_assoc,List.cons_append]
  exact at_digit gt

/-- The earlier stream cannot even dominate the last digit of the
same suffix: otherwise its known prefix would certify the erasure. -/
theorem Critical.exceeds (w : Word) (g : Node w) {t : Word} {d : ℕ}
    (c : Critical (p ++ (b :: u) ++ a :: (t ++ [d]))) (f : Chain p a)
    (gt : a < b) (ins : ∀ x ∈ u, a ≤ x) (tail : ∀ y ∈ t ++ [d], a < y)
    (matchPrefix : read w n = p ++ a :: t) :
    digit w n < d := by
  have high := tail d (by simp)
  apply lt_of_not_ge
  intro le
  have std := contains g.std g.active (by omega : 0 < d) le
  rw [matchPrefix,List.append_assoc,List.cons_append] at std
  exact c.no_delayed_hit f gt ins tail std

theorem Critical.after_hit {d : ℕ} (c : Critical (p ++ (b :: u) ++ a :: [d]))
    (f : Chain p a) (gt : a < b) (ins : ∀ x ∈ u, a ≤ x) (hi : a < d) :
    digit (p ++ [a+1]) 1 < d := by
  have pre : p ++ [b] <+: p ++ (b :: u) ++ a :: [d] := ⟨u ++ a :: [d],by simp⟩
  have g := Fan.lower_to (prefix_standard c.std pre) (Nat.succ_pos a) gt
  have lo := f.large
  have node : Node (p ++ [a+1]) :=
    ⟨g,single_append f.single (by omega),high_append (by omega)⟩
  exact Critical.exceeds (p ++ [a+1]) node (n := 1) (t := []) c f gt ins
    (by simpa using hi) (one g (by omega))

theorem Critical.delayed_two {t : Word} {d : ℕ}
    (c : Critical ([1] ++ (b :: u) ++ 2 :: (t ++ [d]))) (gt : 2 < b)
    (ins : ∀ x ∈ u, 2 ≤ x) (tail : ∀ y ∈ t ++ [d], 2 < y)
    (matchPrefix : geometric 2 n = 1 :: 2 :: t) : 2^(n+1) < d := by
  have base : Chain [1] 2 := .base ⟨by decide,by intro j l h;simp at h;omega⟩
  have h := Critical.exceeds [1,3] (seed_node 0) (n := n) c base gt ins tail
    ((seed_prefix 0 n).trans matchPrefix)
  rwa [seed_digit 0 n] at h

end Googology.Y.One.Spine
