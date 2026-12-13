import GoogologyProofs.Y.One.TreeUnit

namespace Googology.Y.One.Suffix
open Spine
variable {s t : Word} {a b : ℕ}

theorem discard (h : Tail (s ++ [a])) : machine.Step s (s ++ [a]) := by
  have ha : 2 < a := h a (by simp)
  rcases (show 3 ≤ a by omega).eq_or_lt with rfl|big
  · exact ⟨0,.inl ⟨rfl,rfl⟩⟩
  refine ⟨0,.inr ⟨by rw [tip_end];exact big,?_⟩⟩
  rw [One.zero h.legal (by simp),show 1 :: 2 :: (s ++ [a]) = (1 :: 2 :: s) ++ [a] from rfl,
    List.dropLast_concat]

theorem trim (h : Tail t) (pre : s <+: t) : Relation.ReflTransGen machine.Step s t := by
  obtain ⟨u,rfl⟩ := pre
  induction u using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton u x ih =>
    rw [← List.append_assoc] at h ⊢
    exact .tail (ih fun a e => h a (List.mem_append_left _ e)) (discard h)

/-- An actual positive expansion lowers the first new cell by one.
Popping the excess cells leaves the requested predecessor. -/
theorem decrement (h : Tail s) (pos : 2 < a) : machine.Steps (s ++ [a]) (s ++ [a+1]) := by
  have t : Tail (s ++ [a+1]) := List.forall_mem_append.mpr ⟨h,by simp;omega⟩
  have big : 3 < tip (s ++ [a+1]) := by rw [tip_end];omega
  obtain ⟨v,g,run,_⟩ := exposed t big 1
  have e : machine.Step v (s ++ [a+1]) := ⟨1,.inr ⟨big,run⟩⟩
  have pre := unchanged t.legal (show raw.Step (1 :: 2 :: v) (1 :: 2 :: (s ++ [a+1])) from
    ⟨1,by simp,run⟩)
  rw [show 1 :: 2 :: (s ++ [a+1]) = (1 :: 2 :: s) ++ [a+1] from rfl,List.dropLast_concat,
    List.cons_prefix_cons,List.cons_prefix_cons] at pre
  have last : (initial (1 :: 2 :: (s ++ [a+1]))).value (s.length+2) = a+1 := by simp [initial]
  obtain ⟨length,first⟩ := TreeSum.write t.legal (show (1 :: 2 :: (s ++ [a+1])).length =
    s.length+2+1 by simp) (by omega) (Nat.succ_pos 0) run
  refine Relation.TransGen.tail' (trim g ?_) e
  obtain ⟨u,eq⟩ := pre.2.2
  cases u with
  | nil => simp [← eq] at length
  | cons x u =>
    have val : (initial (1 :: 2 :: v)).value (s.length+2) = x := by simp [← eq,initial]
    obtain rfl : x = a := by omega
    exact ⟨u,by rw [← eq,List.append_assoc];rfl⟩

theorem lower_last (h : Tail s) (pos : 2 < a) (lt : a < b) :
    machine.Steps (s ++ [a]) (s ++ [b]) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases (show a ≤ b by omega).eq_or_lt with rfl|l
    · exact decrement h pos
    · exact (ih l).trans (decrement h (by omega))

end Googology.Y.One.Suffix

namespace Googology.Y.One.Address
open Spine
open SharedRoot (rows)

/-- Keep all but the final column of branch d from the two-call state. -/
def base (d : ℕ) : Word := (List.range (d*2)).map fun i => SharedRoot.digit 1 2 (i+1)
def slot (d i : ℕ) := base d ++ [2^(1+i)+1]
def args (s : Word) := Pitch.decode (1 :: 2 :: s)

theorem branch (d : ℕ) : Suffix.machine.exec [5,5] d (slot d (d+1)) := by
  refine .inr ⟨by decide,?_⟩
  have e : instruction [1,2,5,5] d = some (1 :: rows 1 2 d) := SharedRoot.five 1 d
  rw [e,rows,show 2+d*2 = (d*2+1)+1 by omega,List.range_succ,List.map_append,
    List.map_singleton,List.range_succ_eq_map,List.map_cons,List.map_map]
  have last : SharedRoot.digit 1 2 (d*2+1) = 2^(1+(d+1))+1 := by
    rw [SharedRoot.digit,ite_eq_right (by omega),show (d*2+1)/2 = d by omega,Nat.add_assoc]
  rw [last]
  rfl

theorem tail (d : ℕ) : Tail (base d) := by
  obtain ⟨v,t,e,_⟩ := Suffix.exposed (s := [5,5]) (by simp [Tail]) (by decide) d
  obtain rfl : v = slot d (d+1) := SharedRoot.unique (by decide) (.inr ⟨by decide,e⟩) (branch d)
  exact fun a h => t a (List.mem_append_left _ h)

variable {i k d : ℕ}

theorem ordered (d : ℕ) (lt : i < k) : Suffix.machine.Steps (slot d i) (slot d k) := by
  have pos : 1 < 2^(1+i) := one_lt_pow₀ (by decide) (by omega)
  exact Suffix.lower_last (tail d) (by omega) (Nat.succ_lt_succ (Nat.pow_lt_pow_right
    (by decide) (by omega)))

theorem reachable (le : i ≤ d) : Suffix.machine.Steps (slot d i) [5,5] :=
  (ordered d (show i < d+1 by omega)).tail ⟨d,branch d⟩

end Googology.Y.One.Address
