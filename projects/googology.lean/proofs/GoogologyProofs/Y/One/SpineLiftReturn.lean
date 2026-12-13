import GoogologyProofs.Y.One.SpineRecordThree

namespace Googology.Y.One.Spine

variable {w p s : Word} {n i j r : ℕ}

/-- In a one-extraction return to zero, every three has bottom
parent zero. The depth budget excludes even an intervening two. -/
theorem Node.three_parent (g : Node w) (plan : Profile w 0 1 0)
    (inside : i < w.length) (pos : 0 < i) (val : (initial w).value i = 3) :
    (initial w).parent i = some 0 := by
  have len : w.length = w.length-1+1 := by omega
  have bot := g.root_bottom len (plan.hit (legal g.std))
  have edge := (initial w).edge i 0 (bot pos (by omega : i ≤ w.length-1)).1
  let q := ((initial w).col i).parent 0
  change (initial w).parent i = some q at edge
  have small := (Layer.hit edge).2.2
  have zero := (anchored (legal g.std) len).pos 0 (Nat.zero_le _)
  have eq : q = 0 := by
    by_contra ne
    have := g.profile_bound plan (Nat.pos_of_ne_zero ne) ((Layer.hit edge).1.trans inside)
    omega
  rwa [eq] at edge

/-- The difference above a three cannot shrink. A second three
receives exactly the same addend on each new row. -/
theorem Node.three_compare (g : Node w) (plan : Profile w 0 1 0)
    (ip : 0 < i) (il : i < w.length-1) (iv : (initial w).value i = 3)
    (jp : 0 < j) (jl : j < w.length-1) :
    digit w i + (initial w).value j ≤ digit w j + 3 ∧
      ((initial w).value j = 3 → digit w i = digit w j) := by
  let m := initial w
  let n := w.length-1
  have len : w.length = n+1 := by unfold n;omega
  have bot := g.root_bottom len (plan.hit (legal g.std))
  have h := plan.zero_lift g
  have ei := g.three_parent plan (by omega) ip iv
  have ej : m.parent j = some ((m.col j).parent 0) := m.edge j 0 (bot jp jl.le).1
  have back := (Layer.hit ej).1
  have base := (anchored (legal g.std) len).pos 0 (Nat.zero_le _)
  have low (p) (hp : 0 < p) (bound : p ≤ (m.col j).parent 0) : m.value 0 < m.value p := by
    exact g.root_minimum (plan.hit (legal g.std)) hp (by omega)
  rw [g.lift_digit len h il.le,g.lift_digit len h jl.le]
  suffices ∀ r ≤ (m.col n).height, liftValue m n i r + m.value j ≤ liftValue m n j r + 3 ∧
      (m.value j = 3 → liftValue m n i r = liftValue m n j r) from this 0 (Nat.zero_le _)
  intro r hr
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [h.original bot il.le,h.original bot jl.le,ite_eq_right il.ne,ite_eq_right jl.ne]
    dsimp only [m,n] at *
    omega
  | of_succ r hr ih =>
    have lower := h.chain_le bot hr (back.trans jl).le (Nat.zero_le _) base low
    rw [h.sum bot il.le hr ei,h.sum bot jl.le hr ej]
    refine ⟨by dsimp only [m,n] at *;omega,fun eq => ?_⟩
    have zero := g.three_parent plan (by omega) jp eq
    have id : (m.col j).parent 0 = 0 := Option.some.inj (ej.symm.trans zero)
    rw [id,ih.2 eq]

theorem Node.read_segment (g : Node w) {B : ℕ}
    (high : ∀ j, i ≤ j → j < i+n → B < digit w j) :
    ∃ t : Word, read w (i+n) = read w i ++ t ∧ t.length = n ∧ ∀ y ∈ t, B < y := by
  induction n with
  | zero => exact ⟨[],by simp,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨t,eq,len,hi⟩ := ih (fun j l r => high j l (by omega))
    refine ⟨t ++ [digit w (i+n)],?_,by simp [len],List.forall_mem_append.mpr ⟨hi,?_⟩⟩
    · rw [← Nat.add_assoc,next g.std g.active,eq,List.append_assoc]
    simpa using high (i+n) (by omega) (by omega)

/-- Whole historical intervals with equal boundaries stay closed.
Only the lower bound on the intervening digits is needed. -/
theorem Node.three_return (g : Node w) (plan : Profile w 0 1 0)
    (pre : p ++ ((3 :: s) ++ [3]) <+: w.dropLast) (pos : 0 < p.length)
    (high : ∀ y ∈ s, 3 < y) :
    ∃ b : ℕ, ∃ t : Word,
      read w (p.length+1+s.length+1) = read w p.length ++ b :: (t ++ [b]) ∧
      t.length = s.length ∧ ∀ y ∈ t, b < y := by
  let e := p.length+1+s.length
  have len := pre.length_le
  simp only [List.length_dropLast,List.length_append,List.length_cons,List.length_nil] at len
  have stop : e < w.length-1 := by unfold e;omega
  have part := pre.trans (List.dropLast_prefix _)
  have start : (initial w).value p.length = 3 := by
    rw [prefix_value_eq part (by simp)]
    simp [initial]
  have last : (initial w).value e = 3 := by
    rw [prefix_value_eq part (by simp [e];omega)]
    rw [← List.append_assoc,show e = (p ++ 3 :: s).length by simp [e];omega]
    simp [initial]
  have cmp (j) (left : p.length+1 ≤ j) (right : j < e) :
      digit w p.length < digit w j := by
    have big : 3 < (initial w).value j := by
      have ix : j-(p ++ [3]).length < s.length := by simp [e] at *;omega
      have sub : (p ++ [3]) ++ s <+: w := (show (p ++ [3]) ++ s <+: p ++ ((3 :: s) ++ [3])
        from ⟨[3],by simp⟩).trans part
      rw [prefix_value_eq sub (by simp [e] at *;omega)]
      simp only [initial,List.getElem?_append_right (show (p ++ [3]).length ≤ j by simpa),
        List.getElem?_eq_getElem ix,Option.getD_some]
      exact high _ (List.getElem_mem ix)
    have bd := (g.three_compare plan pos (by omega) start (by omega) (right.trans stop)).1
    omega
  obtain ⟨t,eq,size,hi⟩ := g.read_segment (n := s.length) cmp
  have same := (g.three_compare plan pos (by omega) start (show 0 < e by unfold e;omega) stop).2 last
  refine ⟨_,t,?_,size,hi⟩
  rw [next g.std g.active,eq,next g.std g.active,show p.length+1+s.length = e from rfl,← same]
  simp

end Googology.Y.One.Spine
