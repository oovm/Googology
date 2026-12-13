import GoogologyProofs.Y.One.SpineWindowTest

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {p s v w : Word} {a b d n : ℕ}

theorem block_size (s : Word) (d : ℕ) : (copies s d).length = s.length + d*s.length := by
  induction d with
  | zero => simp [copies]
  | succ d ih => rw [copies_succ,List.length_append,ih,Nat.succ_mul,Nat.add_assoc]

/-- The index counts additional settled columns, excluding the old block.
Its remainder selects a non-marker in a fresh copy. -/
theorem floor_offset (pos : 0 < a) (hi : ∀ y ∈ s, a < y)
    (g : Node (p ++ (a :: s) ++ [a+1]))
    (run : machine.exec (p ++ (a :: s) ++ [a+1]) (n,b) v) (large : a < b) :
    ∃ d : ℕ, ∃ u : Word, ∃ y : ℕ,
      u ++ [y] <+: s ∧ b ≤ y ∧
      n = d*(s.length+1)+(u.length+1) ∧ n % (s.length+1) = u.length+1 ∧
      v = p ++ copies (a :: s) d ++ a :: (u ++ [b]) := by
  let w := p ++ (a :: s) ++ [a+1]
  have bound : b ≤ digit w n := run.2.2.1
  have out : v = read w n ++ [b] := run.2.2.2
  obtain ⟨z,step,pre,_⟩ := observed g.std g.active (n+1)
  have eq := step.2
  rw [plain_output pos hi] at eq
  obtain rfl := Option.some.inj eq.symm
  rw [next g.std g.active] at pre
  have size : (read w n).length = (p ++ (a :: s)).length+n := by
    rw [length g.std g.active];simp
  obtain ⟨d,t,e,r,tail⟩ := locate_copy pre (by rw [size];omega)
  change read w n = _ at e
  change (t ++ [digit w n]) ++ r = a :: s at tail
  cases t with
  | nil =>
    have bad : digit w n = a := (List.cons.inj tail).1
    omega
  | cons c u =>
    obtain ⟨rfl,key⟩ := List.cons.inj tail
    have sub : u ++ [digit w n] <+: s := ⟨r,key⟩
    have len := sub.length_le
    rw [List.length_append,List.length_singleton] at len
    rw [e,List.length_append,List.length_append,block_size] at size
    simp only [List.length_append,List.length_cons] at size
    have index : n = d*(s.length+1)+(u.length+1) := by omega
    refine ⟨d,u,_,sub,bound,index,?_,?_⟩
    · rw [index,Nat.mul_comm d,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    · rw [out,e,List.append_assoc (p ++ copies (c :: s) d),List.cons_append]

theorem marker_unique {u : Word} (eq : p ++ a :: s = u ++ a :: v)
    (hs : ∀ y ∈ s, a < y) (hv : ∀ y ∈ v, a < y) : s = v := by
  have short {p q s v : Word} (e : p ++ a :: s = q ++ a :: v)
      (h : ∀ y ∈ s, a < y) : q.length ≤ p.length := by
    by_contra! l
    have qv : (initial (q ++ a :: v)).value q.length = a := by simp [initial]
    rw [← e] at qv
    exact (Insert.above h l (by rw [e];simp)).ne qv.symm
  have same := le_antisymm (short eq.symm hv) (short eq hs)
  have left : p = u := by
    have h := congrArg (List.take p.length) eq
    rw [List.take_left,same,List.take_left] at h
    exact h
  rw [left] at eq
  exact (List.cons.inj (List.append_cancel_left eq)).2

theorem AtFloor.unique (h : AtFloor w a s) (g : AtFloor w a v) : s = v := by
  obtain ⟨p,e,hs⟩ := h
  obtain ⟨u,f,hv⟩ := g
  exact marker_unique (List.append_cancel_right (e.symm.trans f)) hs hv

end Googology.Y.One.Spine
