import GoogologyProofs.Y.One.SpineFollow

namespace Googology.Y.One.Spine

variable {w v u p q : Word} {j b a n m l k : ℕ}

/-- Inside a positive read, only its first new position can be raised.
In that case raising by one recovers the actual source. -/
theorem Node.raised_read (g : Node w) (pos : 0 < j) (eq : read w j = v ++ [b])
    (std : Standard (v ++ [b+1])) : w = v ++ [b+1] := by
  cases j with
  | zero => omega
  | succ j =>
    rw [next g.std g.active] at eq
    have same := List.singleton_inj.mp (List.append_inj_right' eq (by simp))
    subst b
    have pre := List.append_cancel_right eq
    subst v
    cases j with
    | zero =>
      rw [zero g.std g.active,g.digit_zero_eq]
      exact word_tip g
    | succ j => exact (Nat.not_succ_le_self _ (maximal g.std g.active (Nat.succ_pos j) std)).elim

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}

/-- A test of standardness recovers the exact instruction boundary
in a finite trace, without choosing or replaying a different path. -/
theorem Trace.raised_iff (t : Trace x i r) (seed : x 0 = [1,n+3])
    (ml : m ≤ l) (start : (x m).dropLast.length ≤ v.length)
    (last : v ++ [b] <+: (x l).dropLast) :
    Standard (v ++ [b+1]) ↔ ∃ h, m ≤ h ∧ h < l ∧ x h = v ++ [b+1] := by
  constructor
  · intro std
    obtain ⟨h,j,mh,hl,pos,_,eq⟩ := t.read_to seed ml (by simpa using start) last
    exact ⟨h,mh,hl,(t.node seed h).raised_read pos eq std⟩
  rintro ⟨h,_,_,eq⟩
  rw [← eq]
  exact (t.node seed h).std

/-- The stored tail is a sharp upper bound throughout the next copy,
including when the instruction emitted several whole blocks. -/
theorem AtContext.copy_cap (ctx : AtContext x time tail a (m+1) q)
    (chain : TailChain x a time tail) (t : Trace x i r) (seed : x 0 = [1,n+3])
    (pos : 0 < a) (pre : u ++ [b] <+: tail m) :
    ¬ Standard (q ++ (a :: u) ++ [b+1]) := by
  obtain ⟨p,old⟩ := chain.context m
  obtain ⟨d,rfl⟩ := chain.blocks t seed pos old ctx
  have g := old.node t seed
  let w := p ++ (a :: tail m) ++ [a+1]
  let v := p ++ Prime.copies (a :: tail m) d ++ a :: u
  have out := plain_output pos (chain.high m) p (d+1)
  rw [Prime.copies_succ,← List.append_assoc] at out
  obtain ⟨z,ez⟩ := pre
  have sub : v ++ [b] <+: p ++ Prime.copies (a :: tail m) d ++ a :: tail m :=
    ⟨z,by unfold v;rw [List.append_assoc,List.append_assoc (p ++ _),List.cons_append,← List.append_assoc u,ez]⟩
  have long : w.length ≤ v.length := by
    simp only [v,w,List.length_append,List.length_cons,List.length_nil,block_size];omega
  let j := (v.length+1) - (w.length-1)
  have len : w.length-1+j = (v ++ [b]).length := by
    have e : (v ++ [b]).length = v.length+1 := List.length_append
    rw [e];unfold j;omega
  have readEq : read w j = v ++ [b] := by
    rw [agree g.std g.active out (len.le.trans sub.length_le),len]
    obtain ⟨s,es⟩ := sub
    rw [← es,List.take_left]
  intro raised
  have eq := g.raised_read (by unfold j;omega)
    readEq raised
  have size : w.length = (v ++ [b+1]).length := congrArg List.length eq
  have e : (v ++ [b+1]).length = v.length+1 := List.length_append
  rw [e] at size
  omega

end Googology.Y.One.Spine
