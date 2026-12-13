import GoogologyProofs.Y.One.SpineAnchor

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {p s w : Word} {m a j k : ℕ}

theorem Plain.root_value (g : Node w) (pl : Plain w) (hit : RowScan.root w = some j) :
    (initial w).value j + 1 = tip w := by
  obtain ⟨p,b,t,pos,hi,rfl⟩ := pl
  let n := (p ++ b :: t).length
  have lenW : (p ++ (b :: t) ++ [b+1]).length = n+1 := by
    rw [List.length_append,List.length_singleton]
  have live := g.active
  unfold Active at live
  rw [lenW,Nat.add_sub_cancel] at live
  obtain ⟨q,e,lt,out⟩ := RowScan.active (legal g.std) lenW live
  have idq : q = j := Option.some.inj (e.symm.trans hit)
  subst q
  obtain ⟨v,f,len⟩ := out 1
  rw [plain_output pos hi] at f
  obtain rfl := Option.some.inj f.symm
  simp only [n,Prime.copies,List.length_append,List.length_cons,one_mul] at len lt
  have id : j = p.length := by omega
  rw [id,tip_end]
  simp [initial]

theorem Cut.late_plain (c : Cut x i r) (h : Missing x a m)
    (seen : ∃ t : Word, (x m).dropLast ++ t = (x k).dropLast ∧ a+1 ∈ t)
    (le : m ≤ k) (low : tip (x k) = a+2) : Plain (x k) := by
  obtain ⟨v,e,bound⟩ := h.floor.extend le
  obtain ⟨w,f,mem⟩ := seen
  obtain rfl := List.append_cancel_left (e.trans f.symm)
  obtain ⟨u,t,rfl,miss⟩ := last_mark mem
  rw [List.forall_mem_append,List.forall_mem_cons] at bound
  refine ⟨(x m).dropLast ++ u,a+1,t,by omega,?_,?_⟩
  · exact fun y hy => lt_of_le_of_ne (bound.2.2 y hy) (by rintro rfl;contradiction)
  rw [List.append_assoc (x m).dropLast u,e,← low]
  exact word_tip (c.critical k).toNode

def Backtrack (x : ℕ → Word) (a m : ℕ) : Prop :=
  ∃ p s : Word, (x m).dropLast = p ++ (a-1) :: s ∧ (∀ y ∈ s, a < y) ∧
    Often (fun k => tip (x k) = a+2 ∧ Plain (x k)) ∧
    Often (fun k => a+2 < tip (x k) ∧ ¬Plain (x k) ∧ RowScan.root (x k) = some p.length)

theorem Cut.backtrack (c : Cut x i r) (h : Missing x a m)
    (many : Often (fun k => tip (x k) = a+2)) : Backtrack x a m := by
  obtain ⟨p,s,form,high,roots⟩ := c.anchor_recurrence h many
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨l,lo,low⟩ := many m
  have fixed := (c.critical l).toNode.settle (c.trace.step l)
  rw [low,show a+2-1 = a+1 by omega] at fixed
  have plain (k : ℕ) (le : l+1 ≤ k) (eq : tip (x k) = a+2) : Plain (x k) := by
    obtain ⟨u,eu⟩ := c.trace.keep z lo
    obtain ⟨v,ev⟩ := fixed.trans (c.trace.keep z le)
    exact c.late_plain h ⟨u ++ [a+1] ++ v,by rw [← List.append_assoc,← List.append_assoc,eu,ev],
      by simp⟩ (by omega) eq
  refine ⟨p,s,form,high,?_,?_⟩
  · intro b
    obtain ⟨k,le,eq⟩ := many (max b (l+1))
    exact ⟨k,by omega,eq,plain k (by omega) eq⟩
  intro b
  obtain ⟨k,le,hit⟩ := roots (max b (l+1))
  have pre := (c.trace.keep z (show m ≤ k by omega)).trans (List.dropLast_prefix _)
  rw [form] at pre
  have val : (initial (x k)).value p.length = a-1 := by
    rw [prefix_value_eq pre (by simp)];simp [initial]
  have large := (h k (by omega)).2.1
  have noncopy : ¬Plain (x k) := by
    intro pl
    have e := pl.root_value (c.critical k).toNode hit
    omega
  have ne : tip (x k) ≠ a+2 := fun eq => noncopy (plain k (by omega) eq)
  exact ⟨k,by omega,by omega,noncopy,hit⟩

/-- All three remaining trace tests concern the digit VM and its original
root search. No accessibility oracle occurs in the counterexample. -/
theorem root_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ Trace x i r ∧
      (∀ k, frontier (x (k+1)).dropLast < r k) ∧ (∀ k, ¬Erasable (x k)) ∧
      ((∀ a, ∃ m, ∀ k ≥ m, a < frontier (x k).dropLast) ∨
       ∃ a m, 2 ≤ a ∧ Missing x a m ∧
         ((∃ l, ∀ k ≥ l, a+2 < tip (x k)) ∨ Backtrack x a m)) := by
  refine ⟨fun wf ⟨n,x,i,r,z,t,_⟩ => no_trace.mp wf ⟨n,x,i,r,z,t⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  apply h
  refine ⟨n,x,i,r,z,c.trace,c.gate,fun k => (c.critical k).irreducible,?_⟩
  rcases c.alternatives with ⟨a,m,lo,f⟩|grow
  · refine .inr ⟨a,m,lo,f,?_⟩
    by_cases many : Often (fun k => tip (x k) = a+2)
    · exact .inr (c.backtrack f many)
    unfold Often at many
    push Not at many
    obtain ⟨l,no⟩ := many
    exact .inl ⟨max l m,fun k le => by
      have := no k (by omega)
      have := (f k (by omega)).2.1
      omega⟩
  · exact .inl grow

end Googology.Y.One.Spine
