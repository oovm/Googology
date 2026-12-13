import GoogologyProofs.Y.One.SpineProgress

namespace Googology.Y.One.Spine

variable {a n : ℕ} {w v u : Word} {x : ℕ → Word} {i b : ℕ → ℕ}

theorem fold_rise (high : ∀ y ∈ u, a ≤ y) (hit : a ∈ u) :
    a < u.foldl advance a := by
  induction u with
  | nil => contradiction
  | cons y u ih =>
    rw [List.forall_mem_cons] at high
    rw [List.foldl_cons,advance]
    split
    next le =>
      have eq := le_antisymm le high.1
      rw [eq]
      exact fold_floor le_rfl (fun x m => Nat.succ_le_succ (high.2 x m))
    next gt =>
      exact ih high.2 ((List.mem_cons.mp hit).resolve_left (by omega))

theorem frontier_flat (g : Node w) (e : machine.Step v w) (h : Prime.Single w.dropLast)
    (gap : frontier w.dropLast < tip w) (flat : frontier v.dropLast = frontier w.dropLast) :
    frontier w.dropLast + 1 < tip w ∧
      ∃ u : Word, w.dropLast ++ u = v.dropLast ∧ ∀ y ∈ u, frontier w.dropLast < y := by
  have rise := (frontier_step g e h gap).2
  refine ⟨by by_contra! le;have := rise (by omega);omega,?_⟩
  obtain ⟨u,eq⟩ := g.keeps e
  have hi := (frontier_chain h).floor g e gap eq
  refine ⟨u,eq,fun y m => lt_of_le_of_ne (hi y m) ?_⟩
  intro id
  have r := fold_rise hi (id.symm ▸ m)
  rw [← frontier_append h.1,eq,flat] at r
  exact lt_irrefl _ r

theorem fixed_or_unbounded (f : ℕ → ℕ) (mono : Monotone f) :
    (∃ m, ∀ k ≥ m, f k = f m) ∨ (∀ a, ∃ m, ∀ k ≥ m, a < f k) := by
  by_cases grow : ∀ a, ∃ k, a < f k
  · right
    intro a
    obtain ⟨m,h⟩ := grow a
    exact ⟨m,fun k l => h.trans_le (mono l)⟩
  push Not at grow
  left
  obtain ⟨a,hi⟩ := grow
  induction a with
  | zero => exact ⟨0,fun k l => by have := hi k;have := hi 0;omega⟩
  | succ a ih =>
    by_cases top : ∃ k, f k = a+1
    · obtain ⟨m,h⟩ := top
      exact ⟨m,fun k l => le_antisymm ((hi k).trans_eq h.symm) (mono l)⟩
    exact ih (fun k => by have := hi k;have ne : f k ≠ a+1 := fun e => top ⟨k,e⟩;omega)

/-- In the bounded case the same digit is absent from every newly
settled block, even between two successive choices of the trace. -/
def Missing (x : ℕ → Word) (a m : ℕ) := ∀ k ≥ m,
  frontier (x k).dropLast = a ∧ a+1 < tip (x k) ∧
  ∃ u : Word, (x k).dropLast ++ u = (x (k+1)).dropLast ∧ ∀ y ∈ u, a < y

theorem Trace.alternatives (t : Trace x i b) (z : x 0 = [1,n+3])
    (gate : ∀ k, frontier (x (k+1)).dropLast < b k) :
    (∃ a m, 2 ≤ a ∧ Missing x a m) ∨
      (∀ a, ∃ m, ∀ k ≥ m, a < frontier (x k).dropLast) := by
  rcases fixed_or_unbounded _ (t.frontier_mono z gate) with ⟨m,h⟩|unbounded
  · left
    have base := t.frontier_mono z gate (Nat.zero_le m)
    change frontier (x 0).dropLast ≤ frontier (x m).dropLast at base
    rw [z] at base
    refine ⟨frontier (x m).dropLast,m+1,base,?_⟩
    rintro (_|k) l
    · omega
    have curr : frontier (x (k+1)).dropLast = frontier (x m).dropLast := h _ (by omega)
    have next : frontier (x (k+2)).dropLast = frontier (x m).dropLast := h _ (by omega)
    have single : Prime.Single (x (k+1)).dropLast := by
      rw [(t k).2.2.2,List.dropLast_concat]
      exact (t.node z k).single_read (t k).1
    have lt : frontier (x (k+1)).dropLast < tip (x (k+1)) := by
      have eq : tip (x (k+1)) = b k := by rw [(t k).2.2.2,tip_end]
      rw [eq];exact gate k
    have r := frontier_flat (t.node z (k+1)) (t.step (k+1)) single lt (next.trans curr.symm)
    rw [curr] at r
    exact ⟨curr,r⟩
  · exact .inr unbounded

theorem split_criterion : program.Terminates ↔
    (¬ ∃ n : ℕ, ∃ x i b, x 0 = [1,n+3] ∧ Trace x i b ∧ ∃ a m, 2 ≤ a ∧ Missing x a m) ∧
    (¬ ∃ n : ℕ, ∃ x i b, x 0 = [1,n+3] ∧ Trace x i b ∧
      ∀ a, ∃ m, ∀ k ≥ m, a < frontier (x k).dropLast) := by
  constructor
  · intro wf
    constructor <;> rintro ⟨n,x,i,b,z,t,_⟩ <;> exact no_trace.mp wf ⟨n,x,i,b,z,t⟩
  · rintro ⟨fixed,grow⟩
    apply frontier_criterion.mpr
    rintro ⟨n,x,i,b,z,t,gate⟩
    rcases t.alternatives z gate with h|h
    · exact fixed ⟨n,x,i,b,z,t,h⟩
    · exact grow ⟨n,x,i,b,z,t,h⟩

end Googology.Y.One.Spine
