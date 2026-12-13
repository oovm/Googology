import GoogologyProofs.Y.One.SpineErase

namespace Googology.Y.One.Spine

/-- A certificate contains only finite words and a generation proof.
It requires no information about which states terminate. -/
def Erasable (w : Word) : Prop :=
  ∃ (p u s : Word) (a : ℕ), w = p ++ u ++ a :: s ∧ Chain p a ∧
    (∀ x ∈ u, a ≤ x) ∧ (∀ y ∈ s, a < y) ∧ p ++ a :: s < w ∧ Standard (p ++ a :: s)

def pruned : VM Word (ℕ × ℕ) where
  exec w i v := machine.exec w i v ∧ frontier v.dropLast < i.2 ∧ ¬Erasable v

variable {w v : Word} {x : ℕ → Word} {i r : ℕ → ℕ} {n : ℕ}

theorem Critical.irreducible (c : Critical w) : ¬Erasable w := by
  rintro ⟨p,u,s,a,rfl,f,ins,tail,lt,g⟩
  exact c.no_erase f ins tail lt g

theorem Cut.step (c : Cut x i r) (k : ℕ) : pruned.Step (x (k+1)) (x k) :=
  ⟨(i k,r k),c.trace k,c.gate k,(c.critical (k+1)).irreducible⟩

theorem Cut.inaccessible (c : Cut x i r) (k : ℕ) : ¬Acc pruned.Step (x k) := by
  intro a
  suffices ∀ v, Acc pruned.Step v → ∀ j, x j = v → False from this _ a k rfl
  intro v h
  induction h with
  | intro v _ ih =>
    rintro j rfl
    exact ih _ (c.step j) (j+1) rfl

theorem pruned_of_acc (h : Acc machine.Step w) : Acc pruned.Step w := by
  induction h with
  | intro w _ ih =>
    constructor
    rintro v ⟨j,e,_⟩
    exact ih v ⟨j,e⟩

theorem pruned_global : program.Terminates ↔ ∀ n : ℕ, Acc pruned.Step [1,n+4] := by
  refine ⟨fun wf n => pruned_of_acc (global.mp wf (n+1)),fun h => cut_criterion.mpr ?_⟩
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  apply c.inaccessible 0
  rw [z]
  cases n with
  | zero => exact pruned_of_acc three
  | succ n => exact h n

theorem pruned_four : Acc program.Step (One.seed 2) ↔ Acc pruned.Step [1,4] := by
  refine ⟨fun h => pruned_of_acc ((seed_equiv 1).mp h).2,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have d := c.critical 0
  rw [z] at d
  cases n with
  | zero => exact d.fails ⟨_,three_accessible⟩
  | succ n =>
    cases n with
    | zero => exact c.inaccessible 0 (by rw [z];exact h)
    | succ n =>
      have low := d.below
      rw [seed_read] at low
      have le : [1,4] ≤ [1,n+2+2] := by
        cases n with
        | zero => exact le_rfl
        | succ m => exact le_of_lt (List.Lex.cons (.rel (by omega)))
      exact bad ((ready_iff (One.seed 2).property).mp (ready_le low (seed_node 1).std le))

/-- The raw trace test does not mention Critical, Ready, or a rank. -/
theorem pruned_criterion : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ Trace x i r ∧
      (∀ k, frontier (x (k+1)).dropLast < r k) ∧ (∀ k, ¬Erasable (x k)) := by
  refine ⟨fun wf ⟨n,x,i,r,z,t,_⟩ => no_trace.mp wf ⟨n,x,i,r,z,t⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.trace,c.gate,fun k => (c.critical k).irreducible⟩

theorem strict_pruning :
    gaps.Step [1,3,3] [1,4] ∧ gaps.Step [1,3,2,4] [1,3,3] ∧
    ¬pruned.Step [1,3,2,4] [1,3,3] := by
  have s := seed_node 1
  have e : machine.exec [1,4] (1,3) [1,3,3] := by
    change 0 < 1 ∧ 2 < 3 ∧ 3 ≤ digit [1,4] 1 ∧ [1,3,3] = read [1,4] 1 ++ [3]
    rw [seed_digit 1 1,seed_read 1]
    decide
  have g := s.child (show machine.Step [1,3,3] [1,4] from ⟨_,e⟩)
  have eq : read [1,3,3] 1 = [1,3,2] := one (w := [1,3]) (a := 2) g.std (by decide)
  have bound : 4 ≤ digit [1,3,3] 1 := by
    apply maximal g.std g.active (by decide)
    rw [eq]
    exact Period.start
  have t : machine.exec [1,3,3] (1,4) [1,3,2,4] :=
    ⟨by decide,by decide,bound,by change [1,3,2,4] = read [1,3,3] 1 ++ [4];rw [eq];rfl⟩
  refine ⟨⟨_,(gaps_exec s e).mpr (by decide)⟩,⟨_,(gaps_exec g t).mpr (by decide)⟩,?_⟩
  rintro ⟨_,_,_,no⟩
  have std := standard (seed_node 0).std (seed_node 0).active 2
  rw [seed_prefix 0 2] at std
  exact no ⟨[1],[3],[4],2,rfl,.base ⟨by decide,by intro j l h;simp at h;omega⟩,
    by simp,by simp,by decide,std⟩

end Googology.Y.One.Spine
