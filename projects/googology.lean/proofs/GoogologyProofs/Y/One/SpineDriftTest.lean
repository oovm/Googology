import GoogologyProofs.Y.One.SpineDrift

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ}

/-- The minimum recurrent settled digit can be strictly higher than
the first missing digit plus one. Keep both numbers in the test. -/
def RecurrentFloor (x : ℕ → Word) : Prop :=
  ∃ a m b l, 2 ≤ a ∧ Missing x a m ∧ a < b ∧ AboveFrom x b l ∧
    Often (Settles x b) ∧ (∃ j, Returns x j) ∧
    (∀ j, Returns x j → j < (x l).dropLast.length ∧ (initial (x l)).value j < b ∧
      Often (fun k => b+1 < tip (x k) ∧ ¬Plain (x k) ∧ RowScan.root (x k) = some j)) ∧
    ((∃ t, ∀ k ≥ t, a+2 < tip (x k)) ∨ Backtrack x a m)

theorem Cut.drift_or_floor (c : Cut x i r) : Drift x ∨ RecurrentFloor x := by
  rcases c.alternatives with ⟨a,m,lo,h⟩|grow
  · rcases c.floor_cases h.floor with d|⟨b,le,l,f,many⟩
    · exact .inl d
    have pos : 0 < b := by omega
    obtain ⟨j,_,ret⟩ := c.settled_recurrence pos f many
    right
    refine ⟨a,m,b,l,lo,h,le,f,many,⟨j,ret⟩,fun q hit => ?_,?_⟩
    · obtain ⟨bound,lt⟩ := c.root_band f many hit
      exact ⟨bound,lt,c.high_returns pos f many hit⟩
    by_cases low : Often (fun k => tip (x k) = a+2)
    · exact .inr (c.backtrack h low)
    unfold Often at low
    push Not at low
    obtain ⟨s,no⟩ := low
    exact .inl ⟨max s m,fun k hk => by
      have := (h k (by omega)).2.1
      have := no k (by omega)
      omega⟩
  · exact .inl (c.rising_drift grow)

theorem Drift.excludes_floor (d : Drift x) : ¬RecurrentFloor x := by
  rintro ⟨_,_,b,_,_,_,_,_,many,_⟩
  exact d.rare b many

def Candidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  Trace x i r ∧ (∀ k, frontier (x (k+1)).dropLast < r k) ∧
  (∀ k, ¬Erasable (x k)) ∧ (Drift x ∨ RecurrentFloor x)

theorem Cut.candidate (c : Cut x i r) : Candidate x i r :=
  ⟨c.trace,c.gate,fun k => (c.critical k).irreducible,c.drift_or_floor⟩

theorem drift_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ Candidate x i r := by
  refine ⟨fun wf ⟨n,x,i,r,z,h⟩ => no_trace.mp wf ⟨n,x,i,r,z,h.1⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.candidate⟩

theorem drift_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ Candidate x i r := by
  refine ⟨fun h ⟨x,i,r,z,t⟩ => (trace_iff _).mpr ⟨x,i,r,z,t.1⟩ ((seed_equiv 1).mp h).2,?_⟩
  intro h
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have d := c.critical 0
  rw [z] at d
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
     fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  have e := Critical.same_digit (p := [1]) (a := n+3) d four
  rw [e] at z
  exact h ⟨x,i,r,z,c.candidate⟩

end Googology.Y.One.Spine
