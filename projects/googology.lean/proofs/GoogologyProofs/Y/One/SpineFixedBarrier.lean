import GoogologyProofs.Y.One.SpineThreeExcursion

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k : ℕ} {p f : Word}

/-- Each old context has a fixed rejection. The rejected position
escapes by at least the length of the history accumulated since visit zero
plus the minimum of all offsets from the present visit onwards. -/
theorem Cut.barrier_escape (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (old : AtContext x time tail a k p) :
    ∃ u y h M, Barrier (p ++ [a]) tail u y h ∧ FutureMinimum i time tail k M ∧
      k ≤ p.length - f.length ∧ M + (p.length - f.length) ≤ u.length := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big
    omega
  obtain ⟨pad,grow⟩ := chain.padding cut.trace seed lo first old
  obtain ⟨u,y,h,bar⟩ := cut.fixed_barrier chain old
  obtain ⟨M,minimum⟩ := future_minimum i time tail k
  have len := chain.fixed_bound cut.trace seed lo old pad minimum bar
  exact ⟨u,y,h,M,bar,minimum,by omega,by omega⟩

/-- The dichotomy on the original trace has no branch for moving
overflow, regardless of the distance from the missing level. -/
theorem Cut.drift_or_barriers (cut : Cut x i r) :
    Drift x ∨ ∃ a ≥ 2, ∃ time tail f, TailChain x a time tail ∧
      AtContext x time tail a 0 f ∧
      ∀ k p, AtContext x time tail a k p →
        ∃ u y h M, Barrier (p ++ [a]) tail u y h ∧ FutureMinimum i time tail k M ∧
          k ≤ p.length - f.length ∧ M + (p.length - f.length) ≤ u.length := by
  by_cases grow : Drift x
  · exact .inl grow
  obtain ⟨n,seed⟩ := cut.seed
  obtain ⟨a,lo,_,above,many⟩ := cut.trace.recurrent_minimum seed grow
  obtain ⟨time,tail,_,chain⟩ := cut.trace.floor_visits seed (by omega) above many
  obtain ⟨f,first⟩ := chain.context 0
  exact .inr ⟨a,lo,time,tail,f,chain,first,fun _ _ ctx => cut.barrier_escape chain first ctx⟩

end Googology.Y.One.Spine
