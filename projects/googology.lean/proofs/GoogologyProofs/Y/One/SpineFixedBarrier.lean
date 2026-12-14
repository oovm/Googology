import GoogologyProofs.Y.One.SpineThreeExcursion

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k : ℕ} {p f : Word}

/-- 每个旧上下文都有一个固定的拒绝。被拒绝的位置的逃逸幅度至少是
自第零次访问以来累积的历史长度
加上从当前访问起所有偏移的最小值。 -/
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

/-- 原始轨迹上的二分法没有为移动的溢出留下分支，
无论与缺失层级的距离如何。 -/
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
