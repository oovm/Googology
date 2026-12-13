import GoogologyProofs.Y.One.SpineFork

namespace Googology.Y.One.Spine

variable {p q u v w : Word} {a n k l c : ℕ}
variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}

/-- Cross a finite interval of visits backwards until the prefix first
fails to project through one bridge. -/
theorem TailChain.fork_at (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (first : AtContext x time tail a 0 q)
    (old : AtContext x time tail a k p) (kl : k ≤ l) (pre : v <+: tail l)
    (fixed : ∀ h ≥ k, w <+: tail h) (bad : ¬Standard (p ++ a :: v)) :
    ∃ m ≥ k, ∃ y u, AtContext x time tail a m y ∧ AtContext x time tail a (m+1) (y ++ u) ∧
      Runway y u a (y.length-q.length) ∧ Fork y u a w.length v := by
  have ne : w.length ≤ v.length := by
    by_contra! lt
    have sub := (shorter_prefix pre (fixed l kl) lt.le).trans (fixed k le_rfl)
    obtain ⟨z,e⟩ := sub
    exact bad (prefix_standard (old.head t seed) ⟨z,by simp [e]⟩)
  have sub := shorter_prefix (fixed l kl) pre ne
  have hi := fun y hy => chain.high l y (pre.mem hy)
  obtain ⟨z,ctx⟩ := chain.context l
  have std : Standard (z ++ a :: v) := by
    obtain ⟨s,e⟩ := pre
    exact prefix_standard (ctx.head t seed) ⟨s,by simp [e]⟩
  have le := prefix_le pre
  clear pre
  induction kl generalizing z with
  | refl => exact (bad (by rwa [old.unique ctx])).elim
  | @step m km ih =>
    obtain ⟨y,prev⟩ := chain.context m
    have pad := (chain.padding t seed lo first prev).1
    obtain ⟨u,rfl,h,right,_⟩ := chain.bridge t seed lo prev ctx pad
    have small := le.trans (chain.falls.antitone (Nat.le_succ m))
    by_cases valid : Standard (y ++ a :: v)
    · exact ih y prev valid small
    exact ⟨m,km,y,u,prev,ctx,h,h.fork (prev.head t seed) right small hi sub
      (fixed m km) std valid⟩

/-- The two reads agree through a permanently settled prefix.
The next digit need not itself be permanent. -/
theorem Cut.stable_fork (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 q) (c : ℕ) :
    ∃ m ≥ c, ∃ p u v b, AtContext x time tail a m p ∧ AtContext x time tail a (m+1) (p ++ u) ∧
      Runway p u a (p.length-q.length) ∧ StablePrefix tail v ∧ Fork p u a c (v ++ [b]) := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have big := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at big
    omega
  obtain ⟨w,len,h,fix⟩ := stable_length chain.falls c
  let k := max h c
  obtain ⟨y,old⟩ := chain.context k
  have point := cut.critical (time k)
  rw [show x (time k) = _ from old] at point
  have ready : Ready (y ++ [a] ++ tail k) := by simpa using point.left
  obtain ⟨l,kl,g⟩ := chain.gap ready
  have std := prefix_standard ready.choose (show y ++ [a] <+: y ++ [a] ++ tail k from ⟨_,rfl⟩)
  obtain ⟨v,b,pre,ok,bad⟩ := first_rejection std (g.no_standard chain.falls (le_refl l))
  have stay : StablePrefix tail v :=
    ⟨l,fun _ le => g.shared chain.falls le_rfl le ((show v <+: v ++ [b] from ⟨_,rfl⟩).trans pre) ok⟩
  obtain ⟨m,km,p,u,prev,next,run,fork⟩ := chain.fork_at cut.trace seed lo first old kl pre
    (w := w) (fun j kj => fix j ((le_max_left _ _).trans kj)) (by simpa using bad)
  rw [len] at fork
  exact ⟨m,(le_max_right _ _).trans km,p,u,v,b,prev,next,run,stay,fork⟩

end Googology.Y.One.Spine
