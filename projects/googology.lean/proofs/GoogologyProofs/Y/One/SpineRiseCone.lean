import GoogologyProofs.Y.One.SpineRiseTransfer

namespace Googology.Y.One.Spine

variable {p u v w s : Word} {a b n c : ℕ}

theorem Runway.flat_cone (h : Runway p u a n) (left : Standard (p ++ a :: s))
    (right : Standard (p ++ u ++ a :: s)) (small : v ≤ s) (high : ∀ y ∈ v, a < y)
    (vs : w <+: v) (ss : w <+: s) (len : w.length = c) (flat : FlatBefore v c n)
    (long : Standard (p ++ u ++ a :: v)) : Standard (p ++ a :: v) := by
  by_cases sub : v <+: s
  · obtain ⟨t,rfl⟩ := sub
    exact prefix_standard left ⟨t,by simp⟩
  obtain ⟨z,b,d,t,rfl,⟨rest,eq⟩,lt,span⟩ := first_lower small vs ss sub
  rw [List.forall_mem_append,List.forall_mem_cons] at high
  have down {q : Word} (g : Standard (q ++ a :: s)) :
      Standard (q ++ (a :: z) ++ [b+1]) := by
    have pre : q ++ (a :: z) ++ [d] <+: q ++ a :: s := ⟨rest,by simp [← eq]⟩
    exact Fan.lower_to (prefix_standard g pre) (Nat.succ_pos _) lt
  exact h.flat_below (down left) (down right) high.2.1 high.1 high.2.2 (by omega) flat long

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {k l : ℕ} {q : Word}

/-- The bound concerns only isolated runs above a digit, and the
prefix v itself can have arbitrary length. -/
theorem TailChain.flat_project (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (kl : k ≤ l) (pre : v <+: tail l)
    (fixed : ∀ h ≥ k, w <+: tail h) (len : w.length = c) (flat : FlatBefore v c b) :
    Standard (p ++ a :: v) := by
  by_cases small : v.length ≤ c
  · obtain ⟨z,eq⟩ := (shorter_prefix pre (fixed l kl) (by omega)).trans (fixed k le_rfl)
    exact prefix_standard (old.head t seed) ⟨z,by simp [eq]⟩
  have sub := shorter_prefix (fixed l kl) pre (by omega)
  have hi := fun y hy => chain.high l y (pre.mem hy)
  have aux (m : ℕ) (km : k ≤ m) (z : Word) (ctx : AtContext x time tail a m z) :
      Pad z a b ∧ (v ≤ tail m → Standard (z ++ a :: v) → Standard (p ++ a :: v)) := by
    induction km generalizing z with
    | refl =>
      rw [ctx.unique old]
      exact ⟨pad,fun _ h => h⟩
    | @step j kj ih =>
      obtain ⟨q,prev⟩ := chain.context j
      obtain ⟨pad',transfer⟩ := ih q prev
      obtain ⟨u,rfl,h,right,more⟩ := chain.bridge t seed lo prev ctx pad'
      refine ⟨more.shrink (by omega),fun le valid => ?_⟩
      have bound := le.trans (chain.falls.antitone (Nat.le_succ j))
      exact transfer bound (h.flat_cone (prev.head t seed) right bound hi sub (fixed j kj) len flat valid)
  obtain ⟨q,ctx⟩ := chain.context l
  apply (aux l kl q ctx).2 (prefix_le pre)
  obtain ⟨z,eq⟩ := pre
  exact prefix_standard (ctx.head t seed) ⟨z,by simp [eq]⟩

end Googology.Y.One.Spine
