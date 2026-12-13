import GoogologyProofs.Y.One.SpineChangedMarker

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b c k l h : ℕ} {u w p q s v : Word}

/-- From any raised stable digit at or beyond the floor, any longer
admitted raised prefix is reachable without returning to that floor. -/
theorem StableFloor.connect (floor : StableFloor tail b c) (lo : 1 < b)
    (past : c ≤ u.length) (st : StablePrefix tail (u ++ [b]))
    (g : Node (p ++ (a :: u) ++ [b+1])) {d : ℕ} (big : 0 < d)
    (next : StablePrefix tail (w ++ [d-1])) (long : u.length < w.length)
    (std : Standard (p ++ (a :: w) ++ [d])) :
    AboveSteps b (p ++ (a :: w) ++ [d]) (p ++ (a :: u) ++ [b+1]) := by
  obtain ⟨z,eq⟩ := st.compare (next.sub (show w <+: w ++ [d-1] from ⟨_,rfl⟩)) (by simpa using long)
  have high := floor _ next
  rw [← eq,List.append_assoc u,List.append_assoc u,List.drop_append_of_le_length past] at high
  have gt := high (d-1) (by simp)
  have hi : ∀ t ∈ z, b ≤ t := fun t ht => high t (by simp [ht])
  have form : p ++ a :: w = p ++ (a :: u) ++ b :: z := by simp [← eq]
  rw [form] at std ⊢
  exact (g.follow_iff lo (by omega) hi).mpr std

/-- The path ends at the next raised choice in the old history.
The next history admits that endpoint as a critical state, but
permanently excludes the source of the path. -/
theorem Consecutive.inner_route (pair : Consecutive i time tail k l)
    (cut : Cut x i r) (chain : TailChain x a time tail) (floor : StableFloor tail b c)
    (old : AtContext x time tail a (k+1) p) (new : AtContext x time tail a (l+1) q)
    (past : c ≤ u.length) (st : StablePrefix tail (u ++ [b]))
    (before : u.length+1 < offset i time tail l)
    (state : x h = p ++ (a :: u) ++ [b+1]) :
    ∃ w : Word, w.length+1 = offset i time tail l ∧
      StablePrefix tail (w ++ [r (time l)-1]) ∧
      AboveSteps b (p ++ (a :: w) ++ [r (time l)]) (x h) ∧
      Ready (p ++ (a :: w) ++ [r (time l)]) ∧
      x (time l+1) = q ++ (a :: w) ++ [r (time l)] ∧
      ¬Standard (q ++ (a :: u) ++ [b+1]) := by
  obtain ⟨w,_,_,size,next,_,_,_,_,_,ready,out⟩ := pair.route cut chain old new
  have g := (cut.critical h).toNode
  rw [state] at g ⊢
  have lo := g.tip_large
  rw [tip_end] at lo
  have gap := cut.final_gap chain pair.last
  refine ⟨w,size,next,floor.connect (by omega) past st g (by omega) next (by omega) ready.choose,
    ready,out,?_⟩
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big;omega
  have far (m) (km : k < m) : (u ++ [b]).length < offset i time tail m := by
    rw [List.length_append,List.length_singleton];exact before.trans_le (pair.minimum _ km)
  have here := chain.touch_prefix cut.trace seed pos st far
  exact new.copy_cap chain cut.trace seed pos (chain.keep_prefix cut.trace seed pos here far l pair.later)

end Googology.Y.One.Spine
