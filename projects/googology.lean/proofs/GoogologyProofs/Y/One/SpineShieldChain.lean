import GoogologyProofs.Y.One.SpineShieldTransfer

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b k l n m : ℕ} {p u v w z : Word}

/-- After the common marker and its successor, the whole remaining
word can be transferred, provided all its digits stay above b. -/
theorem TailChain.shield_project (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (kl : k ≤ l) (pre : w ++ v <+: tail l) (fixed : ∀ h ≥ k, w <+: tail h)
    (sh : Shield a w b) (ab : a ≤ b) (hi : ∀ y ∈ v, b < y) :
    Standard (p ++ a :: (w ++ v)) := by
  have above := fun y hy => chain.high l y (pre.mem hy)
  obtain ⟨q,first⟩ := chain.context 0
  have aux (h) (kh : k ≤ h) (z : Word) (ctx : AtContext x time tail a h z)
      (le : w ++ v ≤ tail h) (valid : Standard (z ++ a :: (w ++ v))) :
      Standard (p ++ a :: (w ++ v)) := by
    induction kh generalizing z with
    | refl => rwa [old.unique ctx]
    | @step j kj ih =>
      obtain ⟨s,prev⟩ := chain.context j
      have pad := (chain.padding t seed lo first prev).1
      obtain ⟨u,rfl,h,right,_⟩ := chain.bridge t seed lo prev ctx pad
      have bound := le.trans (chain.falls.antitone (Nat.le_succ j))
      exact ih s prev bound (h.shield_cone (prev.head t seed) right bound (fixed j kj)
        sh ab above rfl hi valid)
  obtain ⟨z,ctx⟩ := chain.context l
  apply aux l kl z ctx (prefix_le pre)
  obtain ⟨s,eq⟩ := pre
  exact prefix_standard (ctx.head t seed) ⟨s,by simp [← eq]⟩

/-- Only the prefix before the rejected digit has to persist. The
digit itself can drop, but cannot be below its eventual value. -/
theorem stable_next_le (fall : StrictAnti tail) (pre : u ++ [a] <+: tail l)
    (keep : ∀ h ≥ l, u <+: tail h) :
    ∃ d ≤ a, StablePrefix tail (u ++ [d]) := by
  obtain ⟨m,lm,d,late⟩ := stabilize_digit fall keep
  refine ⟨d,le_of_not_gt ?_,m,late⟩
  intro lt
  obtain ⟨v,left⟩ := pre
  obtain ⟨w,right⟩ := late m le_rfl
  have le := fall.antitone lm
  rw [← left,← right,List.append_assoc,List.append_assoc,List.singleton_append,
    List.singleton_append] at le
  exact le.not_gt (at_digit lt)

theorem TailChain.shield_break (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (fixed : ∀ h ≥ k, w <+: tail h) (sh : Shield a w b) (ab : a ≤ b)
    (g : ConeGap (p ++ [a]) tail m) (km : k ≤ m) :
    ∃ v : Word, StablePrefix tail (w ++ v) ∧ ∃ y ∈ v, y ≤ b := by
  have sw := fixed k le_rfl
  have std := prefix_standard (old.head t seed)
    (show p ++ [a] <+: p ++ a :: tail k from ⟨tail k,by simp⟩)
  obtain ⟨u,y,pre,ok,bad⟩ := first_rejection std (g.no_standard chain.falls le_rfl)
  have sub := (show u <+: u ++ [y] from ⟨_,rfl⟩).trans pre
  have keep (l) (ml : m ≤ l) := g.shared chain.falls le_rfl ml sub ok
  obtain ⟨d,le,stable⟩ := stable_next_le chain.falls pre keep
  have uw : w <+: u := by
    apply shorter_prefix (fixed m km) sub
    by_contra! lt
    obtain ⟨v,e⟩ := (shorter_prefix pre (fixed m km) (by simp;omega)).trans sw
    exact bad (prefix_standard (old.head t seed) ⟨v,by simp [← e]⟩)
  obtain ⟨s,rfl⟩ := uw
  rw [List.append_assoc] at stable pre
  refine ⟨s ++ [d],stable,?_⟩
  by_contra! high
  rw [List.forall_mem_append] at high
  have big : b < y := (high.2 d (by simp)).trans_le le
  have hi := List.forall_mem_append.mpr (And.intro high.1
    (show ∀ z ∈ [y], b < z by simpa using big))
  exact bad (by simpa using chain.shield_project t seed lo old km pre fixed sh ab hi)

end Googology.Y.One.Spine
