import GoogologyProofs.Y.One.SpineCopyStream

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k n h : ℕ} {p w : Word}

def ChoiceDrift (i r time : ℕ → ℕ) (tail : ℕ → Word) : Prop :=
  ∀ b : ℕ, ∃ m, ∀ l ≥ m, FinalChange i time tail l → b+1 < r (time l)

theorem TailChain.choice_drift (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (drift : StableDrift tail) :
    ChoiceDrift i r time tail := by
  intro b
  obtain ⟨d,high⟩ := drift b
  obtain ⟨m,late⟩ := chain.residues t seed pos d
  refine ⟨m,fun l ml last => ?_⟩
  obtain ⟨u,_,len,_,_,_,_,fixed⟩ := chain.final_digit t seed pos last
  have lt : d < offset i time tail l := late l ml
  have lower := high u (r (time l)-1) (by omega) ⟨l+1,fixed⟩
  omega

theorem TailChain.overflow_drift (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (drift : StableDrift tail) :
    ∀ b : ℕ, ∃ m, ∀ l ≥ m, ∀ q : Word, ∀ h ≤ l, ConeGap q tail h →
      ∀ u y d, Overflow q tail l u y d → b < d ∧ d < y := by
  intro b
  obtain ⟨v,high⟩ := drift b
  obtain ⟨m,late⟩ := chain.residues t seed pos v
  refine ⟨m,fun l ml q h hl gap u y d ov => ⟨high u d ?_ ov.settles,ov.smaller⟩⟩
  obtain ⟨s,ls,eq⟩ := (chain.overflow_minimum t seed pos gap hl ov).2
  have lt : v < offset i time tail s := late s (ml.trans ls)
  omega

theorem Cut.follow_node (cut : Cut x i r) (chain : TailChain x a time tail)
    (ctx : AtContext x time tail a k p) (f : FollowsStream (p ++ [a]) tail w)
    (std : Standard w) (live : Active w) : Node w ∧ ¬Plain w := by
  have lo : 1 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big
    omega
  obtain ⟨_,seed⟩ := cut.seed
  have single := single_prefix (ctx.node cut.trace seed).single (show p ++ [a] ≠ [] by simp)
    (by exact ⟨tail k ++ [a+1],by simp⟩)
  exact ⟨f.node single (fun k y hy => lo.trans (chain.high k y hy)) std live,
    (cut.stable_rises chain).nonplain f std live⟩

/-- The slope comes from a single native source and its actual root.
Both the source and its width are fixed before choosing a position. -/
def LinearTail (i r time : ℕ → ℕ) (tail : ℕ → Word) : Prop :=
  ∃ p w : Word, ∃ j, Node w ∧ ¬Plain w ∧ RowScan.root w = some j ∧ j < w.length-1 ∧
    FollowsStream p tail w ∧
    (∀ u : Word, ∀ y h, StablePrefix tail (u ++ [y]) →
      w.length + h*(w.length-1-j) ≤ p.length + u.length → tip w-1+h < y) ∧
    ∀ k h, FinalChange i time tail k →
      w.length + h*(w.length-1-j) < p.length + offset i time tail k → tip w+h < r (time k)

theorem TailChain.linear_tail (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (f : FollowsStream p tail w)
    (g : Node w) (hard : ¬Plain w) : LinearTail i r time tail := by
  have len : w.length = w.length-1+1 := by have := List.length_pos_iff.mpr g.single.1;omega
  obtain ⟨j,root,lt,_⟩ := RowScan.active (legal g.std) len g.active
  refine ⟨p,w,j,g,hard,root,lt,f,fun u y h st le =>
    f.stable_lower g hard root st (by rwa [List.length_append]),?_⟩
  intro k h last bound
  obtain ⟨u,_,size,_,_,_,_,fixed⟩ := chain.final_digit t seed pos last
  have st : StablePrefix tail (u ++ [r (time k)-1]) := ⟨k+1,fixed⟩
  have low := f.stable_lower g hard root (h := h) st (by rw [List.length_append];omega)
  omega

/-- If even one old marker has no fixed barrier, both the limiting
digits and all final choices diverge. The overflow bound is uniform
in the old context once that context has entered its own gap. -/
def CopyLaw (x : ℕ → Word) (i r time : ℕ → ℕ) (tail : ℕ → Word) (a : ℕ) : Prop :=
  (∀ k p, AtContext x time tail a k p → ∃ u y m, Barrier (p ++ [a]) tail u y m) ∨
  (LinearTail i r time tail ∧ StableDrift tail ∧ ChoiceDrift i r time tail ∧
    ∀ b : ℕ, ∃ m, ∀ l ≥ m, ∀ q : Word, ∀ h ≤ l, ConeGap q tail h →
      ∀ u y d, Overflow q tail l u y d → b < d ∧ d < y)

theorem Cut.copy_law (cut : Cut x i r) (chain : TailChain x a time tail) :
    CopyLaw x i r time tail a := by
  unfold CopyLaw
  by_cases all : ∀ k p, AtContext x time tail a k p → ∃ u y m, Barrier (p ++ [a]) tail u y m
  · exact .inl all
  push Not at all
  obtain ⟨k,p,ctx,bad⟩ := all
  have point := cut.critical (time k)
  rw [show x (time k) = _ from ctx] at point
  have ready : Ready (p ++ [a] ++ tail k) := by simpa using point.left
  have pos : 0 < a := by
    have hi := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at hi
    omega
  obtain ⟨w,std,live,cases⟩ := cut.crossing chain pos ready
  rcases cases with ⟨u,y,m,bar,_⟩|⟨f,_⟩
  · exact (bad u y m bar).elim
  obtain ⟨node,hard⟩ := cut.follow_node chain ctx f std live
  have drift := f.stable_drift node hard
  obtain ⟨_,seed⟩ := cut.seed
  exact .inr ⟨chain.linear_tail cut.trace seed pos f node hard,drift,
    chain.choice_drift cut.trace seed pos drift,
    chain.overflow_drift cut.trace seed pos drift⟩

end Googology.Y.One.Spine
