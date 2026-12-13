import GoogologyProofs.Y.One.SpineRiseCone

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k m n l c b : ℕ} {p u w v : Word}

theorem StablePrefix.sub (h : StablePrefix tail v) (pre : u <+: v) : StablePrefix tail u := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,fun l ml => pre.trans (hm l ml)⟩

/-- The rise occurs wholly inside the stable part, even when the
first rejected digit changes later. -/
theorem TailChain.rise_before_gap (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (lo : 1 < a) (old : AtContext x time tail a k p)
    (pad : Pad p a b) (fixed : ∀ h ≥ k, w <+: tail h) (len : w.length = c)
    (g : ConeGap (p ++ [a]) tail m) (kl : k ≤ l) (ml : m ≤ l) :
    ∃ u : Word, StablePrefix tail u ∧ u <+: tail l ∧ RiseBlock u c b := by
  have std := prefix_standard (old.head t seed)
    (show p ++ [a] <+: p ++ a :: tail k from ⟨tail k,by simp⟩)
  obtain ⟨u,y,pre,ok,bad⟩ := first_rejection std (g.no_standard chain.falls ml)
  have sub := (show u <+: u ++ [y] from ⟨_,rfl⟩).trans pre
  refine ⟨u,⟨l,fun _ le => g.shared chain.falls ml le sub ok⟩,sub,?_⟩
  by_contra no
  have flat : FlatBefore (u ++ [y]) c b := by
    intro z d part rise
    have size := part.length_le
    rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton] at size
    have sub' : z <+: u ++ [y] := (show z <+: z ++ [d] from ⟨_,rfl⟩).trans part
    exact no (rise.extend (shorter_prefix sub' ⟨_,rfl⟩ (by omega)))
  exact bad (by simpa using chain.flat_project t seed lo old pad kl pre fixed len flat)

def StableRises (tail : ℕ → Word) : Prop :=
  ∀ c b, ∃ u, StablePrefix tail u ∧ RiseBlock u c b

theorem Cut.stable_rises (cut : Cut x i r) (chain : TailChain x a time tail) :
    StableRises tail := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have h := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at h
    omega
  intro c b
  obtain ⟨w,len,h,fixed⟩ := stable_length chain.falls c
  let k := max h b
  obtain ⟨q,first⟩ := chain.context 0
  obtain ⟨p,old⟩ := chain.context k
  obtain ⟨pad,size⟩ := chain.padding cut.trace seed lo first old
  have point := cut.critical (time k)
  rw [show x (time k) = _ from old] at point
  have ready : Ready (p ++ [a] ++ tail k) := by simpa using point.left
  obtain ⟨m,km,g⟩ := chain.gap ready
  have le : b ≤ k := le_max_right _ _
  obtain ⟨u,stable,_,rise⟩ := chain.rise_before_gap cut.trace seed lo old
    (pad.shrink (show b ≤ p.length - q.length by omega))
    (fun j kj => fixed j ((le_max_left _ _).trans kj)) len g km le_rfl
  exact ⟨u,stable,rise⟩

/-- From arbitrarily far out, the next b digits can all be strictly
larger than the current one, on a single permanently fixed segment. -/
theorem StableRises.segment (h : StableRises tail) (c b : ℕ) :
    ∃ z : Word, ∃ d : ℕ, ∃ t : Word, StablePrefix tail (z ++ d :: t) ∧
      c ≤ z.length ∧ b ≤ t.length ∧ ∀ y ∈ t, d < y := by
  obtain ⟨_,st,z,d,t,pre,rest⟩ := h c b
  exact ⟨z,d,t,st.sub pre,rest⟩

end Googology.Y.One.Spine
