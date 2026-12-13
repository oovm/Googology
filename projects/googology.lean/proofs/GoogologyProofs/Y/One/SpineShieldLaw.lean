import GoogologyProofs.Y.One.SpineShieldChain

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b k : ℕ} {w u v : Word}

/-- A successor after a surviving minimum forces a later return
to or below that minimum in the same limiting sequence. -/
def ShieldLaw (a : ℕ) (tail : ℕ → Word) : Prop :=
  ∀ w b, StablePrefix tail w → Shield a w b → a ≤ b →
    ∃ v : Word, StablePrefix tail (w ++ v) ∧ ∃ y ∈ v, y ≤ b

theorem Cut.shield_law (cut : Cut x i r) (chain : TailChain x a time tail) :
    ShieldLaw a tail := by
  obtain ⟨n,seed⟩ := cut.seed
  intro w b st sh ab
  obtain ⟨k,fixed⟩ := st
  obtain ⟨p,old⟩ := chain.context k
  have lo : 1 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big
    omega
  have point := cut.critical (time k)
  rw [show x (time k) = _ from old] at point
  have ready : Ready (p ++ [a] ++ tail k) := by simpa using point.left
  obtain ⟨m,km,g⟩ := chain.gap ready
  exact chain.shield_break cut.trace seed lo old fixed sh ab g km

theorem TailChain.stable_high (chain : TailChain x a time tail) (st : StablePrefix tail w) :
    ∀ y ∈ w, a < y := by
  obtain ⟨k,fixed⟩ := st
  exact fun y hy => chain.high k y ((fixed k le_rfl).mem hy)

theorem ShieldLaw.floor_gap (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (st : StablePrefix tail w) : ∀ y ∈ w, a+1 < y := by
  intro y hy
  refine lt_of_le_of_ne (chain.stable_high st y hy) ?_
  intro eq
  have sh : Shield a w a := ⟨[],w,rfl,eq.symm ▸ hy,chain.stable_high st⟩
  obtain ⟨v,later,z,mem,small⟩ := law w a st sh le_rfl
  exact small.not_gt (chain.stable_high later z (List.mem_append_right _ mem))

/-- A minimum in the limiting tail that survives forever excludes
its successor everywhere later, not only in the next column. -/
theorem ShieldLaw.minimum_gap (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (st : StablePrefix tail (u ++ b :: v)) (high : ∀ y ∈ v, b < y)
    (permanent : ∀ t, StablePrefix tail ((u ++ b :: v) ++ t) → ∀ y ∈ t, b < y) :
    ∀ y ∈ v, b+1 < y := by
  intro y hy
  refine lt_of_le_of_ne (high y hy) ?_
  intro eq
  have sh : Shield a (u ++ b :: v) b := ⟨a :: u,v,rfl,eq.symm ▸ hy,high⟩
  have big := chain.stable_high st b (by simp)
  obtain ⟨t,later,z,mem,small⟩ := law _ b st sh big.le
  exact small.not_gt (permanent _ later z mem)

theorem Cut.final_gap (cut : Cut x i r) (chain : TailChain x a time tail)
    (last : FinalChange i time tail k) : a+2 < r (time k) := by
  obtain ⟨_,seed⟩ := cut.seed
  have big := (cut.critical (time k)).tip_large
  rw [(chain.visits k).tip_eq] at big
  obtain ⟨u,_,_,_,_,_,_,fixed⟩ := chain.final_digit cut.trace seed (by omega) last
  have st : StablePrefix tail (u ++ [r (time k)-1]) := ⟨k+1,fixed⟩
  have := (cut.shield_law chain).floor_gap chain st (r (time k)-1) (by simp)
  omega

end Googology.Y.One.Spine
