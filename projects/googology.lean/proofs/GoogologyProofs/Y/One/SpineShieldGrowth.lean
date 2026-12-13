import GoogologyProofs.Y.One.SpineShieldStream

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b j k l h n : ℕ} {p w u : Word}

/-- Every head in a stream followed by this chain has a gap of two
to all later digits. This is not asserted for arbitrary nodes. -/
theorem ShieldLaw.head_gap (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (f : FollowsStream p tail w) (len : p.length < w.length)
    (g : Node w) (hard : ¬Plain w) (root : RowScan.root w = some j)
    (lt : h*(w.length-1-j) < l) : digit w (h*(w.length-1-j)) + 1 < digit w l :=
  law.stream_gap chain f g len (fun _ t => g.head_strict hard root t) lt

theorem ShieldLaw.head_lower (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (f : FollowsStream p tail w) (len : p.length < w.length)
    (g : Node w) (hard : ¬Plain w) (root : RowScan.root w = some j)
    (h : ℕ) : tip w - 1 + 2*h ≤ digit w (h*(w.length-1-j)) := by
  have size : w.length = w.length-1+1 := by have := List.length_pos_iff.mpr g.single.1;omega
  obtain ⟨q,eq,lo,_⟩ := RowScan.active (legal g.std) size g.active
  obtain rfl := Option.some.inj (eq.symm.trans root)
  induction h with
  | zero => simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero];have := g.digit_zero_eq;omega
  | succ h ih =>
    have lt : h*(w.length-1-q) < (h+1)*(w.length-1-q) := by rw [Nat.succ_mul];omega
    have gap := law.head_gap chain f len g hard eq lt
    omega

theorem ShieldLaw.tail_lower (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (f : FollowsStream p tail w) (len : p.length < w.length)
    (g : Node w) (hard : ¬Plain w) (root : RowScan.root w = some j)
    (st : StablePrefix tail (u ++ [b]))
    (le : w.length + h*(w.length-1-j) ≤ p.length + u.length) :
    tip w + 2*h < b := by
  obtain ⟨l,_,_,size,rfl⟩ := f.digit_at g.std g.active st (by rw [List.length_append];omega)
  rw [List.length_append] at size
  have lt : h*(w.length-1-j) < l := by omega
  have low := law.head_lower chain f len g hard root h
  have gap := law.head_gap chain f len g hard root lt
  omega

theorem ShieldLaw.choice_lower (law : ShieldLaw a tail) (chain : TailChain x a time tail)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (pos : 0 < a)
    (f : FollowsStream p tail w) (len : p.length < w.length)
    (g : Node w) (hard : ¬Plain w) (root : RowScan.root w = some j)
    (last : FinalChange i time tail k)
    (le : w.length + h*(w.length-1-j) < p.length + offset i time tail k) :
    tip w + 2*h + 1 < r (time k) := by
  obtain ⟨v,_,size,_,_,_,_,fixed⟩ := chain.final_digit t seed pos last
  have st : StablePrefix tail (v ++ [r (time k)-1]) := ⟨k+1,fixed⟩
  have low := law.tail_lower chain f len g hard root (h := h) st (by omega)
  omega

/-- A width and a single source are attached to the specified old
context, independently of the late position or chosen offset. -/
def SpacedStream (p : Word) (i r time : ℕ → ℕ) (tail : ℕ → Word) : Prop :=
  ∃ w : Word, ∃ j, Node w ∧ ¬Plain w ∧ RowScan.root w = some j ∧ j < w.length-1 ∧
    p <+: w ∧ p.length < w.length ∧ FollowsStream p tail w ∧
    (∀ h l, h*(w.length-1-j) < l → digit w (h*(w.length-1-j)) + 1 < digit w l) ∧
    (∀ h, tip w - 1 + 2*h ≤ digit w (h*(w.length-1-j))) ∧
    (∀ u : Word, ∀ y h, StablePrefix tail (u ++ [y]) →
      w.length + h*(w.length-1-j) ≤ p.length + u.length → tip w + 2*h < y) ∧
    ∀ k h, FinalChange i time tail k →
      w.length + h*(w.length-1-j) < p.length + offset i time tail k → tip w+2*h+1 < r (time k)

theorem Cut.spaced_stream (cut : Cut x i r) (chain : TailChain x a time tail)
    (old : AtContext x time tail a k p) :
    (∃ u y m, Barrier (p ++ [a]) tail u y m) ∨ SpacedStream (p ++ [a]) i r time tail := by
  obtain ⟨_,seed⟩ := cut.seed
  have point := cut.critical (time k)
  rw [show x (time k) = _ from old] at point
  have ready : Ready (p ++ [a] ++ tail k) := by simpa using point.left
  have std := prefix_standard ready.choose (show p ++ [a] <+: p ++ [a] ++ tail k from ⟨_,rfl⟩)
  rcases chain.barrier_or_prefixes std with bar|valid
  · exact .inl bar
  obtain ⟨m,lt,w,ceiling⟩ := chain.ceiling ready
  obtain ⟨pre,len⟩ := ceiling.extends_context chain.falls ready.choose lt
  have f := (ceiling.follows_iff chain.falls).mpr valid
  obtain ⟨g,hard⟩ := cut.follow_node chain old f ceiling.ready.choose ceiling.active
  have size : w.length = w.length-1+1 := by omega
  obtain ⟨j,root,bound,_⟩ := RowScan.active (legal g.std) size g.active
  have pos : 0 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big
    omega
  have law := cut.shield_law chain
  exact .inr ⟨w,j,g,hard,root,bound,pre,len,f,
    fun _ _ => law.head_gap chain f len g hard root,law.head_lower chain f len g hard root,
    fun _ _ _ => law.tail_lower chain f len g hard root,
    fun _ _ => law.choice_lower chain cut.trace seed pos f len g hard root⟩

end Googology.Y.One.Spine
