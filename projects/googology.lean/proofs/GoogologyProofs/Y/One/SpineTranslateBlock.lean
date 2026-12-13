import GoogologyProofs.Y.One.SpineTranslateChain

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p f u w v z : Word} {a n k m q j b : ℕ}

/-- The next visit contributes another marker. Thus an old tail
can be read between two occurrences of a, even with just one copy. -/
theorem TailChain.closed_block (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (old : AtContext x time tail a k f)
    (later : AtContext x time tail a m p) (lt : k+1 < m) :
    f ++ ((a :: tail k) ++ [a]) <+: p := by
  obtain ⟨y,ctx⟩ := chain.context (k+1)
  have pre := chain.earlier_block t seed pos ctx later lt
  apply List.IsPrefix.trans _ pre
  obtain ⟨d,rfl⟩ := chain.blocks t seed pos old ctx
  cases d with
  | zero => exact ⟨tail (k+1),by simp [Prime.copies]⟩
  | succ d =>
    have next : [a] <+: Prime.copies (a :: tail k) d := by
      cases d with
      | zero => exact ⟨tail k,rfl⟩
      | succ d => exact ⟨tail k ++ Prime.copies (a :: tail k) d,rfl⟩
    obtain ⟨v,hv⟩ := next
    exact ⟨v ++ a :: tail (k+1),by rw [copies_front,← hv];simp⟩

/-- At arbitrarily late positions the entire historical block,
including both boundary markers, reappears with a positive shift. -/
def BlockEcho (tail : ℕ → Word) (a : ℕ) : Prop :=
  ∀ k c : ℕ, ∃ z : Word, ∃ δ > 0, c ≤ z.length ∧
    StablePrefix tail (z ++ ((a :: tail k) ++ [a]).map (· + δ))

theorem Cut.block_echo (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (anchor : NearAnchor f a) : BlockEcho tail a := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have big := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at big
    omega
  intro k c
  obtain ⟨u,old⟩ := chain.context k
  obtain ⟨m,km,p,later,q,before,z,δ,pos,long,st⟩ :=
    cut.translated_history chain first anchor (max (k+2) c)
  have size := (chain.padding cut.trace seed lo first old).2
  obtain ⟨rest,eq⟩ := chain.closed_block cut.trace seed (Nat.zero_lt_of_lt lo) old later (by omega)
  rw [← eq,List.append_assoc u,List.drop_append_of_le_length (by omega : q ≤ u.length),
    List.map_append,List.map_append] at st
  refine ⟨z ++ (u.drop q).map (· + δ),δ,pos,by simp;omega,st.sub ?_⟩
  exact ⟨rest.map (· + δ),by simp⟩

end Googology.Y.One.Spine
