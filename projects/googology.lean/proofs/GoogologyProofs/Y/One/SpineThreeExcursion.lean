import GoogologyProofs.Y.One.SpineLiftReturn

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {k l m n h j : ℕ} {p u f w : Word}

/-- The entire old block, including the closing three, is read before
the first differing column. Its two new endpoints are equal. -/
theorem IntervalFault.closed_return
    (event : IntervalFault x i r time tail p u 3 m l h j 0 1 0)
    (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (pre : f ++ ((3 :: w) ++ [3]) <+: p) (pos : 0 < f.length) (le : p.length ≤ j)
    (high : ∀ y ∈ w, 3 < y) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, offset i time tail m ≤ z.length+1 ∧ t.length = w.length ∧
      StablePrefix tail (z ++ b :: (t ++ [b])) ∧ (∀ y ∈ t, b < y) ∧
      (z ++ b :: (t ++ [b])).length < offset i time tail l := by
  have g := (cut.critical h).toNode
  obtain ⟨v,_,form,_,ne,_⟩ := event.failure.mismatch
  have head : (x h).dropLast = p ++ u ++ 3 :: v.dropLast := by
    rw [form,List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil ne]
  have subword : p <+: (x h).dropLast := by rw [head];exact ⟨_,(List.append_assoc _ _ _).symm⟩
  obtain ⟨b,t,out,len,above⟩ :=
    g.three_return event.failure.longPlan (pre.trans subword) pos high
  have bound : f.length+1+w.length+1 ≤ j := by
    have := pre.length_le
    simp only [List.length_append,List.length_cons,List.length_nil] at this;omega
  have start := nested g.std g.active (Nat.zero_le f.length)
  rw [zero g.std g.active,head] at start
  obtain ⟨v',eq⟩ := start
  rw [List.append_assoc (p ++ u),List.cons_append] at eq
  obtain ⟨s,st,_,small,readEq,_⟩ := event.common
  have part := nested g.std g.active bound
  rw [out,← eq,readEq,List.append_assoc (p ++ u),List.cons_append] at part
  obtain ⟨r,er⟩ := part
  rw [List.append_assoc (p ++ u),List.cons_append] at er
  have sub : (v.dropLast ++ v') ++ b :: (t ++ [b]) <+: s :=
    ⟨r,(List.cons.inj (List.append_cancel_left er)).2⟩
  refine ⟨v.dropLast ++ v',b,t,?_,len,st.sub sub,above,sub.length_le.trans_lt small⟩
  obtain ⟨n,seed⟩ := cut.seed
  obtain ⟨w',_,size,out'⟩ := event.ctx.outgoing chain cut.trace seed (by decide) event.pair.first
  have grow : (x (time m+1)).length ≤ (x h).length := (cut.trace.grows seed).monotone event.after
  rw [out',form] at grow
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_dropLast] at grow ⊢
  omega

/-- Each earlier tail gives a stable excursion with the same width
and a return to the starting digit, at arbitrarily late positions. -/
theorem Cut.three_excursion (cut : Cut x i r) (chain : TailChain x 3 time tail) (k c : ℕ) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, c ≤ z.length ∧ t.length = (tail k).length ∧
      StablePrefix tail (z ++ b :: (t ++ [b])) ∧ ∀ y ∈ t, b < y := by
  obtain ⟨n,seed⟩ := cut.seed
  obtain ⟨f,old⟩ := chain.context k
  have pos : 0 < f.length := by
    by_contra! zero
    have eq : f = [] := List.length_eq_zero_iff.mp (by omega)
    have legal := (legal (old.head cut.trace seed)).2.resolve_left (by simp)
    simp [eq] at legal
  have res := chain.residues cut.trace seed (by decide)
  obtain ⟨N,large⟩ := res c
  obtain ⟨e,late,last⟩ := res.final_changes (max (k+2) N)
  obtain ⟨p,ctx⟩ := chain.context e
  obtain ⟨m,em,l,h,u,event,_⟩ := cut.three_record_gap chain ctx last
  have block := chain.closed_block cut.trace seed (by decide) old ctx (by omega)
  obtain ⟨z,b,t,sz,len,st,hi,_⟩ := event.closed_return cut chain block pos
    (Nat.le_add_right _ _) (chain.high k)
  have gt : c < offset i time tail m := large m (by omega)
  exact ⟨z,b,t,by omega,len,st,hi⟩

/-- Arbitrarily long closed excursions are incompatible with the
strict suffix minima at successive heads of a fixed nonplain stream. -/
theorem Cut.no_three_stream (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (g : Node w) (follows : FollowsStream p tail w) : False := by
  have hard := (cut.stable_rises chain).nonplain follows g.std g.active
  have len : w.length = w.length-1+1 := by
    have := List.length_pos_iff.mpr g.single.1;omega
  obtain ⟨q,root,lt,_⟩ := RowScan.active (legal g.std) len g.active
  obtain ⟨s,lenS,k,fix⟩ := stable_length chain.falls w.length
  have size := (fix k le_rfl).length_le
  obtain ⟨z,b,t,late,long,st,hi⟩ := cut.three_excursion chain k w.length
  have part := st.sub (show z ++ b :: t <+: z ++ b :: (t ++ [b]) from ⟨[b],by simp⟩)
  have perm := follows.permanent g hard root lt part hi (by simp;omega) (by omega)
  exact (lt_irrefl b) (perm _ st b (by simp))

theorem Cut.three_barrier (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (ctx : AtContext x time tail 3 k p) :
    ∃ u y m, Barrier (p ++ [3]) tail u y m := by
  rcases cut.spaced_stream chain ctx with bar|⟨w,_,g,_,_,_,_,_,follows,_⟩
  · exact bar
  exact (cut.no_three_stream chain g follows).elim

/-- The initial one and the supported noninitial anchors now have
the same conclusion for the nearest recurrent marker. -/
theorem Cut.nearest_barriers (cut : Cut x i r) {a : ℕ} (missing : Missing x a m)
    (lo : 2 ≤ a) (many : Often (Settles x (a+1))) :
    ∃ time tail, m ≤ time 0 ∧ TailChain x (a+1) time tail ∧
      ∀ k p, AtContext x time tail (a+1) k p → ∃ u y l, Barrier (p ++ [a+1]) tail u y l := by
  rcases lo.eq_or_lt with rfl|lt
  · obtain ⟨time,tail,late,chain,_⟩ := cut.floor_chain (Nat.succ_pos 2) missing.floor many
    exact ⟨time,tail,late,chain,fun _ _ ctx => cut.three_barrier chain ctx⟩
  exact cut.nearest_chain missing lt many

end Googology.Y.One.Spine
