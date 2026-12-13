import GoogologyProofs.Y.One.SpineClosedRead

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l m h j q d row : ℕ} {p u f w : Word}

/-- The entire old block, including the closing marker, is read before
the first differing column. Its two new endpoints are equal. -/
theorem IntervalFault.block_return
    (event : IntervalFault x i r time tail p u a m l h j q d row)
    (cut : Cut x i r) (chain : TailChain x a time tail)
    (pre : f ++ ((a :: w) ++ [a]) <+: p) (pos : q < f.length) (le : p.length-q ≤ j)
    (high : ∀ y ∈ w, a < y) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, offset i time tail m ≤ z.length+1 ∧ t.length = w.length ∧
      StablePrefix tail (z ++ b :: (t ++ [b])) ∧ (∀ y ∈ t, b < y) ∧
      (z ++ b :: (t ++ [b])).length < offset i time tail l := by
  have g := (cut.critical h).toNode
  obtain ⟨v,_,form,_,ne,_⟩ := event.failure.mismatch
  have head : (x h).dropLast = p ++ u ++ a :: v.dropLast := by
    rw [form,List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil ne]
  have subword : p <+: (x h).dropLast := by rw [head];exact ⟨_,(List.append_assoc _ _ _).symm⟩
  obtain ⟨b,t,out,len,above⟩ :=
    g.closed_read (event.failure.longPlan.hit (legal g.std)) (pre.trans subword) pos high
  have bound : f.length-q+1+w.length+1 ≤ j := by
    have := pre.length_le
    simp only [List.length_append,List.length_cons,List.length_nil] at this;omega
  have start := nested g.std g.active (Nat.zero_le (f.length-q))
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
  have posA : 0 < a := by
    have := (cut.critical (time m)).tip_large
    rw [(chain.visits m).tip_eq] at this;omega
  obtain ⟨w',_,size,out'⟩ := event.ctx.outgoing chain cut.trace seed posA event.pair.first
  have grow : (x (time m+1)).length ≤ (x h).length := (cut.trace.grows seed).monotone event.after
  rw [out',form] at grow
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_dropLast] at grow ⊢
  omega

/-- Arbitrarily far into the stable tail, every old block recurs in
the form of an equal-width return. The initial search root can vary. -/
theorem Cut.closed_excursion (cut : Cut x i r) (chain : TailChain x a time tail) (k c : ℕ) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, c ≤ z.length ∧ t.length = (tail k).length ∧
      StablePrefix tail (z ++ b :: (t ++ [b])) ∧ ∀ y ∈ t, b < y := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at this;omega
  have pos := Nat.zero_lt_of_lt lo
  obtain ⟨base,first⟩ := chain.context 0
  obtain ⟨f,old⟩ := chain.context k
  have size := (chain.padding cut.trace seed lo first old).2
  have res := chain.residues cut.trace seed pos
  obtain ⟨N,large⟩ := res c
  obtain ⟨e,late,last⟩ := res.final_changes (max (k+2) N)
  obtain ⟨p,ctx⟩ := chain.context e
  obtain ⟨m,em,l,h,j,q,d,row,u,event,_,left,dist⟩ := cut.interval_fault chain first ctx last
  have block := chain.closed_block cut.trace seed pos old ctx (by omega)
  obtain ⟨z,b,t,sz,len,st,hi,_⟩ := event.block_return cut chain block (by omega) dist (chain.high k)
  have gt : c < offset i time tail m := large m (by omega)
  exact ⟨z,b,t,by omega,len,st,hi⟩

/-- Arbitrarily long closed excursions are incompatible with the
strict suffix minima at successive heads of a fixed nonplain stream. -/
theorem Cut.no_fixed_stream (cut : Cut x i r) (chain : TailChain x a time tail)
    (g : Node w) (follows : FollowsStream p tail w) : False := by
  have hard := (cut.stable_rises chain).nonplain follows g.std g.active
  have len : w.length = w.length-1+1 := by
    have := List.length_pos_iff.mpr g.single.1;omega
  obtain ⟨q,root,lt,_⟩ := RowScan.active (legal g.std) len g.active
  obtain ⟨s,lenS,k,fix⟩ := stable_length chain.falls w.length
  have size := (fix k le_rfl).length_le
  obtain ⟨z,b,t,late,long,st,hi⟩ := cut.closed_excursion chain k w.length
  have part := st.sub (show z ++ b :: t <+: z ++ b :: (t ++ [b]) from ⟨[b],by simp⟩)
  have perm := follows.permanent g hard root lt part hi (by simp;omega) (by omega)
  exact (lt_irrefl b) (perm _ st b (by simp))

theorem Cut.fixed_barrier (cut : Cut x i r) (chain : TailChain x a time tail)
    (ctx : AtContext x time tail a k p) :
    ∃ u y m, Barrier (p ++ [a]) tail u y m := by
  rcases cut.spaced_stream chain ctx with bar|⟨w,_,g,_,_,_,_,_,follows,_⟩
  · exact bar
  exact (cut.no_fixed_stream chain g follows).elim

end Googology.Y.One.Spine
