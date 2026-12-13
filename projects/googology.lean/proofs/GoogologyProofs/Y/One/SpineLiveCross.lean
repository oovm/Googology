import GoogologyProofs.Y.One.SpineDeparture

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b d k l h j q depth row : ℕ} {p u z : Word}

/-- A crossing at the actual last touch, not just a root search on a
legal compressed word. The raise is standard in that very history. -/
structure LiveCross (x : ℕ → Word) (i time : ℕ → ℕ) (tail : ℕ → Word)
    (a : ℕ) (z : Word) (d : ℕ) : Prop where
  stable : StablePrefix tail (z ++ [d])
  source : ∃ k p, AtContext x time tail a (k+1) p ∧
    offset i time tail k ≤ z.length+1 ∧ (∀ m > k, z.length+1 < offset i time tail m) ∧
    Node (p ++ (a :: z) ++ [d+1]) ∧ ∃ q < p.length, RowScan.root (p ++ (a :: z) ++ [d+1]) = some q

theorem IntervalFault.live_cross (event : IntervalFault x i r time tail p u a k l h j q depth row)
    (cut : Cut x i r) (chain : TailChain x a time tail) :
    ∃ z d, offset i time tail k ≤ z.length+1 ∧ LiveCross x i time tail a z d := by
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big;omega
  obtain ⟨s,st,_,small,readEq,_⟩ := event.common
  obtain ⟨v,_,form,_,ne,_⟩ := event.failure.mismatch
  have left : q < (p ++ u).length := by
    have := event.failure.left
    rw [List.length_append];omega
  have plan := event.failure.longPlan
  have g := (cut.critical h).toNode
  have grow : (x (time k+1)).length ≤ (x h).length := (cut.trace.grows seed).monotone event.after
  rw [form] at g plan readEq grow
  obtain ⟨z,d,t,id,shape,_⟩ := g.restart_shape ne event.failure.positive readEq
    (chain.stable_high st) plan left
  obtain ⟨w,_,len,out⟩ := event.ctx.outgoing chain cut.trace seed pos event.pair.first
  rw [out,id] at grow
  rw [id,← List.cons_append,← List.append_assoc] at g plan
  rw [shape,List.length_append,List.length_cons] at small
  have low : offset i time tail k ≤ z.length+1 := by
    simp only [List.length_append,List.length_cons,List.length_nil] at grow
    omega
  exact ⟨z,d,low,st.sub ⟨t,by simp [shape]⟩,k,p ++ u,event.ctx,low,
    fun m km => lt_of_lt_of_le (by omega : z.length+1 < offset i time tail l)
      (event.pair.minimum m km),g,q,left,plan.hit (legal g.std)⟩

theorem Cut.late_cross (cut : Cut x i r) (chain : TailChain x a time tail) (N : ℕ) :
    ∃ z : Word, ∃ d, N ≤ z.length ∧ LiveCross x i time tail a z d := by
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have big := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at big;omega
  obtain ⟨m,late⟩ := chain.residues cut.trace seed pos N
  obtain ⟨k,mk,_,_,_,_,_,_,_,_,event,_⟩ := cut.long_record_gaps chain m
  obtain ⟨z,d,low,cross⟩ := event.live_cross cut chain
  have h : N < offset i time tail k := late k mk
  exact ⟨z,d,by omega,cross⟩

theorem LiveCross.no_shield (cross : LiveCross x i time tail a z d) (lt : b < d) :
    ¬Shield a z b := by
  obtain ⟨_,p,_,_,_,g,q,left,hit⟩ := cross.source
  rw [List.append_assoc,List.cons_append] at g hit
  exact fun sh => left.not_ge (sh.root lt g hit)

end Googology.Y.One.Spine
