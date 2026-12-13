import GoogologyProofs.Y.One.SpineWriter

namespace Googology.Y.One.Spine

variable {x T : ℕ → Word} {i r time : ℕ → ℕ} {a n : ℕ}

/-- Last touches give a coherent set of starts even though output
prefixes are read under different histories. -/
theorem TailChain.written_limit (chain : TailChain x a time T) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) :
    WrittenLimit x T (VisitStart x i time T a) := by
  intro c
  have res := chain.residues t seed pos
  obtain ⟨m,late⟩ := res c
  refine ⟨offset i time T m,fun v seen st => ?_⟩
  obtain ⟨k,mk,le,last⟩ := res.last_touch seen
  have large : c < offset i time T k := late k mk
  have final : FinalChange i time T k := fun l kl => le.trans_lt (last l kl)
  have here := chain.touch_prefix t seed pos st last
  obtain ⟨p,ctx⟩ := chain.context (k+1)
  obtain ⟨w,_,size,out⟩ := ctx.outgoing chain t seed pos final
  let f := p ++ [a]
  have start : (x (time k+1)).dropLast = f ++ w := by
    rw [out,← List.cons_append,← List.append_assoc,List.dropLast_concat];simp [f]
  have finish : (x (time (k+1))).dropLast = f ++ T (k+1) := by
    rw [show x (time (k+1)) = _ from ctx,List.dropLast_concat];simp [f]
  have before : (x (time k+1)).dropLast.length < (f ++ v).length := by
    rw [start];simp only [List.length_append];omega
  have after : f ++ v <+: (x (time (k+1))).dropLast := by
    obtain ⟨z,eq⟩ := here
    exact ⟨z,by rw [finish,List.append_assoc,eq]⟩
  obtain ⟨h,j,lo,hi,jp,jle,e⟩ := t.read_to seed
    (show time k+1 ≤ time (k+1) from chain.rises (Nat.lt_succ_self k)) before after
  have g := t.node seed h
  have nz := List.length_pos_iff.mpr g.single.1
  have grow := (t.keep seed lo).length_le
  rw [start,List.length_append,List.length_dropLast] at grow
  have len := length g.std g.active j
  rw [e,List.length_append] at len
  have low : offset i time T k ≤ (x h).length - f.length := by omega
  refine ⟨f,h,time (k+1),by rw [List.length_dropLast];omega,hi,
    by rw [List.length_dropLast];omega,?_,?_,?_,?_⟩
  · rw [(t h).2.2.2,List.dropLast_concat,← e]
    exact nested g.std g.active jle
  · intro u stable
    rw [finish]
    exact prefix_context_le _ (stable.le_tail chain.falls _)
  · rw [List.length_dropLast]
    exact ⟨k,p,h,ctx,by omega,fun l kl => lt_of_le_of_lt (by omega : _ ≤ v.length)
      (last l kl),lo,hi,by change f.length + _ = _;omega⟩
  · intro u stable part first
    exact first.inside chain t seed pos ctx hi low stable part

end Googology.Y.One.Spine
