import GoogologyProofs.Y.One.SpineTranslatePrefix
import GoogologyProofs.Y.One.SpineProbeTest

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p f u w v z : Word} {a n k m q j b : ℕ}

theorem TailChain.earlier_block (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (old : AtContext x time tail a k f)
    (later : AtContext x time tail a m p) (lt : k < m) : f ++ a :: tail k <+: p := by
  induction lt generalizing p with
  | refl =>
    obtain ⟨d,rfl⟩ := chain.blocks t seed pos old later
    cases d with
    | zero => exact List.prefix_refl _
    | succ d =>
      refine ⟨Prime.copies (a :: tail k) d,?_⟩
      rw [List.append_assoc,copies_front]
  | @step m _ ih =>
    obtain ⟨y,prev⟩ := chain.context m
    obtain ⟨d,rfl⟩ := chain.blocks t seed pos prev later
    exact (ih prev).trans ⟨_,rfl⟩

/-- The prefix ending just before the old marker is already covered by
the matching part of both reads. -/
theorem Node.stable_translation (g : Node w) (form : w = p ++ (a :: z) ++ [b+1])
    (plan : Profile w q 0 1) (unit : (initial p).next.value q = 1) (left : q < p.length)
    (dist : p.length-q ≤ j) (e : read w j = p ++ a :: v) (st : StablePrefix tail v) :
    ∃ δ > 0, StablePrefix tail (z ++ (p.drop q).map (· + δ)) := by
  have base : w.dropLast = p ++ a :: z := by rw [form,List.dropLast_concat]
  have pre : p <+: w.dropLast := by rw [base];exact ⟨_,rfl⟩
  have one : (initial w).next.value q = 1 := by
    rwa [prefix_difference (pre.trans (List.dropLast_prefix _)) left]
  obtain ⟨δ,pos,readEq⟩ := g.translated_prefix plan one pre left
  obtain ⟨s,sub⟩ := nested g.std g.active dist
  rw [readEq,base,e,List.append_assoc,List.append_assoc,List.cons_append] at sub
  exact ⟨δ,pos,st.sub ⟨s,by simpa using (List.cons.inj (List.append_cancel_left sub)).2⟩⟩

/-- On a near-anchor chain the stable tail contains a positive
translate of the whole part between the shared root and the marker. -/
theorem Cut.translated_history (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (anchor : NearAnchor f a) (c : ℕ) :
    ∃ m ≥ c, ∃ p, AtContext x time tail a m p ∧ ∃ q < f.length, ∃ z : Word, ∃ δ > 0,
      c ≤ z.length ∧ StablePrefix tail (z ++ (p.drop q).map (· + δ)) := by
  obtain ⟨n,seed⟩ := cut.seed
  obtain ⟨m,cm,p,u,w,y,prev,_,h,st,v,s,j,ne,hi,g,l,pos,early,pre,lt,e,b,diff⟩ :=
    cut.stable_fork chain first c
  obtain ⟨q,left,d,row,plan,_,dist⟩ := h.crossing ne hi g l e b diff
  have sub := st.sub (shorter_prefix pre (show w <+: w ++ [y] from ⟨_,rfl⟩)
    (by simpa using lt))
  obtain ⟨z,B,t,form,shape,len,_,_⟩ := g.restart_shape ne pos e (chain.stable_high sub) plan left
  obtain ⟨pad,eq,ins,_⟩ := chain.context_extension cut.trace seed h.floor first prev
  have mark : NearAnchor p a := eq.symm ▸ anchor.extend ins
  have before : q < f.length := by
    rw [eq] at g plan left
    obtain ⟨_,_,id,nonempty,_⟩ := (chain.padding cut.trace seed h.floor first first).1
    have fne : f ≠ [] := by rw [id];simp [nonempty]
    exact (g.compress_plan (Nat.zero_lt_of_lt h.floor) fne ins hi plan left).1
  rw [shape,List.length_append,List.length_cons] at early
  have above := chain.stable_high sub
  rw [shape,List.forall_mem_append,List.forall_mem_cons] at above
  rw [form,← List.cons_append,← List.append_assoc] at g plan e
  obtain ⟨rfl,rfl,unit⟩ := mark.forces g above.1 above.2.1 plan left
  obtain ⟨δ,dp,stable⟩ := g.stable_translation rfl plan unit left dist e sub
  exact ⟨m,cm,p,prev,q,before,z,δ,dp,by omega,stable⟩

end Googology.Y.One.Spine
