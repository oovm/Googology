import GoogologyProofs.Y.One.SpineProbeAnchor

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p f z t w : Word} {a b k : ℕ}

/-- A critical chain with a supported anchor two below the marker
has arbitrarily long rises that still have to come back down. -/
theorem Cut.late_dips (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (anchor : NearAnchor f a) (c : ℕ) :
    ∃ z : Word, ∃ b : ℕ, ∃ t : Word, c ≤ z.length ∧ c ≤ t.length ∧
      StablePrefix tail (z ++ b :: t) ∧ (∀ y ∈ t, b < y) ∧ ¬Permanent tail z b := by
  obtain ⟨n,seed⟩ := cut.seed
  obtain ⟨m,cm,p,u,w,y,prev,_,h,st,v,s,j,ne,hi,g,l,pos,early,pre,lt,e,b,diff⟩ :=
    cut.stable_fork chain first c
  obtain ⟨q,left,d,row,plan,_,dist⟩ := h.crossing ne hi g l e b diff
  have sub := st.sub (shorter_prefix pre (show w <+: w ++ [y] from ⟨_,rfl⟩)
    (by simpa using lt))
  obtain ⟨z,B,t,form,shape,len,high,_⟩ :=
    g.restart_shape ne pos e (chain.stable_high sub) plan left
  obtain ⟨pad,eq,ins,padsize⟩ := chain.context_extension cut.trace seed h.floor first prev
  have mark : NearAnchor p a := eq.symm ▸ anchor.extend ins
  have fp : f.length + m ≤ p.length := by rw [eq,List.length_append];omega
  have before : q < f.length := by
    rw [eq] at g plan left
    obtain ⟨_,_,form,nonempty,_⟩ := (chain.padding cut.trace seed h.floor first first).1
    have fne : f ≠ [] := by rw [form];simp [nonempty]
    exact (g.compress_plan (Nat.zero_lt_of_lt h.floor) fne ins hi plan left).1
  rw [shape,List.length_append,List.length_cons] at early
  rw [shape] at sub
  refine ⟨z,B,t,by omega,by omega,sub,high,?_⟩
  intro perm
  have above := chain.stable_high sub
  rw [List.forall_mem_append,List.forall_mem_cons] at above
  rw [form,← List.cons_append,← List.append_assoc] at g plan
  obtain ⟨rfl,rfl,unit⟩ := mark.forces g above.1 above.2.1 plan left
  have stage := sub.sub (show z ++ [B] <+: z ++ B :: t from ⟨t,by simp⟩)
  exact (cut.shield_law chain).exclude_first_row chain stage perm (legal g.std) plan left unit

theorem Cut.no_near_stream (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (anchor : NearAnchor f a)
    (g : Node w) (follows : FollowsStream p tail w) : False := by
  have hard := (cut.stable_rises chain).nonplain follows g.std g.active
  have len : w.length = w.length-1+1 := by
    have := List.length_pos_iff.mpr g.single.1;omega
  obtain ⟨q,root,lt,_⟩ := RowScan.active (legal g.std) len g.active
  obtain ⟨z,b,t,big,wide,st,hi,notPerm⟩ := cut.late_dips chain first anchor w.length
  exact notPerm (follows.permanent g hard root lt st hi (by rw [List.length_append];omega)
    (by omega))

theorem Cut.near_barrier (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (anchor : NearAnchor f a)
    (ctx : AtContext x time tail a k p) :
    ∃ u y m, Barrier (p ++ [a]) tail u y m := by
  rcases cut.spaced_stream chain ctx with bar|⟨w,_,g,_,_,_,_,_,follows,_⟩
  · exact bar
  exact (cut.no_near_stream chain first anchor g follows).elim

end Googology.Y.One.Spine
