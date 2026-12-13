import GoogologyProofs.Y.One.SpineRecordGap

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l m n h j q d row : ℕ} {p u w v : Word}

/-- A block erased from the old context retains the old digit. At
failure the lowered short input already contains its permanent replacement. -/
theorem IntervalFault.columns (event : IntervalFault x i r time tail p u a m l h j q d row)
    (cut : Cut x i r) (chain : TailChain x a time tail) (pos : 0 < a)
    (old : AtContext x time tail a k p) (last : FinalChange i time tail k)
    (km : k ≤ m) (form : x h = p ++ u ++ a :: v) (ne : v ≠ []) :
    ∃ t s : Word, ∃ y b : ℕ, v = s ++ [b+1] ∧ t.length+1 = offset i time tail k ∧
      t ++ [y] <+: tail k ∧ (a :: t) ++ [y] <+: u ∧ (a :: t) ++ [r (time k)-1] <+: (a :: s) ++ [b] ∧
      r (time k) ≤ y := by
  obtain ⟨n,seed⟩ := cut.seed
  obtain ⟨t,y,size,sub,cap,_,_,fixed⟩ := chain.final_digit cut.trace seed pos last
  have part := chain.earlier_block cut.trace seed pos old event.ctx (by omega)
  obtain ⟨pad,ep⟩ := part
  rw [List.append_assoc] at ep
  have block : a :: tail k <+: u := ⟨pad,List.append_cancel_left ep⟩
  have left : (a :: t) ++ [y] <+: u := by
    obtain ⟨s,es⟩ := sub
    exact List.IsPrefix.trans (show (a :: t) ++ [y] <+: a :: tail k from
      ⟨s,by simp [← es]⟩) block
  obtain ⟨w,pre,len,out⟩ := event.ctx.outgoing chain cut.trace seed pos event.pair.first
  obtain ⟨w',_,len',sub',_,_,_,fixed'⟩ := chain.final_digit cut.trace seed pos event.pair.first
  have before := (show w' <+: w' ++ [_] from ⟨_,rfl⟩).trans sub'
  have id := (shorter_prefix before pre (by omega)).eq_of_length (by omega)
  subst w'
  have le : offset i time tail k ≤ offset i time tail m := by
    rcases km.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (last _ lt).le
  have pre' := shorter_prefix (fixed (m+1) (by omega)) (fixed' (m+1) (by omega))
    (by simp only [List.length_append,List.length_singleton];omega)
  have endAt := (cut.critical h).tip_large
  let b := tip (x h)-1
  have id : tip (x h) = b+1 := by unfold b;omega
  have ev : v = v.dropLast ++ [b+1] := by
    have eq := word_tip (cut.critical h).toNode
    rw [id,form,List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil ne,
      List.append_assoc (p ++ u),List.cons_append] at eq
    exact (List.cons.inj (List.append_cancel_left eq)).2
  have low := cut.trace.lowered_prefix seed event.after
  rw [out,← List.cons_append,← List.append_assoc,List.dropLast_concat,tip_end,id,form,
    List.dropLast_append_of_ne_nil (by simp),List.dropLast_cons_of_ne_nil ne,Nat.add_sub_cancel,
    List.append_assoc,List.append_assoc (p ++ u),List.cons_append] at low
  refine ⟨t,v.dropLast,y,b,ev,size,sub,left,?_,cap⟩
  obtain ⟨s,es⟩ := low
  rw [List.append_assoc] at es
  have right : w ++ [r (time m)-1] <+: v.dropLast ++ [b] := by
    refine ⟨s,?_⟩
    simpa using (List.cons.inj (List.append_cancel_left es)).2
  obtain ⟨s,es⟩ := pre'.trans right
  exact ⟨s,by simp [← es]⟩

/-- The 1-Y marker three selects the original root. The location uses
the oldest deleted block, even if many visits separate k and m. -/
theorem IntervalFault.three (event : IntervalFault x i r time tail p u 3 m l h j q d row)
    (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (old : AtContext x time tail 3 k p) (last : FinalChange i time tail k)
    (km : k ≤ m) (ins : ∀ y ∈ u, 3 ≤ y) :
    q = 0 ∧ d = 1 ∧ row = 0 ∧ j = p.length + offset i time tail k ∧
      ∃ t : Word, ∃ y, t.length+1 = offset i time tail k ∧ t ++ [y] <+: tail k ∧
        r (time k) ≤ y ∧ digit (eraseAt p u (x h)) j + y ≤ digit (x h) j + (r (time k)-1) := by
  obtain ⟨rfl,rfl,rfl⟩ := event.failure.three_plan
  obtain ⟨g,_,plan,other,_,_,v,_,form,_,ne,hi,mis⟩ := event.failure
  obtain ⟨t,s,y,b,ev,size,pre,sub,low,cap⟩ :=
    event.columns cut chain (by decide) old last km form ne
  have big := (cut.critical h).toNode
  rw [form,eraseAt_eq] at g plan ⊢
  rw [form] at big other
  obtain ⟨eq,gap⟩ := g.lift_split big plan other (by decide) ins hi ev sub low (by
    have := (cut.trace (time k)).2.1;omega) (by simp) mis.earlier mis.different
  rw [List.length_cons,size] at eq
  exact ⟨rfl,rfl,rfl,eq,t,y,size,pre,cap,gap⟩

/-- At marker three every old permanent position forces a later single
gap large enough for the entire old context plus that position. -/
theorem Cut.three_record_gap (cut : Cut x i r) (chain : TailChain x 3 time tail)
    (old : AtContext x time tail 3 k p) (last : FinalChange i time tail k) :
    ∃ m ≥ k, ∃ l h u,
      IntervalFault x i r time tail p u 3 m l h (p.length + offset i time tail k) 0 1 0 ∧
      offset i time tail m + ((x h).length - (x (time m+1)).length) +
        (p.length + offset i time tail k) ≤ offset i time tail l ∧
      (∀ t, time m < t → t ≤ h → 5 < tip (x t)) ∧
      ∃ t : Word, ∃ y, t.length+1 = offset i time tail k ∧ t ++ [y] <+: tail k ∧
        r (time k) ≤ y ∧ digit (eraseAt p u (x h)) (p.length + offset i time tail k) + y ≤
          digit (x h) (p.length + offset i time tail k) + (r (time k)-1) := by
  obtain ⟨f,first⟩ := chain.context 0
  obtain ⟨m,km,l,h,j,q,d,row,u,event,ins,_⟩ := cut.interval_fault chain first old last
  obtain ⟨rfl,rfl,rfl,rfl,bound⟩ := event.three cut chain old last km ins
  exact ⟨m,km,l,h,u,event,event.fits,event.high cut chain,bound⟩

end Googology.Y.One.Spine
