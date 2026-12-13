import GoogologyProofs.Y.One.SpineInnerRoute

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail P S : ℕ → Word}
variable {a b c N : ℕ}

/-- A uniform threshold for all adjacent strict drops, not a choice
of unrelated low tips. The index k is the last visit touching J. -/
theorem Cut.drop_routes (cut : Cut x i r) (chain : TailChain x a time tail)
    (floor : StableFloor tail b c) (blocks : MarkerBlocks tail b N P S) :
    ∃ M, ∀ j ≥ M, S (j+1) < S j →
      ∃ k l h p q w, Consecutive i time tail k l ∧
        offset i time tail k ≤ (P (j+2)).length+1 ∧
        (P (j+2)).length+1 < offset i time tail l ∧
        AtContext x time tail a (k+1) p ∧ AtContext x time tail a (l+1) q ∧
        time k < h ∧ h < time (k+1) ∧
        x h = p ++ (a :: P (j+2)) ++ [b+1] ∧ Plain (x h) ∧
        (∀ m > k, ∀ z, AtContext x time tail a (m+1) z →
          ¬Standard (z ++ (a :: P (j+2)) ++ [b+1])) ∧
        w.length+1 = offset i time tail l ∧ StablePrefix tail (w ++ [r (time l)-1]) ∧
        AboveSteps b (p ++ (a :: w) ++ [r (time l)]) (x h) ∧
        Ready (p ++ (a :: w) ++ [r (time l)]) ∧
        x (time l+1) = q ++ (a :: w) ++ [r (time l)] := by
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have big := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at big;omega
  have res := chain.residues cut.trace seed pos
  obtain ⟨m,late⟩ := res c
  have len : StrictMono (fun j => (P j).length) := by
    apply strictMono_nat_of_lt_succ
    intro j
    simp [blocks.next j]
  refine ⟨offset i time tail m,fun j mj drop => ?_⟩
  have large : j+2 ≤ (P (j+2)).length := len.id_le _
  obtain ⟨k,mk,le,last⟩ := res.last_touch
    (show offset i time tail m ≤ (P (j+2)).length+1 by omega)
  obtain ⟨l,pair⟩ := res.consecutive (show FinalChange i time tail k from
    fun t kt => le.trans_lt (last t kt))
  obtain ⟨p,old⟩ := chain.context (k+1)
  obtain ⟨q,new⟩ := chain.context (l+1)
  have st := blocks.stable (j+2)
  have past : c < offset i time tail k := late k mk
  have actual : ∃ h, time k < h ∧ h < time (k+1) ∧ x h = p ++ (a :: P (j+2)) ++ [b+1] := by
    rw [blocks.next (j+1),blocks.next j] at st le last ⊢
    obtain ⟨h,lo,hi,state⟩ := chain.changed_tip cut.trace seed pos floor st
      (blocks.high j) (blocks.high (j+1)) drop.ne past le last old
    exact ⟨h,lo,hi,by simpa using state⟩
  obtain ⟨h,lo,hi,state⟩ := actual
  have upper := last l pair.later
  have blocked := (cut.raised_position chain st le last old).2.2
  have big := chain.stable_high st b (by simp)
  have plain : Plain (x h) := by
    rw [blocks.next (j+1)] at state
    exact ⟨p ++ a :: P (j+1),b,S (j+1),by omega,blocks.high _,by simpa using state⟩
  obtain ⟨w,size,next,path,ready,out,_⟩ := pair.inner_route cut chain floor old new
    (by omega) st upper state
  exact ⟨k,l,h,p,q,w,pair,le,upper,old,new,lo,hi,state,plain,blocked,size,next,path,ready,out⟩

end Googology.Y.One.Spine
