import GoogologyProofs.Y.One.SpineInnerTip

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b c d row j : ℕ} {f : Word}

/-- The real critical state at the recurrent inner minimum copies from
the preceding occurrence in the stable tail, strictly after the outer
marker. The location of that inner root is unbounded. -/
theorem Cut.inner_copy (cut : Cut x i r) (chain : TailChain x a time tail)
    (rep : RecursDigit tail b) (floor : StableFloor tail b c) (N : ℕ) :
    ∃ k ≥ N, ∃ h q p s, time k < h ∧ h < time (k+1) ∧ FinalChange i time tail k ∧
      AtContext x time tail a (k+1) q ∧ N ≤ p.length ∧
      StablePrefix tail (p ++ (b :: s) ++ [b]) ∧ (∀ y ∈ s, b < y) ∧
      x h = q ++ (a :: p) ++ (b :: s) ++ [b+1] ∧ Plain (x h) ∧
      RowScan.root (x h) = some (q.length + 1 + p.length) := by
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at this;omega
  obtain ⟨m,late,w,mw,old⟩ := rep (max c N)
  have big := chain.stable_high old b (by simp)
  obtain ⟨k,lk,h,q,u,lo,hi,final,ctx,long,st,form⟩ :=
    chain.inner_tip cut.trace seed pos rep floor (w.length+1)
  obtain ⟨v,eq⟩ := old.compare (st.sub (show u <+: u ++ [b] from ⟨_,rfl⟩)) (by simp;omega)
  rw [List.append_assoc,List.singleton_append] at eq
  obtain ⟨z,s,split,miss⟩ := last_mark (show b ∈ b :: v by simp)
  have high : ∀ y ∈ s, b < y := by
    have low := floor _ st
    rw [← eq,List.append_assoc w,List.drop_append_of_le_length (by omega : c ≤ w.length),
      split] at low
    intro y mem
    exact lt_of_le_of_ne (low y (by simp [mem])) (by rintro rfl;contradiction)
  let p := w ++ z
  have id : u = p ++ b :: s := by rw [← eq,split];simp [p]
  have state : x h = q ++ (a :: p) ++ (b :: s) ++ [b+1] := by rw [form,id];simp
  have g := (cut.critical h).toNode
  obtain ⟨r',hit,_⟩ := RowScan.active (legal g.std)
    (show (x h).length = (x h).length-1+1 by
      have := List.length_pos_iff.mpr g.single.1;omega) g.active
  have root := hit
  have leg := legal g.std
  rw [state] at root leg
  have place := unit_root (by omega) high leg root
  refine ⟨k,by omega,h,q,p,s,lo,hi,final,ctx,by simp [p];omega,by rw [id] at st;exact st,
    high,state,⟨_,b,s,by omega,high,state⟩,?_⟩
  rw [hit,place,List.length_append,List.length_cons]
  congr 1
  omega

/-- The bounded-height alternative has both an inner descending
sequence and actual periodic instructions at the same higher floor. -/
theorem Cut.nested_restart (cut : Cut x i r) (chain : TailChain x a time tail)
    (left : j < f.length) (many : Often (fun n => RestartAt f a tail j d row n b)) :
    ∃ y, a+1 < y ∧ y < b ∧ RecursDigit tail y ∧
      (∃ c N, c ≤ N ∧ StableFloor tail y c ∧
        ∃ p s, MarkerBlocks tail y N p s ∧ Antitone s ∧
          ∃ l : ℕ → ℕ, StrictMono l ∧ StrictAnti (s ∘ l)) ∧
      (∀ N, ∃ h ≥ N, ∃ q ≥ N, tip (x h) = y+1 ∧ Plain (x h) ∧ RowScan.root (x h) = some q) := by
  obtain ⟨z,_,zb,rep⟩ := cut.lower_recurrence chain left many
  obtain ⟨y,ay,yz,c,N,past,floor,p,s,blocks,anti,drop⟩ := cut.inner_descent chain (b := z) rep
  have len : StrictMono (fun k => (p k).length) := by
    apply strictMono_nat_of_lt_succ
    intro k
    simp [blocks.next k]
  have recurring : RecursDigit tail y := fun m => ⟨m,le_rfl,p m,len.id_le m,blocks.stable m⟩
  refine ⟨y,ay,yz.trans_lt zb,recurring,⟨c,N,past,floor,p,s,blocks,anti,drop⟩,fun m => ?_⟩
  obtain ⟨k,mk,h,q,u,v,kh,_,_,_,mu,_,_,form,plain,hit⟩ := cut.inner_copy chain recurring floor m
  have bound : k ≤ time k := chain.rises.id_le k
  exact ⟨h,(mk.trans bound).trans kh.le,q.length+1+u.length,by omega,
    by rw [form,tip_end],plain,hit⟩

end Googology.Y.One.Spine
