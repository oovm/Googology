import GoogologyProofs.Y.One.SpineLiftTest

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k : ℕ} {u : Word}

/-- A successor at position j forces a future edit strictly before j.
Editing j itself cannot raise its value to the stable minimum a+2. -/
theorem Cut.successor_backtrack (cut : Cut x i r) (chain : TailChain x a time tail)
    (pre : u ++ [a+1] <+: tail k) : ∃ l ≥ k, offset i time tail l ≤ u.length := by
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big
    omega
  by_contra! far
  have same := chain.keep_prefix cut.trace seed pos
    ((show u <+: u ++ [a+1] from ⟨_,rfl⟩).trans pre) far
  obtain ⟨w,len,m,st⟩ := stable_length chain.falls (u.length+1)
  let l := max m (k+1)
  have after : k < l := le_max_right m (k+1)
  have here := st l (le_max_left _ _)
  obtain ⟨v,e⟩ := shorter_prefix (same l after.le) here (by omega)
  rw [← e,List.length_append] at len
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show v.length = 1 by omega)
  have gap := (cut.shield_law chain).floor_gap chain (show StablePrefix tail w from ⟨m,st⟩)
    b (by rw [← e];simp)
  rw [← e] at here
  obtain ⟨s,old⟩ := pre
  obtain ⟨t,new⟩ := here
  have below := chain.falls after
  rw [← old,← new,List.append_assoc,List.append_assoc] at below
  exact below.not_ge (le_of_lt (at_digit gap))

/-- A low tip reached after growing by D columns forces an edit
strictly before R+D, even if the read at the low tip is arbitrarily long. -/
theorem Cut.low_backtrack (cut : Cut x i r) (chain : TailChain x a time tail)
    {h : ℕ} (lo : time k < h) (hi : h < time (k+1)) (low : tip (x h) = a+2) :
    ∃ l > k, offset i time tail l <
      offset i time tail k + ((x h).length - (x (time k+1)).length) := by
  obtain ⟨n,seed⟩ := cut.seed
  let m := time k
  let b := time (k+1)
  have pos : 0 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big
    omega
  have large : a < r m := by
    have eq : tip (x (m+1)) = r m := by rw [(cut.trace m).2.2.2,tip_end]
    have small : m+1 < b := lt_of_le_of_lt lo hi
    have := chain.between k (m+1) (Nat.lt_succ_self m) small
    omega
  obtain ⟨p,form,high⟩ := chain.visits k
  have node := cut.trace.node seed m
  have run : machine.exec (x m) (i m,r m) (x (m+1)) := cut.trace m
  change x m = _ at form
  rw [form] at node run
  obtain ⟨d,z,y,sub,_,_,rem,out⟩ := floor_offset pos high node run large
  let q := p ++ Prime.copies (a :: tail k) d
  have head : (x (m+1)).dropLast = q ++ a :: z := by
    rw [out,← List.cons_append,← List.append_assoc,List.dropLast_concat]
  obtain ⟨s,es,hs,len,_⟩ := cut.trace.interval_tail seed head (show m+1 ≤ h from lo)
    (fun j l u => chain.between k j l (u.trans hi))
  obtain ⟨v,ev,hv,_,start⟩ := cut.trace.interval_tail seed es hi.le
    (fun j l u => chain.between k j (lo.trans_le l) u)
  have inside : ∀ t ∈ z, a < t := fun _ h => high _ (sub.mem (by simp [h]))
  have tipB : tip (x b) = a+1 := (chain.visits _).tip_eq
  have visit : AtFloor (x b) a (z ++ s ++ v) :=
    ⟨q,by rw [← ev,← tipB];exact word_tip (cut.trace.node seed b),
      List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨inside,hs⟩,hv⟩⟩
  have first := start hi
  rw [low,show a+2-1 = a+1 by omega] at first
  have pre : (z ++ s) ++ [a+1] <+: tail (k+1) := by
    rw [(chain.visits (k+1)).unique visit]
    obtain ⟨t,et⟩ := first
    exact ⟨t,by rw [List.append_assoc,et]⟩
  obtain ⟨l,kl,le⟩ := cut.successor_backtrack chain pre
  have size : offset i time tail k = z.length+1 := rem
  rw [List.length_append] at le
  refine ⟨l,kl,?_⟩
  change _ < _ + ((x h).length - (x (m+1)).length)
  omega

/-- In particular the final unit instruction of the finite scripts
cannot immediately follow a permanent change. -/
theorem Cut.unit_backtrack (cut : Cut x i r) (chain : TailChain x a time tail)
    (unit : i (time k+1) = 1) (choice : r (time k+1) = a+2) :
    ∃ l > k, offset i time tail l ≤ offset i time tail k := by
  by_contra! far
  have last : FinalChange i time tail k := far
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big
    omega
  obtain ⟨_,_,_,_,_,_,lt,_⟩ := chain.final_digit cut.trace seed pos last
  have step := (cut.trace (time k+1)).2.2.2
  have low : tip (x (time k+1+1)) = a+2 := by rw [step,tip_end,choice]
  have later : time k+1+1 < time (k+1) := by
    have endTip := (chain.visits (k+1)).tip_eq
    exact lt_of_le_of_ne lt fun e => by rw [e,endTip] at low;omega
  obtain ⟨l,kl,back⟩ := cut.low_backtrack chain (by omega) later low
  have g := cut.critical (time k+1)
  have len := congrArg List.length step
  rw [List.length_append,List.length_singleton,length g.std g.active,unit] at len
  have := List.length_pos_iff.mpr g.single.1
  have := far l kl
  omega

end Googology.Y.One.Spine
