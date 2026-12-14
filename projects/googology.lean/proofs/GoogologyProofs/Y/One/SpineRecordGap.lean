import GoogologyProofs.Y.One.SpineChoiceClock

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a k l m n h j q d row : ℕ} {p u f : Word}

/-- 删除从固定的旧上下文到标记（紧随最后一个被接纳的选择）
之间的整段历史。第一个失败的步骤出现在该选择之后的实际
区间内，而不是在更晚的访问处。 -/
theorem Cut.interval_fault (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (old : AtContext x time tail a k p)
    (last : FinalChange i time tail k) :
    ∃ m ≥ k, ∃ l h j q d row u, IntervalFault x i r time tail p u a m l h j q d row ∧
      (∀ y ∈ u, a ≤ y) ∧ q < f.length ∧ p.length-q ≤ j := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have high := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at high;omega
  have pos := Nat.zero_lt_of_lt lo
  obtain ⟨m,km,l,pair,ok,bad⟩ := cut.last_admitted chain old last
  obtain ⟨v,new⟩ := chain.context (m+1)
  have pad := (chain.padding cut.trace seed lo first old).1
  obtain ⟨u,rfl,run⟩ := chain.runway_to cut.trace seed lo old pad (by omega) new
  obtain ⟨w,pre,size,out⟩ := new.outgoing chain cut.trace seed pos pair.first
  obtain ⟨short,ready⟩ := ok.start cut chain old km pair.first run.single pre size
  have init : eraseAt p u (x (time m+1)) = p ++ a :: (w ++ [r (time m)]) := by
    rw [out,eraseAt_eq]
  have start : Node (eraseAt p u (x (time m+1))) := by rwa [init]
  have floor := (chain.above_start cut.trace seed).later
    ((chain.rises.monotone (Nat.zero_le m)).trans (Nat.le_succ _))
  have band := floor.band cut out (fun _ hy => (chain.high m _ (pre.mem hy)).le)
  obtain ⟨h,after,prev,_,j,q,d,row,fault⟩ :=
    cut.trace.fault seed pos run.inserted floor start (by rwa [init]) band
  have loc := pair.locate chain cut.trace seed pos new bad start after prev fault
  have dist := (fault.distance (cut.critical h).toNode pos run.inserted).1
  refine ⟨m,km,l,h,j,q,d,row,u,loc,run.inserted,?_,dist⟩
  obtain ⟨z,rfl,high,_⟩ := chain.context_extension cut.trace seed lo first old
  have inside := fault.left
  have bound := fault.cost.2
  by_contra! ge
  rw [List.length_append] at inside
  have idx : q-f.length < z.length := by omega
  simp only [initial,List.getElem?_append_right ge,List.getElem?_eq_getElem idx,Option.getD_some]
    at bound
  have := high _ (List.getElem_mem idx)
  omega

/-- 区间中任何位置的低尖端都必须严格在整段间隙已由新稳定的
列付清之后才被到达。 -/
theorem Consecutive.low_delay (pair : Consecutive i time tail m l)
    (cut : Cut x i r) (chain : TailChain x a time tail)
    (after : time m < h) (before : h < time (m+1)) (low : tip (x h) = a+2) :
    offset i time tail l < offset i time tail m +
      ((x h).length - (x (time m+1)).length) := by
  obtain ⟨t,mt,small⟩ := cut.low_backtrack chain after before low
  exact (pair.minimum t mt).trans_lt small

theorem IntervalFault.high (event : IntervalFault x i r time tail p u a m l h j q d row)
    (cut : Cut x i r) (chain : TailChain x a time tail) :
    ∀ t, time m < t → t ≤ h → a+2 < tip (x t) := by
  obtain ⟨n,seed⟩ := cut.seed
  intro t mt th
  refine lt_of_le_of_ne (chain.between m t mt (th.trans_lt event.before)) ?_
  intro eq
  have low := event.pair.low_delay cut chain mt (th.trans_lt event.before) eq.symm
  have le : (x t).length ≤ (x h).length := (cut.trace.grows seed).monotone th
  have := event.fits
  omega

/-- 任意晚的连续永久位置之间相隔任意远。在较早的访问与紧接着的
下一次访问之间的真实读取为该间隙作见证，即使存在临时的
编辑也是如此。 -/
theorem Cut.long_record_gaps (cut : Cut x i r) (chain : TailChain x a time tail) (b : ℕ) :
    ∃ m ≥ b, ∃ l h j q d row p u,
      IntervalFault x i r time tail p u a m l h j q d row ∧ b < j ∧
      offset i time tail m + b < offset i time tail l ∧
      (∀ t, time m < t → t ≤ h → a+2 < tip (x t)) ∧
      ∀ t, time m < t → t < time (m+1) → tip (x t) = a+2 →
        b+1 < (x t).length - (x (time m+1)).length := by
  obtain ⟨n,seed⟩ := cut.seed
  have lo : 1 < a := by
    have high := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at high;omega
  obtain ⟨k,bk,last⟩ := (chain.residues cut.trace seed (by omega)).final_changes b
  obtain ⟨f,first⟩ := chain.context 0
  obtain ⟨p,old⟩ := chain.context k
  have grow := (chain.padding cut.trace seed lo first old).2
  obtain ⟨m,km,l,h,j,q,d,row,u,event,_,left,dist⟩ := cut.interval_fault chain first old last
  have fits := event.fits
  refine ⟨m,bk.trans km,l,h,j,q,d,row,p,u,event,by omega,by omega,event.high cut chain,?_⟩
  intro t mt endAt low
  have := event.pair.low_delay cut chain mt endAt low
  omega

end Googology.Y.One.Spine
