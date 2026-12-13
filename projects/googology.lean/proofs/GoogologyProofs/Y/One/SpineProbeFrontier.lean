import GoogologyProofs.Y.One.SpineProbeReturn

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p f w s : Word} {a k n : ℕ}

/-- The last supported column precedes the marker: neither the marker
nor any entry of its tail can be the smaller anchor. -/
theorem Node.near_anchor (g : Node w) (form : w.dropLast = p ++ (a+1) :: s)
    (high : ∀ y ∈ s, a+1 < y) (one : [1] <+: w.dropLast)
    (level : frontier w.dropLast = a) (lo : 2 < a) : NearAnchor p (a+1) := by
  obtain ⟨u,t,eq,hi,case⟩ := anchor_form g level one
  have ch : Chain u (a-1) := by
    apply case.resolve_left
    rintro rfl
    rw [eq] at one
    obtain ⟨v,h⟩ := one
    have e : 1 = a-1 := (List.cons.inj h).1
    omega
  have first : u ++ [a-1] <+: w.dropLast := ⟨t,by simp [eq]⟩
  have pre : p <+: w.dropLast := ⟨_,form.symm⟩
  have before : u.length < p.length := by
    by_contra! le
    obtain ⟨v,h⟩ := shorter_prefix pre (show u <+: w.dropLast from ⟨_,eq.symm⟩) le
    rw [← h,List.append_assoc] at eq
    have hit : a-1 ∈ (a+1) :: s := by
      rw [List.append_cancel_left (form.symm.trans eq)]
      simp
    have := high _ ((List.mem_cons.mp hit).resolve_left (by omega))
    omega
  obtain ⟨v,ev⟩ := shorter_prefix first pre (by simp;omega)
  have id : p = u ++ (a-1) :: v := by simpa using ev.symm
  rw [id,List.append_assoc,List.cons_append] at form
  have same := (List.cons.inj (List.append_cancel_left (form.symm.trans eq))).2
  rw [← same,List.forall_mem_append] at hi
  exact ⟨u,v,a-1,by omega,id,ch,hi.1⟩

theorem Cut.frontier_anchor (cut : Cut x i r) (chain : TailChain x (a+1) time tail)
    (first : AtContext x time tail (a+1) 0 f)
    (level : frontier (x (time 0)).dropLast = a) (lo : 2 < a) : NearAnchor f (a+1) := by
  obtain ⟨n,seed⟩ := cut.seed
  have one : [1] <+: (x (time 0)).dropLast := by
    have pre := cut.trace.keep seed (Nat.zero_le (time 0))
    rw [seed] at pre
    exact pre
  apply (cut.critical (time 0)).toNode.near_anchor _ (chain.high 0) one level lo
  rw [show x (time 0) = _ from first,List.dropLast_concat]

/-- When the least recurrent settled value is exactly one above
the missing level (> 2), every old context has a fixed rejection. -/
theorem Cut.nearest_fixed (cut : Cut x i r) (chain : TailChain x (a+1) time tail)
    (missing : Missing x a n) (late : n ≤ time 0) (lo : 2 < a)
    (ctx : AtContext x time tail (a+1) k p) :
    ∃ u y m, Barrier (p ++ [a+1]) tail u y m := by
  obtain ⟨f,first⟩ := chain.context 0
  have anchor := cut.frontier_anchor chain first (missing _ late).1 lo
  exact cut.near_barrier chain first anchor ctx

end Googology.Y.One.Spine
