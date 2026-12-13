import GoogologyProofs.Y.One.SpineReplayFirst

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {p s f v : Word} {a l k j q m b t n : ℕ}

theorem FirstPass.anchor (pass : FirstPass x i r p s a l k j q)
    (c : Cut x i r) (form : p = f ++ [b] ++ v) (gap : b+2 = a) (hi : ∀ z ∈ v, a ≤ z) :
    q = f.length := by
  obtain ⟨fault,val,_⟩ := pass.replay.bounds
  have left := fault.bounds.1
  have le : q ≤ f.length := by
    rw [form] at fault
    simpa using fault.pinned hi
  obtain ⟨_,_,_,w,_⟩ := fault
  obtain ⟨_,_,eq,_⟩ := w.mismatch
  have pre : p <+: x k := by rw [eq];exact ⟨_,(List.append_assoc _ _ _).symm⟩
  have base : f ++ [b] <+: x k := (show f ++ [b] <+: p by rw [form];exact ⟨_,rfl⟩).trans pre
  refine le.antisymm (le_of_not_gt fun lt => ?_)
  have bound := base.length_le
  rw [List.length_append,List.length_singleton] at bound
  have smaller := (c.critical k).toNode.root_minimum pass.passed.1 lt bound
  rw [prefix_value_eq pre left,prefix_value_eq base (by simp : f.length < (f ++ [b]).length),
    show (initial (f ++ [b])).value f.length = b by simp [initial]] at smaller
  omega

theorem TailChain.above_start (chain : TailChain x a time tail) (tr : Trace x i r)
    (seed : x 0 = [1,n+3]) : AboveFrom x a (time 0) := by
  apply (tr.above_iff seed).mpr
  intro z le
  have reach : ∃ h, z ≤ time h := ⟨z,chain.rises.id_le z⟩
  rcases (Nat.find_spec reach).eq_or_lt with eq|lt
  · rw [eq,(chain.visits _).tip_eq];omega
  have pos : 0 < Nat.find reach := Nat.pos_of_ne_zero fun e => by rw [e] at lt;omega
  have before := Nat.find_min reach (Nat.sub_lt pos (Nat.zero_lt_one))
  have large := chain.between (Nat.find reach-1) z (lt_of_not_ge before)
    (by rw [Nat.sub_add_cancel pos];exact lt)
  omega

/-- All visits on this chain have the same crossing root. The first
crossing times are measured on the original program clock. -/
def PassageLaw (x : ℕ → Word) (i r time : ℕ → ℕ) (tail : ℕ → Word) (a : ℕ) : Prop :=
  ∃ q : ℕ, ∃ j fail : ℕ → ℕ, StrictMono j ∧ Monotone fail ∧
    ∀ k p, AtContext x time tail a k p →
      FirstPass x i r p (tail k) a (time k) (fail k) (j k) q

theorem Cut.passage_law (c : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) (anchor : NearAnchor f a) :
    PassageLaw x i r time tail a := by
  obtain ⟨n,seed⟩ := c.seed
  have floor := chain.above_start c.trace seed
  obtain ⟨base,z,b,gap,form,ch,hi⟩ := anchor
  have lo : 1 < a := by omega
  have each (k : ℕ) : ∃ j fail, ∀ p, AtContext x time tail a k p →
      FirstPass x i r p (tail k) a (time k) fail j base.length := by
    obtain ⟨p,ctx⟩ := chain.context k
    obtain ⟨pad,eq,ins,_⟩ := chain.context_extension c.trace seed lo first ctx
    have anc : NearAnchor f a := ⟨base,z,b,gap,form,ch,hi⟩
    have near : NearAnchor p a := eq.symm ▸ anc.extend ins
    obtain ⟨fail,j,q,pass⟩ := c.first_pass near (chain.high k) ctx
      (floor.later ((chain.rises.monotone (Nat.zero_le k)).trans (Nat.le_succ _)))
    have root := pass.anchor (v := z ++ pad) (f := base) c (by simp [eq,form])
      gap.symm (List.forall_mem_append.mpr ⟨hi,ins⟩)
    exact ⟨j,fail,fun y cy => by rw [cy.unique ctx,← root];exact pass⟩
  choose j fail hit using each
  have inc : StrictMono j := by
    intro k m km
    obtain ⟨p,old⟩ := chain.context k
    obtain ⟨v,later⟩ := chain.context m
    have sub := (chain.earlier_block c.trace seed (by omega) old later km).length_le
    rw [List.length_append,List.length_cons] at sub
    obtain ⟨one,_,e,_⟩ := (hit k _ old).replay.bounds
    obtain ⟨_,_,g,_⟩ := (hit m _ later).replay.bounds
    have q := one.bounds.1
    have rem : i (time k) % ((tail k).length+1) < (tail k).length+1 :=
      Nat.mod_lt _ (by omega)
    omega
  refine ⟨base.length,j,fail,inc,?_,hit⟩
  intro k m km
  rcases km.eq_or_lt with rfl|lt
  · exact le_rfl
  obtain ⟨p,old⟩ := chain.context k
  obtain ⟨v,later⟩ := chain.context m
  exact (hit k _ old).ordered (hit m _ later) (chain.rises lt) (inc lt)

end Googology.Y.One.Spine
