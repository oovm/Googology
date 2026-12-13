import GoogologyProofs.Y.One.SpineDepthTrace

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a m j : ℕ}

/-- If the very next level recurs, every returning root is the
supported anchor. Its first difference depends only on the missing level. -/
theorem Cut.anchor_data (c : Cut x i r) (h : Missing x a m) (lo : 2 ≤ a)
    (many : Often (Settles x (a+1))) (ret : Returns x j) :
    (initial (x m)).value j = a-1 ∧
      ((a = 2 ∧ j = 0 ∧ (initial (x m)).next.value j = 0) ∨
       (2 < a ∧ (initial (x m)).next.value j = 1)) := by
  obtain ⟨n,z⟩ := c.seed
  have one : [1] <+: (x m).dropLast := by
    have pre := c.trace.keep z (Nat.zero_le m)
    rw [z] at pre
    exact pre
  have g := (c.critical m).toNode
  obtain ⟨p,s,form,high,ch⟩ := anchor_form g (h _ le_rfl).1 one
  obtain ⟨l,le,seen⟩ := c.seen_later many m
  obtain ⟨k,kl,hit⟩ := ret l
  have id := c.anchor_hit h form high ch (seen k kl) (le.trans kl) hit
    (c.root_band h.floor many ret).1
  subst j
  have pre : p ++ [a-1] <+: x m := by
    apply List.IsPrefix.trans _ (List.dropLast_prefix _)
    rw [form]
    exact ⟨s,by simp⟩
  rw [prefix_value_eq pre (by simp),prefix_difference pre (by simp)]
  refine ⟨by simp [initial],?_⟩
  rcases ch with rfl|chain
  · have eq := prefix_value_eq one (by simp : 0 < [1].length)
    rw [form] at eq
    simp [initial] at eq
    have zero : (initial [a-1]).parent 0 = none := by
      rw [Layer.parent,Layer.seek,dite_eq_right (Nat.not_lt_zero _)]
    exact .inl ⟨by omega,rfl,by simp only [List.nil_append,List.length_nil,Layer.next,zero]⟩
  · have large := chain.large
    exact .inr ⟨by omega,chain.unit (prefix_standard g.std pre)⟩

/-- All sufficiently late selections of this root have the same
depth and row, not just a subsequence of those selections. -/
def Locked (x : ℕ → Word) (a j : ℕ) : Prop :=
  ∃ q, ∀ k > q, RowScan.root (x k) = some j →
    (a = 2 ∧ j = 0 ∧ Profile (x k) j 1 0) ∨ (2 < a ∧ Profile (x k) j 0 1)

theorem Cut.locked (c : Cut x i r) (h : Missing x a m) (lo : 2 ≤ a)
    (many : Often (Settles x (a+1))) (ret : Returns x j) : Locked x a j := by
  obtain ⟨val,split⟩ := c.anchor_data h lo many ret
  obtain ⟨q,_,budget⟩ := c.late_budget h.floor many
  refine ⟨q,fun k lt hit => ?_⟩
  obtain ⟨d,u,p⟩ := (c.critical k).toNode.profile hit
  have cases := (budget k lt j ret d u p).2.2 (by omega)
  rcases cases with ⟨rfl,rfl,one⟩|⟨rfl,rfl,ne⟩
  · exact .inr ⟨by rcases split with h|h <;> omega,p⟩
  · obtain ⟨eq,zero,_⟩ := split.resolve_right fun t => ne t.2
    exact .inl ⟨eq,zero,p⟩

end Googology.Y.One.Spine
