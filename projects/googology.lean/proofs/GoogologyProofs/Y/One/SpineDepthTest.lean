import GoogologyProofs.Y.One.SpineDepthDrop

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {a m j : ℕ}

/-- The same old root cannot be visited again without a lower tip
somewhere on the intervening segment, including the second visit. -/
def Dips (x : ℕ → Word) (j : ℕ) : Prop :=
  ∃ q, ∀ k > q, RowScan.root (x k) = some j →
    ∀ l > k, ∀ p ≤ j, RowScan.root (x l) = some p →
      ∃ s, k < s ∧ s ≤ l ∧ tip (x s) < tip (x k)

theorem Cut.return_dips (c : Cut x i r) (h : Missing x a m) (lo : 2 < a)
    (many : Often (Settles x (a+1))) (ret : Returns x j) : Dips x j := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨q,lock⟩ := c.locked h lo.le many ret
  have unit := ((c.anchor_data h lo.le many ret).2.resolve_left (by intro e;omega)).2
  have live := (c.root_band h.floor many ret).1
  refine ⟨max q m,fun k lt hit l kl p pj later => ?_⟩
  have profile := ((lock k (by omega) hit).resolve_left (by intro e;omega)).2
  have one : (initial (x k)).next.value j = 1 := by
    rw [prefix_difference ((c.trace.keep z (by omega : m ≤ k)).trans (List.dropLast_prefix _)) live,
      ← prefix_difference (List.dropLast_prefix (x m)) live]
    exact unit
  obtain ⟨u,ju,edge,diff⟩ := profile.row_one one
  exact c.trace.drop_after_two z kl edge diff (pj.trans ju) later

/-- These tests refer only to digit instructions, finite searches
and their recurrence. No accessibility predicate occurs in them. -/
structure SearchLaws (x : ℕ → Word) : Prop where
  recurrent : ∀ j, Returns x j → ∃ d u, Often (fun k => Profile (x k) j d u)
  bounded : ∀ b l, AboveFrom x b l → Often (Settles x b) →
    ∃ q ≥ l, ∀ k > q, ∀ j, Returns x j → ∀ d u, Profile (x k) j d u → Budget (x l) j b d u
  nearest : ∀ a m, Missing x a m → 2 ≤ a → Often (Settles x (a+1)) →
    ∀ j, Returns x j → Locked x a j ∧ (2 < a → Dips x j)

theorem Cut.search_laws (c : Cut x i r) : SearchLaws x := by
  obtain ⟨n,z⟩ := c.seed
  exact ⟨fun _ => c.trace.fixed_profile z,fun _ _ => c.late_budget,
    fun _ _ h lo many _ ret => ⟨c.locked h lo many ret,fun u => c.return_dips h u many ret⟩⟩

theorem depth_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ TipCandidate x i r ∧ SearchLaws x := by
  refine ⟨fun wf ⟨n,x,i,r,z,t,_⟩ => tip_test.mp wf ⟨n,x,i,r,z,t⟩,fun h => ?_⟩
  apply cut_criterion.mpr
  rintro ⟨x,i,r,c⟩
  obtain ⟨n,z⟩ := c.seed
  exact h ⟨n,x,i,r,z,c.tip_candidate,c.search_laws⟩

theorem depth_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ TipCandidate x i r ∧ SearchLaws x := by
  refine ⟨fun wf ⟨x,i,r,z,t,_⟩ => tip_four.mp wf ⟨x,i,r,z,t⟩,fun h => ?_⟩
  by_contra bad
  obtain ⟨x,i,r,c⟩ := Cut.exists_of_failure (fun wf => bad (wf.apply _))
  obtain ⟨n,z⟩ := c.seed
  have first := c.critical 0
  rw [z] at first
  have four : Critical ([1] ++ [4]) :=
    ⟨seed_node 1,by rw [show [1] ++ [4] = [1,1+3] from rfl,seed_read];exact ⟨_,three_accessible⟩,
     fun ready => bad ((ready_iff (One.seed 2).property).mp ready)⟩
  rw [Critical.same_digit (p := [1]) (a := n+3) first four] at z
  exact h ⟨x,i,r,z,c.tip_candidate,c.search_laws⟩

end Googology.Y.One.Spine
