import GoogologyProofs.Y.One.SpineMarkerBlocks

namespace Googology.Y.One.Spine
open Prime (copies copies_succ)

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail p s : ℕ → Word}
variable {a b c N k : ℕ}

theorem MarkerBlocks.periodic (blocks : MarkerBlocks tail b N p s)
    (fixed : ∀ j ≥ k, s j = s k) : PeriodicLimit tail := by
  let w := b :: s k
  have form (d : ℕ) : p (k+d+1) = p k ++ copies w d := by
    induction d with
    | zero => exact blocks.next k
    | succ d ih =>
      rw [blocks.next,show k+(d+1) = k+d+1 by omega,ih,fixed _ (by omega),copies_succ,
        List.append_assoc]
  refine ⟨[],p k,w,by simp [w],fun u stable => ⟨u.length,?_⟩⟩
  have long := (blocks.stable (k+u.length+1)).sub
    (show p (k+u.length+1) <+: p (k+u.length+1) ++ [b] from ⟨_,rfl⟩)
  rw [form] at long
  apply stable.compare long
  rw [List.length_append,block_size]
  have h := Nat.mul_le_mul_left u.length (show 1 ≤ w.length by simp [w])
  omega

theorem MarkerBlocks.drops (blocks : MarkerBlocks tail b N p s)
    (rise : StableRises tail) (anti : Antitone s) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ StrictAnti (s ∘ j) := by
  have later (k : ℕ) : ∃ l > k, s l < s k := by
    by_contra! bad
    apply rise.aperiodic
    apply blocks.periodic (k := k)
    intro l kl
    rcases kl.eq_or_lt with rfl|lt
    · rfl
    exact le_antisymm (anti kl) (bad l lt)
  choose f gt down using later
  let j := Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => f u)
  exact ⟨j,strictMono_nat_of_lt_succ (fun k => gt (j k)),
    strictAnti_nat_of_succ_lt (fun k => down (j k))⟩

/-- Every recurrent value in the stable tail yields a new, higher
floor with a lexicographically descending sequence of actual blocks. -/
theorem Cut.inner_descent (cut : Cut x i r) (chain : TailChain x a time tail)
    (rep : RecursDigit tail b) :
    ∃ y, a+1 < y ∧ y ≤ b ∧ ∃ c N, c ≤ N ∧ StableFloor tail y c ∧
      ∃ p s, MarkerBlocks tail y N p s ∧ Antitone s ∧
        ∃ j : ℕ → ℕ, StrictMono j ∧ StrictAnti (s ∘ j) := by
  obtain ⟨y,yb,occ,c,floor⟩ := rep.least
  obtain ⟨_,_,u,_,st⟩ := occ 0
  have high := (cut.shield_law chain).floor_gap chain st y (by simp)
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have h := (cut.critical (time 0)).tip_large
    rw [(chain.visits 0).tip_eq] at h;omega
  obtain ⟨M,cm,order⟩ := chain.eventual_order cut.trace seed pos c
  obtain ⟨P,S,blocks⟩ := occ.blocks floor cm
  have anti : Antitone S := by
    apply antitone_nat_of_succ_le
    intro k
    have full := (blocks.stable (k+2)).sub
      (show P (k+2) <+: P (k+2) ++ [y] from ⟨_,rfl⟩)
    rw [blocks.next (k+1),blocks.next k] at full
    have prev := (blocks.stable (k+1)).sub
      (show P (k+1) <+: P (k+1) ++ [y] from ⟨_,rfl⟩)
    rw [blocks.next] at prev
    exact order _ _ _ _ (blocks.late k) full (floor _ prev) (blocks.high k) (blocks.high (k+1))
  exact ⟨y,high,yb,c,M,cm,floor,P,S,blocks,anti,blocks.drops (cut.stable_rises chain) anti⟩

end Googology.Y.One.Spine
