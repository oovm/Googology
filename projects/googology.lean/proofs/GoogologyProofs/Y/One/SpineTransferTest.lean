import GoogologyProofs.Y.One.SpineTransferBarrier

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {n : ℕ}

/-- The projection bounds hold for every enumeration of consecutive
floor visits. The origin and the old marker stay fixed across all tests. -/
def TransferLaw (x : ℕ → Word) (i : ℕ → ℕ) : Prop :=
  ∀ a time tail, 1 < a → TailChain x a time tail →
    ∀ q, AtContext x time tail a 0 q →
    ∀ k p, AtContext x time tail a k p →
      let b := p.length - q.length
      k ≤ b ∧ (∃ j, FutureMinimum i time tail k j ∧
        (∀ l ≥ k, ∀ v, v <+: tail l → v.length ≤ j+b → Standard (p ++ a :: v)) ∧
        (∀ u y m, Barrier (p ++ [a]) tail u y m → j+b < u.length+1) ∧
        (∀ l ≥ k, ∀ u y d, Overflow (p ++ [a]) tail l u y d → j+b < u.length+1) ∧
        (∀ m, ConeGap (p ++ [a]) tail m → ∀ l ≥ k, m ≤ l → j+b < offset i time tail l)) ∧
      (¬Standard (p ++ a :: tail (k+1)) →
        b+1 < (x (time (k+1))).length - (x (time k+1)).length)

theorem Trace.transfer_law (t : Trace x i r) (seed : x 0 = [1,n+3]) : TransferLaw x i := by
  intro a time tail lo chain q first k p old
  obtain ⟨pad,le⟩ := chain.padding t seed lo first old
  obtain ⟨j,f⟩ := future_minimum i time tail k
  refine ⟨by omega,⟨j,f,?_,fun _ _ _ => chain.fixed_bound t seed lo old pad f,
    fun _ kl _ _ _ => chain.moving_bound t seed lo old pad f kl,
    fun _ g _ => chain.gap_bound t seed lo old pad f g⟩,chain.next_growth t seed lo old pad⟩
  intro l kl v pre size
  by_contra bad
  exact size.not_gt (chain.rejection t seed lo old pad kl pre bad f.1)

def TransferCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  OffsetCandidate x i r ∧ TransferLaw x i

theorem OffsetCandidate.transfers (c : OffsetCandidate x i r) (seed : x 0 = [1,n+3]) :
    TransferCandidate x i r := by
  have t : Trace x i r := c.1.1.1.1
  exact ⟨c,t.transfer_law seed⟩

theorem transfer_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ TransferCandidate x i r := by
  rw [offset_test]
  exact ⟨fun h ⟨n,x,i,r,z,c⟩ => h ⟨n,x,i,r,z,c.1⟩,
    fun h ⟨n,x,i,r,z,c⟩ => h ⟨n,x,i,r,z,c.transfers z⟩⟩

theorem transfer_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ TransferCandidate x i r := by
  rw [offset_four]
  exact ⟨fun h ⟨x,i,r,z,c⟩ => h ⟨x,i,r,z,c.1⟩,
    fun h ⟨x,i,r,z,c⟩ => h ⟨x,i,r,z,c.transfers (n := 1) z⟩⟩

end Googology.Y.One.Spine
