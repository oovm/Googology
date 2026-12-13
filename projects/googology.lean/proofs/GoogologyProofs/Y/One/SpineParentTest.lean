import GoogologyProofs.Y.One.SpineShieldParent

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ}

def ParentCandidate (x : ℕ → Word) (i r : ℕ → ℕ) : Prop :=
  ShieldCandidate x i r ∧ ∀ a time tail, TailChain x a time tail → ∀ p, ParentLaw p a tail

theorem ShieldCandidate.parents (h : ShieldCandidate x i r) : ParentCandidate x i r :=
  ⟨h,fun a time tail chain => (h.2 a time tail chain).1.parent_law chain⟩

theorem parent_test : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i r, x 0 = [1,n+3] ∧ ParentCandidate x i r := by
  rw [shield_test]
  exact ⟨fun no ⟨n,x,i,r,z,h⟩ => no ⟨n,x,i,r,z,h.1⟩,
    fun no ⟨n,x,i,r,z,h⟩ => no ⟨n,x,i,r,z,h.parents⟩⟩

theorem parent_four : Acc program.Step (One.seed 2) ↔
    ¬ ∃ x i r, x 0 = [1,4] ∧ ParentCandidate x i r := by
  rw [shield_four]
  exact ⟨fun no ⟨x,i,r,z,h⟩ => no ⟨x,i,r,z,h.1⟩,
    fun no ⟨x,i,r,z,h⟩ => no ⟨x,i,r,z,h.parents⟩⟩

end Googology.Y.One.Spine
