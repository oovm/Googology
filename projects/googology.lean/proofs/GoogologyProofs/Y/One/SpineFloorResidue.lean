import GoogologyProofs.Y.One.SpineFloorInterval

namespace Googology.Y.One.Spine

variable {s v u : Word} {a index choice span : ℕ}

/-- Every prefix shared by the two tails stops strictly before the
one-based residue. The selected old digit cannot survive unchanged. -/
theorem Pivot.shared (h : Pivot s v a index choice span) (left : u <+: s) (right : u <+: v) :
    u.length < index % (s.length+1) := by
  obtain ⟨p,z,y,pre,le,rem,rfl,_,_,cases⟩ := h.witness
  rw [rem]
  rcases cases with ⟨rfl,_⟩|⟨next,gt⟩
  · have l := right.length_le
    rw [List.append_nil] at l
    omega
  by_contra! long
  have l := shorter_prefix pre left (by simp;omega)
  obtain ⟨w,eq⟩ := next
  have sub : p ++ [choice-1] <+: p ++ z := ⟨w,by rw [List.append_assoc,eq]⟩
  have r := shorter_prefix sub right (by simp;omega)
  have e := (shorter_prefix l r (by simp)).eq_of_length (by simp)
  have id := List.singleton_inj.mp (List.append_cancel_left e)
  omega

theorem Pivot.size (h : Pivot s v a index choice span) :
    v.length+1 = index % (s.length+1) + span := by
  obtain ⟨p,z,_,_,_,rem,rfl,rfl,_⟩ := h.witness
  rw [List.length_append,rem];omega

theorem Pivot.prefix (h : Pivot s v a index choice span) :
    ∃ u : Word, u <+: s ∧ u <+: v ∧ u.length+1 = index % (s.length+1) := by
  obtain ⟨p,z,_,pre,_,rem,rfl,_⟩ := h.witness
  exact ⟨p,(show p <+: p ++ [_] from ⟨_,rfl⟩).trans pre,⟨_,rfl⟩,rem.symm⟩

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {n : ℕ}

/-- This is about the position *inside* a copy, independent of how
many whole blocks the machine has just emitted. -/
def Residues (i time : ℕ → ℕ) (tail : ℕ → Word) :=
  ∀ b, ∃ m, ∀ k ≥ m, b < i (time k) % ((tail k).length+1)

theorem TailChain.residues (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) : Residues i time tail := by
  intro b
  obtain ⟨u,len,m,stable⟩ := stable_length chain.falls b
  refine ⟨m,fun k mk => ?_⟩
  rw [← len]
  exact (chain.pivot t seed pos k).shared (stable k mk) (stable (k+1) (by omega))

theorem TailChain.balance (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (k : ℕ) :
    (tail (k+1)).length + 1 = i (time k) % ((tail k).length+1) +
      ((x (time (k+1))).length - (x (time k+1)).length) :=
  (chain.pivot t seed pos k).size

end Googology.Y.One.Spine
