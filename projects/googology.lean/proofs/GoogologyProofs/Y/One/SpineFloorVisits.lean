import GoogologyProofs.Y.One.SpineFloorMinimum

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word} {a n m k : ℕ}

theorem TailChain.covers (chain : TailChain x a time tail) (lo : time 0 ≤ k)
    (low : tip (x k) = a+1) : ∃ h, time h = k := by
  have reach : ∃ h, k ≤ time h := ⟨k,chain.rises.id_le k⟩
  have ge := Nat.find_spec reach
  rcases ge.eq_or_lt with eq|lt
  · exact ⟨_,eq.symm⟩
  have pos : 0 < Nat.find reach := Nat.pos_of_ne_zero fun e => by rw [e] at lt;omega
  have before := Nat.find_min reach (Nat.sub_lt pos (Nat.zero_lt_one))
  have big := chain.between (Nat.find reach-1) k (lt_of_not_ge before)
    (by rw [Nat.sub_add_cancel pos];exact lt)
  omega

/-- On the original clock, at every sufficiently late minimum the
choice lies beyond b inside the copy, for the unique current tail. -/
def DeepCopies (x : ℕ → Word) (i : ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ b, ∃ m, ∀ k ≥ m, tip (x k) = a+1 →
    ∃ s : Word, AtFloor (x k) a s ∧ b < i k % (s.length+1)

theorem TailChain.deep (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) : DeepCopies x i a := by
  intro b
  obtain ⟨m,far⟩ := chain.residues t seed pos b
  refine ⟨time m,fun k mk low => ?_⟩
  obtain ⟨h,rfl⟩ := chain.covers ((chain.rises.monotone (Nat.zero_le m)).trans mk) low
  exact ⟨_,chain.visits h,far h (chain.rises.le_iff_le.mp mk)⟩

theorem Cut.deep_copies (c : Cut x i r) (pos : 0 < a) (f : AboveFrom x a m)
    (many : Often (Settles x a)) : DeepCopies x i a := by
  obtain ⟨n,z⟩ := c.seed
  obtain ⟨time,tail,_,chain,_⟩ := c.floor_chain pos f many
  exact chain.deep c.trace z pos

/-- This hypothesis is about ordinary copies only. Even a sparse
subsequence with bounded in-block offsets rules out a recurrent floor. -/
def Shallow (x : ℕ → Word) (i : ℕ → ℕ) (a : ℕ) : Prop :=
  ∃ b, Often (fun k => ∃ s : Word, AtFloor (x k) a s ∧ i k % (s.length+1) ≤ b)

theorem DeepCopies.excludes (deep : DeepCopies x i a) (small : Shallow x i a) : False := by
  obtain ⟨b,rep⟩ := small
  obtain ⟨m,big⟩ := deep b
  obtain ⟨k,le,s,h,u⟩ := rep m
  obtain ⟨v,g,l⟩ := big k le h.tip_eq
  rw [g.unique h] at l
  omega

theorem Cut.shallow_drift (c : Cut x i r)
    (small : ∀ a, Often (fun k => tip (x k) = a+1) → Shallow x i a) : Drift x := by
  rcases c.drift_or_floor with drift|⟨_,_,a,m,_,_,ab,f,many,_⟩
  · exact drift
  obtain ⟨n,z⟩ := c.seed
  exact ((c.deep_copies (by omega : 0 < a) f many).excludes
    (small a ((c.trace.often_minimum_iff z f).mp many))).elim

end Googology.Y.One.Spine
