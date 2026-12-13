import GoogologyProofs.Y.One.SpineWriterDrops

namespace Googology.Y.One.Spine

variable {x T P S : ℕ → Word} {i r : ℕ → ℕ} {A : ℕ → Prop}
variable {b c n N : ℕ} {v : Word}

theorem recurs_or_drift (T : ℕ → Word) : (∃ b, RecursDigit T b) ∨ StableDrift T := by
  by_cases dr : StableDrift T
  · exact .inr dr
  unfold StableDrift at dr
  push Not at dr
  obtain ⟨b,small⟩ := dr
  have often : Often (fun k => ∃ d < b+1, ∃ u : Word, k ≤ u.length ∧
      StablePrefix T (u ++ [d])) := by
    intro k
    obtain ⟨u,d,lo,st,le⟩ := small k
    exact ⟨k,le_rfl,d,by omega,u,lo,st⟩
  obtain ⟨d,_,rep⟩ := Often.finite_choice (P := fun k d =>
    ∃ u : Word, k ≤ u.length ∧ StablePrefix T (u ++ [d])) often
  exact .inl ⟨d,rep⟩

theorem full_of_drops (anti : Antitone S)
    (drops : ∃ j : ℕ → ℕ, StrictMono j ∧ StrictAnti (S ∘ j)) : FullLimit S := by
  obtain ⟨j,mono,down⟩ := drops
  intro L
  obtain ⟨w,len,m,fix⟩ := stable_length down L
  exact ⟨w,len,(show StablePrefix (S ∘ j) w from ⟨m,fix⟩).of_subsequence anti mono⟩

/-- One layer of the limiting sequence, with the actual enclosing
blocks. No independent accessibility or transition rule is postulated. -/
structure SubLimit (T S : ℕ → Word) (b : ℕ) : Prop where
  recurrence : RecursDigit T b
  blocks : ∃ c N P, c ≤ N ∧ StableFloor T b c ∧ MarkerBlocks T b N P S
  order : Antitone S
  drops : ∃ j : ℕ → ℕ, StrictMono j ∧ StrictAnti (S ∘ j)

theorem SubLimit.high (sub : SubLimit T S b) (st : StablePrefix S v) : ∀ y ∈ v, b < y := by
  obtain ⟨_,_,_,_,_,blocks⟩ := sub.blocks
  obtain ⟨m,fix⟩ := st
  exact fun y hy => blocks.high m y ((fix m le_rfl).mem hy)

theorem SubLimit.occurs (sub : SubLimit T S b) (st : StablePrefix S v) :
    ∃ p : Word, StablePrefix T (p ++ b :: v) := by
  obtain ⟨_,_,P,_,_,blocks⟩ := sub.blocks
  obtain ⟨m,fix⟩ := st
  obtain ⟨w,eq⟩ := fix m le_rfl
  exact ⟨P m,(blocks.whole m).sub ⟨w,by simp [← eq]⟩⟩

/-- Construct a complete next layer and its writers using only the
present layer and the original trace. -/
theorem WrittenLimit.descend (law : WrittenLimit x T A) (full : FullLimit T)
    (t : Trace x i r) (seed : x 0 = [1,n+3])
    (rep : RecursDigit T b) (floor : StableFloor T b c) :
    ∃ S B, SubLimit T S b ∧ FullLimit S ∧ WrittenLimit x S B := by
  obtain ⟨M,write⟩ := law c
  obtain ⟨P,S,blocks⟩ := rep.blocks floor (le_max_left c M)
  have anti : Antitone S := by
    apply antitone_nat_of_succ_le
    intro j
    have low := blocks.late (j+1)
    obtain ⟨f,h,l,after,g⟩ := write _
      (show M ≤ (P (j+1) ++ [b]).length by simp;omega) (blocks.stable (j+1))
    have part := blocks.whole (j+1)
    rw [blocks.next j] at g part
    exact g.order t seed floor after (by simpa using part) (blocks.high j) (blocks.high (j+1))
  have drop := law.drops full t seed floor blocks anti
  have next := full_of_drops anti drop
  exact ⟨S,_,⟨rep,⟨c,_,P,le_max_left _ _,floor,blocks⟩,anti,drop⟩,next,
    law.inherit_blocks t seed floor blocks anti next⟩

end Googology.Y.One.Spine
