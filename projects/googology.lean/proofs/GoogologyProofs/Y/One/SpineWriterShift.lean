import GoogologyProofs.Y.One.SpineWriterStart

namespace Googology.Y.One.Spine

variable {x T P S : ℕ → Word} {i r : ℕ → ℕ} {A : ℕ → Prop}
variable {b j k h l n N : ℕ} {u v w f : Word}

/-- Keep a start only in the block where its stable prefix first
appears, at its original position in the enclosing sequence. -/
def BlockStart (A : ℕ → Prop) (P S : ℕ → Word) (b m : ℕ) : Prop :=
  ∃ j, ∃ v : Word, v.length = m ∧ StablePrefix S v ∧ v <+: S (j+1) ∧
    ¬v <+: S j ∧ A ((P (j+1) ++ [b]).length + m)

theorem StablePrefix.entry_unique (st : StablePrefix S w) (anti : Antitone S)
    (first : w <+: S (j+1)) (prev : ¬w <+: S j)
    (other : w <+: S (k+1)) (old : ¬w <+: S k) : j = k := by
  rcases lt_trichotomy j k with lt|eq|gt
  · exact (old (common_prefix first (st.below anti k) (anti lt))).elim
  · exact eq
  · exact (prev (common_prefix other (st.below anti j) (anti gt))).elim

theorem MarkerBlocks.whole (blocks : MarkerBlocks T b N P S) (j : ℕ) :
    StablePrefix T (P j ++ [b] ++ S j) := by
  have part := (blocks.stable (j+1)).sub (show P (j+1) <+: P (j+1) ++ [b] from ⟨_,rfl⟩)
  simpa [blocks.next j] using part

/-- Rebase the same physical instruction and the same upper witness.
No instructions from distinct histories are concatenated. -/
theorem Writer.in_block (blocks : MarkerBlocks T b N P S) (anti : Antitone S)
    (t : Trace x i r) (seed : x 0 = [1,n+3])
    (g : Writer x T A (P (j+1) ++ [b] ++ v) f h l)
    (st : StablePrefix S v) (here : v <+: S (j+1))
    (sub : u <+: v) (diff : ¬u <+: S j)
    (size : (f ++ (P (j+1) ++ [b])).length + u.length = (x h).dropLast.length+1)
    (start : A ((P (j+1) ++ [b]).length + u.length)) :
    Writer x S (BlockStart A P S b) v (f ++ (P (j+1) ++ [b])) h l := by
  let p := P (j+1) ++ [b]
  have full := g.upper _ (blocks.whole (j+1))
  rw [← List.append_assoc f] at full
  have small := g.before
  rw [List.length_append,← Nat.add_assoc] at small
  refine ⟨g.later,by rw [List.length_append];exact small,
    by rw [List.append_assoc];exact g.written,?_,?_,?_⟩
  · intro w fixed
    exact (prefix_context_le _ (fixed.below anti (j+1))).trans full
  · rw [← size,Nat.add_sub_cancel_left]
    exact ⟨j,u,rfl,st.sub sub,sub.trans here,diff,start⟩
  intro w fixed part on
  by_contra! gt
  have uw := (st.sub sub).compare fixed (by omega)
  have miss : ¬w <+: S j := fun yes => diff (uw.trans yes)
  have cmp := common_prefix (part.trans (t.keep seed g.later))
    (prefix_context_le _ (fixed.below anti (j+1))) full
  have now := remove_prefix cmp
  obtain ⟨k,z,sz,stable,present,absent,mark⟩ := on
  have id := (stable.compare fixed sz.le).eq_of_length sz
  subst z
  have same := fixed.entry_unique anti now miss present absent
  subst k
  have inner : StablePrefix T (p ++ w) := by
    obtain ⟨y,eq⟩ := now
    exact (blocks.whole (j+1)).sub ⟨y,by rw [List.append_assoc,eq]⟩
  rw [List.append_assoc f] at part
  have bound := g.inside _ inner part (by rw [List.length_append];exact mark)
  rw [List.length_append] at bound gt
  unfold p at bound
  omega

end Googology.Y.One.Spine
