import GoogologyProofs.Y.One.SpineWriterBase

namespace Googology.Y.One.Spine

variable {x T : ℕ → Word} {i r : ℕ → ℕ} {A : ℕ → Prop}
variable {b c h l n : ℕ} {u v s p f : Word}

theorem Writer.shorten (g : Writer x T A v f h l) (sub : u <+: v)
    (size : (x h).dropLast.length < f.length + u.length) : Writer x T A u f h l := by
  obtain ⟨z,eq⟩ := sub
  exact ⟨g.later,size,(show f ++ u <+: f ++ v from
    ⟨z,by rw [List.append_assoc,eq]⟩).trans g.written,g.upper,g.starts,g.inside⟩

theorem Writer.marker_data (g : Writer x T A (u ++ [b]) f h l)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (st : StablePrefix T (u ++ [b]))
    (floor : StableFloor T b c) (late : f.length + c ≤ (x h).dropLast.length) :
    ∃ z, (x h).dropLast ++ z = f ++ u ∧ ∀ y ∈ z, b ≤ y := by
  have small := g.before
  rw [List.length_append,List.length_singleton] at small
  have part : f ++ u <+: (x (h+1)).dropLast :=
    (show f ++ u <+: f ++ (u ++ [b]) from ⟨[b],List.append_assoc _ _ _⟩).trans g.written
  obtain ⟨z,eq⟩ := shorter_prefix (t.prefix seed h) part (by rw [List.length_append];omega)
  have left : f <+: (x h).dropLast := shorter_prefix
    (show f <+: f ++ u from ⟨_,rfl⟩) ⟨z,eq⟩ (by omega)
  obtain ⟨w,id⟩ := left
  rw [← id,List.length_append] at late
  refine ⟨z,eq,?_⟩
  rw [← id,List.append_assoc] at eq
  have high := floor u (st.sub ⟨[b],rfl⟩)
  rw [← List.append_cancel_left eq,List.drop_append_of_le_length (by omega : c ≤ w.length)] at high
  exact fun y hy => high y (List.mem_append_right _ hy)

theorem Writer.order (g : Writer x T A (p ++ (b :: s) ++ [b]) f h l)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (floor : StableFloor T b c)
    (late : f.length + c ≤ (x h).dropLast.length)
    (st : StablePrefix T (p ++ (b :: s) ++ b :: v))
    (old : ∀ y ∈ s, b < y) (high : ∀ y ∈ v, b < y) : v ≤ s := by
  obtain ⟨z,eq,hi⟩ := g.marker_data t seed (st.sub ⟨v,by simp⟩) floor late
  have part := g.written
  have upper := g.upper _ st
  rw [← List.append_assoc f] at eq
  rw [← List.append_assoc f,← List.append_assoc f] at part upper
  exact (t.node seed h).marker_cap (t.step h) eq part hi old
    (prefix_standard (t.node seed l).std (List.dropLast_prefix _))
    (t.prefix_strict seed g.later.le) upper high

theorem Writer.copy (g : Writer x T A (p ++ (b :: s) ++ [b]) f h l)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (floor : StableFloor T b c)
    (late : f.length + c ≤ (x h).dropLast.length)
    (st : StablePrefix T (p ++ (b :: s) ++ [b])) (old : ∀ y ∈ s, b < y) :
    ∃ d w, instruction (x h) d = some w ∧ f ++ (p ++ (b :: s) ++ (b :: s) ++ [b]) <+: w := by
  obtain ⟨z,eq,hi⟩ := g.marker_data t seed st floor late
  have part := g.written
  rw [← List.append_assoc f] at eq
  rw [← List.append_assoc f,← List.append_assoc f] at part
  obtain ⟨d,w,out,sub⟩ := (t.node seed h).marker_stream (t.step h) eq part hi old
  exact ⟨d,w,out,by simpa using sub⟩

/-- From the second marker through the common part of the next
copy, no new instruction starts, even at its closing marker. -/
theorem Writer.no_start (g : Writer x T A (p ++ (b :: s) ++ [b]) f h l)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (floor : StableFloor T b c)
    (late : f.length + c ≤ (x h).dropLast.length) (old : ∀ y ∈ s, b < y)
    (st : StablePrefix T (p ++ (b :: s) ++ b :: v)) (matchOld : v <+: s ++ [b])
    (ne : v ≠ []) : ¬A (p ++ (b :: s) ++ b :: v).length := by
  obtain ⟨d,w,out,sub⟩ := g.copy t seed floor late (st.sub ⟨v,by simp⟩) old
  obtain ⟨z,eq⟩ := matchOld
  have part : f ++ (p ++ (b :: s) ++ b :: v) <+: w :=
    List.IsPrefix.trans ⟨z,by simp [← eq]⟩ sub
  have cover := t.cover_read seed g.later out part (g.upper _ st)
  intro start
  have after := g.inside _ st cover start
  have before := g.before
  have := List.length_pos_iff.mpr ne
  simp only [List.length_append,List.length_cons,List.length_nil] at after before
  omega

end Googology.Y.One.Spine
