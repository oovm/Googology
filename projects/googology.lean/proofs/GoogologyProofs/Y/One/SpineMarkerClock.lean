import GoogologyProofs.Y.One.SpineMarkerOrigin

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ}
variable {m l n b : ℕ} {u z p s v : Word}

/-- Locate the instruction which first writes this occurrence of b.
No condition is imposed on the intervening search roots. -/
theorem Trace.writes_marker (t : Trace x i r) (seed : x 0 = [1,n+3])
    (ml : m ≤ l) (before : (x m).dropLast ++ z = u) (high : ∀ y ∈ z, b ≤ y)
    (after : u ++ [b] <+: (x l).dropLast) :
    ∃ h, m ≤ h ∧ h < l ∧ ∃ w : Word, (x h).dropLast ++ w = u ∧
      (∀ y ∈ w, b ≤ y) ∧ u ++ [b] <+: (x (h+1)).dropLast := by
  induction ml with
  | refl =>
    have lo := after.length_le
    rw [← before,List.length_append,List.length_append,List.length_singleton] at lo
    omega
  | @step l ml ih =>
    by_cases pre : u ++ [b] <+: (x l).dropLast
    · obtain ⟨h,low,lt,w,eq,hi,sub⟩ := ih pre
      exact ⟨h,low,by omega,w,eq,hi,sub⟩
    have short : (x l).dropLast.length ≤ u.length := by
      by_contra! lt
      exact pre (shorter_prefix after (t.prefix seed l) (by rw [List.length_append,List.length_singleton];omega))
    obtain ⟨w,eq⟩ := shorter_prefix (t.prefix seed l)
      ((show u <+: u ++ [b] from ⟨_,rfl⟩).trans after) short
    obtain ⟨f,ef⟩ := t.keep seed ml
    have id : f ++ w = z := by
      rw [← ef,List.append_assoc,← before] at eq
      exact List.append_cancel_left eq
    exact ⟨l,ml,by omega,w,eq,fun _ hy => high _ (by rw [← id];simp [hy]),after⟩

theorem Trace.marker_cap (t : Trace x i r) (seed : x 0 = [1,n+3]) (ml : m ≤ l)
    (before : (x m).dropLast ++ z = p ++ b :: s) (high : ∀ y ∈ z, b ≤ y)
    (after : p ++ (b :: s) ++ [b] <+: (x l).dropLast)
    (le : p ++ (b :: s) ++ b :: v ≤ (x l).dropLast)
    (old : ∀ y ∈ s, b < y) (above : ∀ y ∈ v, b < y) : v ≤ s := by
  obtain ⟨h,_,lt,w,eq,hi,sub⟩ := t.writes_marker seed ml before high after
  have good := prefix_standard (t.node seed l).std (List.dropLast_prefix _)
  exact (t.node seed h).marker_cap (t.step h) eq sub hi old good (t.prefix_strict seed lt.le) le above

end Googology.Y.One.Spine
