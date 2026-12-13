import GoogologyProofs.Y.One.SpineWriterCopy

namespace Googology.Y.One.Spine

variable {x T : ℕ → Word} {i r : ℕ → ℕ} {A : ℕ → Prop}
variable {b c h l n d : ℕ} {u v s p f w : Word}

theorem Trace.under_output (t : Trace x i r) (seed : x 0 = [1,n+3])
    (part : v <+: (x (h+1)).dropLast) (out : instruction (x h) d = some w)
    (sub : u <+: w) (le : v ≤ u) : v <+: u := by
  have g := t.node seed h
  obtain ⟨z,e,pre,_⟩ := observed g.std g.active (i h)
  rw [(t h).2.2.2,List.dropLast_concat] at part
  rcases le_total d (i h) with lt|lt
  · exact common_prefix (part.trans pre) le (prefix_le (sub.trans (branches lt out e.2)))
  exact common_prefix ((part.trans pre).trans (branches lt e.2 out)) le (prefix_le sub)

theorem remove_prefix {a u v : Word} (sub : a ++ u <+: a ++ v) : u <+: v := by
  obtain ⟨w,eq⟩ := sub
  rw [List.append_assoc] at eq
  exact ⟨w,List.append_cancel_left eq⟩

/-- A prefix absent from the preceding block cannot be written by
the instruction covering the separating marker. -/
theorem Writer.past_marker (g : Writer x T A (p ++ (b :: s) ++ b :: v) f h l)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (floor : StableFloor T b c)
    (late : f.length + c ≤ (x h).dropLast.length)
    (st : StablePrefix T (p ++ (b :: s) ++ b :: v)) (old : ∀ y ∈ s, b < y)
    (le : v ≤ s) (diff : ¬v <+: s) :
    (f ++ (p ++ b :: s) ++ [b]).length ≤ (x h).dropLast.length := by
  by_contra! before
  have sub : p ++ (b :: s) ++ [b] <+: p ++ (b :: s) ++ b :: v := ⟨v,by simp⟩
  have small := g.shorten sub (by rw [List.append_assoc,List.length_append] at before;exact before)
  obtain ⟨d,w,out,part⟩ := small.copy t seed floor late (st.sub sub) old
  let q := f ++ (p ++ b :: s) ++ [b]
  have full : q ++ s <+: w :=
    List.IsPrefix.trans (show q ++ s <+: f ++ (p ++ (b :: s) ++ (b :: s) ++ [b]) from
      ⟨[b],by simp [q]⟩) part
  have pre : q ++ v <+: (x (h+1)).dropLast := by simpa [q] using g.written
  exact diff (remove_prefix (t.under_output seed pre out full (prefix_context_le q le)))

/-- Locate the start inside the new high block. It already differs
from the preceding block at or before its first written digit. -/
theorem Writer.fresh_start (g : Writer x T A (p ++ (b :: s) ++ b :: v) f h l)
    (t : Trace x i r) (seed : x 0 = [1,n+3]) (floor : StableFloor T b c)
    (late : f.length + c ≤ (x h).dropLast.length)
    (st : StablePrefix T (p ++ (b :: s) ++ b :: v)) (old : ∀ y ∈ s, b < y)
    (le : v ≤ s) (diff : ¬v <+: s)
    (marker : ∃ q : Word, ∃ j m, q.length + c ≤ (x j).dropLast.length ∧
      Writer x T A (p ++ (b :: s) ++ [b]) q j m) :
    ∃ u : Word, u <+: v ∧ ¬u <+: s ∧
      (f ++ (p ++ b :: s) ++ [b]).length + u.length = (x h).dropLast.length+1 ∧
      A ((p ++ (b :: s) ++ [b]).length + u.length) := by
  have past := g.past_marker t seed floor late st old le diff
  let j := (x h).dropLast.length + 1 - (f ++ (p ++ b :: s) ++ [b]).length
  have before := g.before
  have pos : 0 < j := by unfold j;omega
  have len : j ≤ v.length := by
    unfold j
    simp only [List.length_append,List.length_cons,List.length_nil] at before ⊢
    omega
  let u := v.take j
  have eq : u.length = j := by simp [u,Nat.min_eq_left len]
  have first : A ((p ++ (b :: s) ++ [b]).length + u.length) := by
    convert g.starts using 1
    rw [eq]
    unfold j
    simp only [List.length_append] at past ⊢
    omega
  refine ⟨u,List.take_prefix _ _,?_,by rw [eq];unfold j;omega,first⟩
  intro sub
  obtain ⟨q,k,m,low,copy⟩ := marker
  have pre : p ++ (b :: s) ++ b :: u <+: p ++ (b :: s) ++ b :: v :=
    ⟨v.drop j,by simp [u]⟩
  apply copy.no_start t seed floor low old (st.sub pre) (sub.trans ⟨[b],rfl⟩)
    (List.length_pos_iff.mp (show 0 < u.length by omega))
  rwa [show (p ++ (b :: s) ++ b :: u).length =
    (p ++ (b :: s) ++ [b]).length + u.length by simp;omega]

end Googology.Y.One.Spine
