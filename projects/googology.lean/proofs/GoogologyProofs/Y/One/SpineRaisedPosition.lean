import GoogologyProofs.Y.One.SpineRaised

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b k m n : ℕ} {p q u v : Word}

theorem raise_le_of_not_prefix (le : u ++ [b] ≤ v) (no : ¬u ++ [b] <+: v) :
    u ++ [b+1] ≤ v := by
  by_contra! lt
  have sub := common_prefix (show u <+: u ++ [b+1] from ⟨_,rfl⟩)
    ((prefix_le ⟨[b],rfl⟩).trans le) lt.le
  obtain ⟨s,rfl⟩ := sub
  have lower := tail_cancel u le
  have upper := tail_strict u lt
  cases s with
  | nil => exact lower.not_gt List.Lex.nil
  | cons c s =>
    have low : b ≤ c := le_of_not_gt fun l => lower.not_gt (List.Lex.rel l)
    have high : c < b+1 := by
      cases upper with
      | rel h => exact h
      | cons h => cases h
    exact no ⟨s,by rw [show b = c by omega];simp⟩

/-- Position J = |u|+1 was last touched at visit k. In an earlier
history a legal raise is accessible. In history k+1 it is legal
exactly at a genuine critical instruction. It is forbidden thereafter. -/
theorem Cut.raised_position (cut : Cut x i r) (chain : TailChain x a time tail)
    (st : StablePrefix tail (u ++ [b])) (le : offset i time tail k ≤ u.length+1)
    (last : ∀ l > k, u.length+1 < offset i time tail l)
    (ctx : AtContext x time tail a (k+1) q) :
    (∀ m ≤ k, ∀ p, AtContext x time tail a m p →
      Standard (p ++ (a :: u) ++ [b+1]) → Ready (p ++ (a :: u) ++ [b+1])) ∧
    (Standard (q ++ (a :: u) ++ [b+1]) ↔
      ∃ h, time k < h ∧ h < time (k+1) ∧ x h = q ++ (a :: u) ++ [b+1]) ∧
    (∀ m > k, ∀ p, AtContext x time tail a (m+1) p →
      ¬Standard (p ++ (a :: u) ++ [b+1])) := by
  obtain ⟨n,seed⟩ := cut.seed
  have pos : 0 < a := by
    have big := (cut.critical (time k)).tip_large
    rw [(chain.visits k).tip_eq] at big;omega
  have final : FinalChange i time tail k := fun l kl => le.trans_lt (last l kl)
  have here := chain.touch_prefix cut.trace seed pos st (k := k) (by simpa using last)
  refine ⟨?_,?_,?_⟩
  · intro m mk p old std
    have no : ¬u ++ [b] <+: tail k := by
      intro same
      have short := (chain.pivot cut.trace seed pos k).shared same here
      rw [List.length_append,List.length_singleton] at short
      exact short.not_ge le
    have small := (raise_le_of_not_prefix (st.le_tail chain.falls k) no).trans
      (chain.falls.antitone mk)
    have c := cut.critical (time m)
    rw [show x (time m) = _ from old] at c
    apply ready_le c.left std
    rw [List.append_assoc,List.cons_append]
    rcases small.eq_or_lt with eq|lt
    · rw [eq]
    exact le_of_lt (by simpa using List.Lex.append_left (· < ·) lt (p ++ [a]))
  · obtain ⟨w,_,size,out⟩ := ctx.outgoing chain cut.trace seed pos final
    apply cut.trace.raised_iff seed (show time k+1 ≤ time (k+1) from chain.rises (Nat.lt_succ_self k))
    · rw [out,← List.cons_append,← List.append_assoc,List.dropLast_concat]
      simp only [List.length_append,List.length_cons];omega
    · rw [show x (time (k+1)) = _ from ctx,List.dropLast_concat]
      obtain ⟨z,ez⟩ := here
      exact ⟨z,by simp [← ez]⟩
  · intro m km p future
    exact future.copy_cap chain cut.trace seed pos (chain.keep_prefix cut.trace seed pos here
      (fun l hl => by rw [List.length_append,List.length_singleton];exact last l hl) m km)

end Googology.Y.One.Spine
