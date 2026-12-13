import GoogologyProofs.Y.One.SpineMarkerStream

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a b c k n : ℕ} {p q s u v : Word}

/-- Once a limiting prefix occurs, the decreasing tails cannot
lose it and recover it later. -/
theorem StablePrefix.preserved (st : StablePrefix tail v) (fall : StrictAnti tail)
    (here : v <+: tail k) : ∀ m ≥ k, v <+: tail m :=
  fun m km => common_prefix here (st.le_tail fall m) (fall.antitone km)

theorem TailChain.after_prefix (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (st : StablePrefix tail v)
    (here : v <+: tail (k+1)) : ∀ m > k, v.length < offset i time tail m := by
  have keep := st.preserved chain.falls here
  exact fun m km => (chain.pivot t seed pos m).shared (keep m km) (keep (m+1) (by omega))

/-- The marker and the entire part that agrees with the next copy
are settled in one instruction. No later outer visit can split them. -/
theorem TailChain.copy_run (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (floor : StableFloor tail b c)
    (st : StablePrefix tail (p ++ (b :: s) ++ (b :: u)))
    (old : ∀ y ∈ s, b < y) (matchOld : u <+: s ++ [b])
    (late : c < offset i time tail k)
    (le : offset i time tail k ≤ (p ++ b :: s).length+1)
    (last : ∀ l > k, (p ++ b :: s).length+1 < offset i time tail l)
    (ctx : AtContext x time tail a (k+1) q) :
    (∃ h, time k < h ∧ h < time (k+1) ∧
      (x h).dropLast <+: q ++ [a] ++ (p ++ b :: s) ∧
      q ++ [a] ++ (p ++ (b :: s) ++ b :: u) <+: (x (h+1)).dropLast ∧
      Standard (q ++ [a] ++ p ++ (b :: s) ++ (b :: s) ++ [b])) ∧
    ∀ m > k, (p ++ (b :: s) ++ b :: u).length < offset i time tail m := by
  have base := st.sub (show p ++ (b :: s) ++ [b] <+: p ++ (b :: s) ++ b :: u from ⟨u,by simp⟩)
  obtain ⟨h,lo,hi,z,left,high,right⟩ := chain.marker_writer t seed pos floor base late le last ctx
  have head : (x h).dropLast <+: q ++ [a] ++ (p ++ b :: s) := ⟨z,left⟩
  rw [← List.append_assoc (q ++ [a])] at left right
  obtain ⟨d,f,out,full⟩ := (t.node seed h).marker_stream (t.step h) left right high old
  let w := p ++ (b :: s) ++ b :: u
  have sub : q ++ [a] ++ w <+: f := by
    apply List.IsPrefix.trans _ full
    obtain ⟨v,eq⟩ := matchOld
    exact ⟨v,by simp [w,← eq]⟩
  have finish : (x (time (k+1))).dropLast = q ++ [a] ++ tail (k+1) := by
    rw [show x (time (k+1)) = _ from ctx,List.dropLast_concat];simp
  have bound : q ++ [a] ++ w ≤ (x (time (k+1))).dropLast := by
    rw [finish]
    rcases (st.le_tail chain.falls (k+1)).eq_or_lt with e|lt
    · rw [show w = _ from e]
    exact le_of_lt (List.Lex.append_left (· < ·) lt (q ++ [a]))
  have one := t.cover_read seed hi out sub bound
  have g := t.node seed h
  have std : Standard f := .next g.std ⟨_,g.single.1,out⟩
  refine ⟨⟨h,lo,hi,head,one,prefix_standard std full⟩,chain.after_prefix t seed pos st ?_⟩
  obtain ⟨v,eq⟩ := one.trans (t.keep seed hi)
  rw [finish,List.append_assoc (q ++ [a])] at eq
  exact ⟨v,List.append_cancel_left eq⟩

end Googology.Y.One.Spine
