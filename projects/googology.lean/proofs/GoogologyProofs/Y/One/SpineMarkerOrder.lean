import GoogologyProofs.Y.One.SpineLastTouch

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {a n b c h : ℕ} {p s v : Word}

/-- Cut the stable tail at repeated occurrences of a lower bound b.
Every high continuation after the second marker is bounded by the
preceding block, even when several copies came from one instruction. -/
theorem TailChain.marker_order (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a)
    (st : StablePrefix tail (p ++ (b :: s) ++ b :: v))
    (old : ∀ y ∈ s, b < y) (above : ∀ y ∈ v, b < y)
    (high : ∀ y ∈ (p ++ b :: s).drop c, b ≤ y)
    (late : ∀ l ≥ h, c < offset i time tail l)
    (seen : offset i time tail h ≤ (p ++ b :: s).length+1) : v ≤ s := by
  let U := p ++ b :: s
  obtain ⟨k,hk,le,last⟩ := (chain.residues t seed pos).last_touch seen
  have final : FinalChange i time tail k := fun l kl => le.trans_lt (last l kl)
  have part : StablePrefix tail (U ++ [b]) := st.sub ⟨v,by simp [U]⟩
  have here := chain.touch_prefix t seed pos part (k := k) (by simpa [U,Nat.add_assoc] using last)
  obtain ⟨q,ctx⟩ := chain.context (k+1)
  obtain ⟨w,_,size,out⟩ := ctx.outgoing chain t seed pos final
  let f := q ++ [a]
  have start : (x (time k+1)).dropLast = f ++ w := by
    rw [out,← List.cons_append,← List.append_assoc,List.dropLast_concat]
    simp [f]
  have finish : (x (time (k+1))).dropLast = f ++ tail (k+1) := by
    rw [show x (time (k+1)) = _ from ctx,List.dropLast_concat];simp [f]
  have clk : time k+1 ≤ time (k+1) := chain.rises (Nat.lt_succ_self k)
  have keep := t.keep seed clk
  rw [start,finish] at keep
  have pre : w <+: tail (k+1) := by
    obtain ⟨z,eq⟩ := keep
    rw [List.append_assoc] at eq
    exact ⟨z,List.append_cancel_left eq⟩
  have pw : w <+: U := shorter_prefix pre
    ((show U <+: U ++ [b] from ⟨_,rfl⟩).trans here) (by unfold U;omega)
  obtain ⟨z,eq⟩ := pw
  have clear : ∀ y ∈ z, b ≤ y := by
    have bound := late k hk
    change ∀ y ∈ U.drop c, b ≤ y at high
    rw [← eq,List.drop_append_of_le_length (by omega : c ≤ w.length)] at high
    exact fun y hy => high y (List.mem_append_right _ hy)
  have before : (x (time k+1)).dropLast ++ z = (f ++ p) ++ b :: s := by
    rw [start,List.append_assoc f,eq,List.append_assoc f]
  have after : (f ++ p) ++ (b :: s) ++ [b] <+: (x (time (k+1))).dropLast := by
    obtain ⟨z',ez⟩ := here
    exact ⟨z',by simp [finish,← ez,U]⟩
  have upper : (f ++ p) ++ (b :: s) ++ b :: v ≤ (x (time (k+1))).dropLast := by
    rw [finish,List.append_assoc f,List.append_assoc f]
    rcases (st.le_tail chain.falls (k+1)).eq_or_lt with e|lt
    · rw [e]
    exact le_of_lt (List.Lex.append_left (· < ·) lt f)
  exact t.marker_cap seed clk before clear after upper old above

/-- No global lower bound is needed before position c. -/
theorem TailChain.eventual_order (chain : TailChain x a time tail) (t : Trace x i r)
    (seed : x 0 = [1,n+3]) (pos : 0 < a) (c : ℕ) :
    ∃ N ≥ c, ∀ p s v : Word, ∀ b : ℕ, N ≤ p.length →
      StablePrefix tail (p ++ (b :: s) ++ b :: v) →
      (∀ y ∈ (p ++ b :: s).drop c, b ≤ y) →
      (∀ y ∈ s, b < y) → (∀ y ∈ v, b < y) → v ≤ s := by
  obtain ⟨h,late⟩ := chain.residues t seed pos c
  refine ⟨offset i time tail h,(late h le_rfl).le,?_⟩
  intro p s v b np st high old above
  exact chain.marker_order t seed pos st old above high (h := h) late (by simp;omega)

end Googology.Y.One.Spine
