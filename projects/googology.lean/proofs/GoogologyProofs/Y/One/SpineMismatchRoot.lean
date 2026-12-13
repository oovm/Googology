import GoogologyProofs.Y.One.SpineMismatch

namespace Googology.Y.One.Spine

variable {p u s v w : Word} {a n b d j : ℕ}

theorem Node.digit_zero_eq (g : Node w) : digit w 0 + 1 = tip w := by
  cases w using List.reverseRecOn with
  | nil => exact (g.single.1 rfl).elim
  | append_singleton q c =>
    have hi := g.tip_large
    rw [tip_end] at hi
    cases c with
    | zero => omega
    | succ c =>
      rw [tip_end,digit,one g.std (by omega)]
      simp

theorem same_tip (p u : Word) (a : ℕ) (ne : s ≠ []) :
    tip (p ++ a :: s) = tip (p ++ u ++ a :: s) := by
  obtain ⟨t,c,rfl⟩ : ∃ t : Word, ∃ b, s = t ++ [b] :=
    ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
  simp only [← List.cons_append,← List.append_assoc,tip_end]

theorem Mismatch.positive (h : Mismatch p u a s v n b j)
    (short : Node (p ++ a :: s)) (long : Node (p ++ u ++ a :: s)) (ne : s ≠ []) :
    0 < j := by
  by_contra! e
  have diff := h.different
  rw [Nat.eq_zero_of_le_zero e] at diff
  exact diff (Nat.succ.inj (short.digit_zero_eq.trans
    ((same_tip p u a ne).trans long.digit_zero_eq.symm)))

/-- Both native plans agree at a failure. They reach the same old root
at the same depth and terminal row. The discrepancy is in the output. -/
theorem Mismatch.plans (h : Mismatch p u a s v n b j)
    (short : Node (p ++ a :: s)) (long : Node (p ++ u ++ a :: s)) (ne : s ≠ [])
    (pos : 0 < a) (ins : ∀ y ∈ u, a ≤ y) (hi : ∀ y ∈ s, a ≤ y) (big : a < tip (p ++ a :: s)) :
    ∃ q < p.length, ∃ d r, Profile (p ++ a :: s) q d r ∧
      Profile (p ++ u ++ a :: s) q d r ∧
      0 < d+r ∧ (initial p).value q + d + r + 1 ≤ a := by
  have left : ∃ q < p.length, RowScan.root (p ++ u ++ a :: s) = some q := by
    by_contra! safe
    exact h.failed (Insert.replay_step pos hi ins short long ne
      (fun q e => le_of_not_gt fun lt => safe q lt e) h.long)
  obtain ⟨q,lt,hit⟩ := left
  obtain ⟨d,r,prof⟩ := long.profile hit
  have pne : p ≠ [] := by intro eq;rw [eq] at lt;simp at lt
  have reduced := (prof.shorten pos ins hi pne long lt).2
  have pre : p <+: p ++ a :: s := ⟨_,rfl⟩
  have inside : p.length < (p ++ a :: s).length := by simp
  have bound := short.profile_bound reduced lt inside
  rw [prefix_value_eq pre lt,show (initial (p ++ a :: s)).value p.length = a by simp [initial]]
    at bound
  refine ⟨q,lt,d,r,reduced,prof,?_,bound⟩
  apply reduced.positive short
  intro pl
  have eq := pl.root_value short (reduced.hit (legal short.std))
  rw [prefix_value_eq pre lt] at eq
  omega

end Googology.Y.One.Spine
