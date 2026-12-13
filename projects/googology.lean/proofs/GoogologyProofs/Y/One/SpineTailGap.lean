import GoogologyProofs.Y.One.SpineTailChain

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {time : ℕ → ℕ} {tail : ℕ → Word}
variable {a n : ℕ} {p u v : Word}

/-- A descending sequence below an accessible ceiling eventually stays
in one gap of the standard domain. Its elements need not be standard. -/
theorem Ready.gap {w : Word} (ready : Ready w) (fall : StrictAnti tail) (bound : tail n ≤ w) :
    ∃ k ≥ n, ∀ l ≥ k, ∀ y : Word, Standard y → y ≤ tail k → y ≤ tail l := by
  obtain ⟨g,acc⟩ := ready
  have h : Acc WordLt (⟨w,g⟩ : Term) := by rw [← paths];exact acc.transGen
  suffices ∀ z : Term, Acc WordLt z → ∀ m ≥ n, tail m ≤ z.val →
      ∃ k ≥ n, ∀ l ≥ k, ∀ y : Word, Standard y → y ≤ tail k → y ≤ tail l from
    this _ h n le_rfl bound
  intro z hz
  induction hz with
  | intro z _ ih =>
    intro m mn below
    by_cases hit : ∃ l ≥ m+1, ∃ y : Word, Standard y ∧ y ≤ tail (m+1) ∧ tail l < y
    · obtain ⟨l,ml,y,sy,le,lt⟩ := hit
      have small : y < z.val := le.trans_lt ((fall (Nat.lt_succ_self m)).trans_le below)
      exact ih ⟨y,sy⟩ small l (by omega) lt.le
    refine ⟨m+1,by omega,fun l ml y sy le => le_of_not_gt ?_⟩
    exact fun lt => hit ⟨l,ml,y,sy,le,lt⟩

/-- A prefix that used to be standard cannot end on the high side
of a later divergence. -/
theorem common_prefix (h : u <+: v) {w : Word} (lo : u ≤ w) (hi : w ≤ v) : u <+: w := by
  obtain ⟨s,rfl⟩ := h
  induction u generalizing w with
  | nil => exact List.nil_prefix
  | cons b u ih =>
    cases w with
    | nil => exact (lo.not_gt List.Lex.nil).elim
    | cons c w =>
      have e : b = c := le_antisymm
        (le_of_not_gt fun lt => lo.not_gt (List.Lex.rel lt))
        (le_of_not_gt fun lt => hi.not_gt (List.Lex.rel lt))
      subst c
      obtain ⟨r,eq⟩ := ih (tail_cancel [b] lo) (tail_cancel [b] hi)
      exact ⟨r,by simp [eq]⟩

/-- Below a fixed prefix p, every standard comparison has an eventually
constant answer, with the same threshold for all standard words. -/
def ConeGap (p : Word) (tail : ℕ → Word) (k : ℕ) : Prop :=
  ∀ l ≥ k, ∀ y : Word, Standard y → y ≤ p ++ tail k → y ≤ p ++ tail l

theorem TailChain.gap (c : TailChain x a time tail) (ready : Ready (p ++ tail n)) :
    ∃ k ≥ n, ConeGap p tail k := by
  have fall : StrictAnti (fun i => p ++ tail i) :=
    fun _ _ lt => List.Lex.append_left (· < ·) (c.falls lt) p
  exact ready.gap (n := n) fall le_rfl

theorem ConeGap.no_standard (g : ConeGap p tail n) (fall : StrictAnti tail)
    {k : ℕ} (le : n ≤ k) : ¬Standard (p ++ tail k) := by
  intro std
  have u : p ++ tail k ≤ p ++ tail n := by
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact le_of_lt (List.Lex.append_left (· < ·) (fall lt) p)
  have e := g (k+1) (by omega) _ std u
  exact (fall (Nat.lt_succ_self k)).not_ge (tail_cancel p e)

theorem ConeGap.shared (g : ConeGap p tail n) (fall : StrictAnti tail)
    {k l : ℕ} (nk : n ≤ k) (kl : k ≤ l) (pre : u <+: tail k)
    (std : Standard (p ++ u)) : u <+: tail l := by
  have small := (prefix_le pre).trans (fall.antitone nk)
  have bound : p ++ u ≤ p ++ tail n := by
    rcases small.eq_or_lt with eq|lt
    · rw [eq]
    · exact le_of_lt (List.Lex.append_left (· < ·) lt p)
  exact common_prefix pre (tail_cancel p (g _ (nk.trans kl) _ std bound)) (fall.antitone kl)

end Googology.Y.One.Spine
