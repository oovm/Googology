import GoogologyProofs.Y.One.SpineForkStable

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r time : ℕ → ℕ} {tail : ℕ → Word}
variable {f p w z : Word} {a b k q d row : ℕ}

/-- Past the end of the word defining a gap, raising a stable
digit cannot produce any standard word in that old context. -/
theorem ConeGap.forbidden (g : ConeGap p tail k) (fall : StrictAnti tail)
    (st : StablePrefix tail (z ++ [b])) (len : (tail k).length < z.length) :
    ¬Standard (p ++ z ++ [b+1]) := by
  intro std
  obtain ⟨m,fix⟩ := st
  let l := max m k
  have kl : k ≤ l := le_max_right _ _
  obtain ⟨u,e⟩ := fix l (le_max_left _ _)
  have pre : z <+: tail l := ⟨[b] ++ u,by rw [← List.append_assoc,e]⟩
  have below : z ++ [b+1] ≤ tail k := by
    by_contra! small
    have sub := common_prefix (show z <+: z ++ [b+1] from ⟨_,rfl⟩)
      ((prefix_le pre).trans (fall.antitone kl)) small.le
    exact len.not_ge sub.length_le
  rw [List.append_assoc] at std
  have bound : p ++ (z ++ [b+1]) ≤ p ++ tail k := by
    rcases below.eq_or_lt with eq|lt
    · rw [eq]
    exact le_of_lt (List.Lex.append_left (· < ·) lt p)
  have actual := tail_cancel p (g l kl _ std bound)
  rw [← e,List.append_assoc,List.singleton_append] at actual
  exact actual.not_gt (at_digit (Nat.lt_succ_self _))

def RestartLaw (f : Word) (a : ℕ) (tail : ℕ → Word) : Prop :=
  ∃ q < f.length, ∃ d row, 0 < d+row ∧ (initial f).value q + d + row + 1 ≤ a ∧
    Often (fun c => StableRestart f a tail c q d row)

theorem Cut.fixed_restart (cut : Cut x i r) (chain : TailChain x a time tail)
    (first : AtContext x time tail a 0 f) : RestartLaw f a tail := by
  let P := fun c q d row => 0 < d+row ∧ (initial f).value q + d + row + 1 ≤ a ∧
    StableRestart f a tail c q d row
  have all : Often (fun c => ∃ q < f.length, ∃ d < a, ∃ row < a, P c q d row) :=
    fun c => ⟨c,le_rfl,cut.long_restart chain first c⟩
  obtain ⟨q,lq,h⟩ := Often.finite_choice (P := fun c q => ∃ d < a, ∃ row < a, P c q d row) all
  obtain ⟨d,_,h⟩ := Often.finite_choice (P := fun c d => ∃ row < a, P c q d row) h
  obtain ⟨row,_,h⟩ := Often.finite_choice (P := fun c row => P c q d row) h
  obtain ⟨_,_,cost,budget,_⟩ := h 0
  refine ⟨q,lq,d,row,cost,budget,fun c => ?_⟩
  obtain ⟨m,cm,_,_,restart⟩ := h c
  exact ⟨m,cm,restart⟩

/-- These legal inputs are used only for native root search. -/
def ProbePlan (w : Word) (q d row : ℕ) : Prop :=
  Often (fun j => let v := read w j ++ [digit w j + 1]
                  Sequence.Legal v ∧ ¬Standard v ∧ Profile v q d row)

end Googology.Y.One.Spine
