import GoogologyProofs.GrahamCube.Eight
import GoogologyProofs.GrahamCube.Weighted109

/-! Conditional on the five-cube profile bounds, not on the six-cube lemma.
The unrestricted result in Eight.lean does not import this file. -/
namespace GoogologyProofs.GrahamCube.Grid

/-- Outstanding input. A plane-free grid must have a common list of short
records per internal table, with the two specified weighted sums. -/
def ProfileBounds : Prop := ∀ {n : Nat} (c : Coloring n), Undirected c →
  (∀ x, c x x = false) → ¬HasPlane c → ∀ s : Stage c 4 (25+84),
    Weights.Estimates (Tail.inside (i := 25) (m := 84) s) (Tail.horiz s)

theorem force109 (profiles : ProfileBounds) : Forces (Tail.B 109) := by
  intro f sym
  apply Tail.reset f sym
  intro c sc loops
  obtain ⟨s⟩ := Tail.four (l := 25+84) c sc loops
  by_contra no
  have est := profiles c sc loops no s
  apply no
  apply Tail.transfer_match (i := 25) (m := 84) s nine_one sc loops
  exact Weights.match109
    (by simp only [Vertex,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool])
    (by simp only [Vertex,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool])
    (by simp only [Tail.P,Fintype.card_fun,Fintype.card_bool,Tail.dir_card]; rfl)
    _ _ _ est

theorem bound109 (profiles : ProfileBounds) :
    ∃ d, Forces d ∧ (∀ k, Forces k → d ≤ k) ∧ d ≤ Tail.B 109 := by
  obtain ⟨d,h,m,_⟩ := bound191
  exact ⟨d,h,m,m _ (force109 profiles)⟩

end GoogologyProofs.GrahamCube.Grid
