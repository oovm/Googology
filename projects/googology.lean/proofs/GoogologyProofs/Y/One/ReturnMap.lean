import GoogologyProofs.Y.One.ReturnRank

noncomputable section
namespace Googology.Y.One.Return
open Prime Graft Ordinal

abbrev start := Prime.seed 1
abbrev Source := Lower start
abbrev Target := Period.Strip start endpoint

private theorem cover (x : Source) : ∃ d, Prime.Earlier x.val (peak d) := by
  obtain ⟨v,⟨d,s⟩,h⟩ := covers_one x.property
  have eq : v.val = powerTerm d := Offset.unique s (routes.lift d)
  have lt : Prime.Earlier v (peak d) := by
    change v.val.val < Lift.branch (d+1)
    rw [eq]
    exact Lift.increasing (Nat.lt_succ_self _)
  exact ⟨d,h.elim (fun e => e.symm ▸ lt) (fun e => lt_trans e lt)⟩

theorem generated (x : Source) : ∃ y : State, Prime.Earlier y endpoint ∧ word y = attach start (word x.val) := by
  obtain ⟨d,l⟩ := cover x
  have path := (path_iff (x := x.val) (y := peak d) (First.power_acc (d+1))).mpr l
  suffices ∀ {u : State}, machine.Steps u (peak d) →
      ∃ y : State, Prime.Earlier y endpoint ∧ word y = attach start (word u) from this path
  have one {u v : State} (s : machine.Step u v) (small : word v < [1,3])
      (h : ∃ z, Prime.Earlier z endpoint ∧ word z = attach start (word v)) :
      ∃ y, Prime.Earlier y endpoint ∧ word y = attach start (word u) := by
    obtain ⟨z,lt,e⟩ := h
    have pos : 0 < gap v := by
      have a := through_three (x := v.val) small.le
      have b := index_lt (x := u) (a.inv s) a (sound s)
      by_contra! k
      rw [base (by have := size v;omega) a] at b
      exact (not_lt_of_ge bot_le b)
    obtain ⟨y,g,f⟩ := transport small e (size v) pos s
    exact ⟨y,lt_trans (sound g) lt,f⟩
  intro u p
  induction p using Relation.TransGen.head_induction_on with
  | single s => exact one s (below d) ⟨block d,sound ⟨d,step d⟩,joined d⟩
  | @head u v s q ih =>
    have l := (path_iff (x := v) (y := peak d) (First.power_acc (d+1))).mp q
    exact one s (lt_trans l (below d)) ih

def place (x : Source) : Target := by
  let g := generated x
  refine ⟨g.choose,?_,g.choose_spec.1⟩
  apply (below_iff (x := start.val) (y := g.choose.val)).mpr
  exact reach_prefix (legal g.choose.val.property) ⟨_,g.choose_spec.2.symm⟩

theorem placed (x : Source) : word (place x).val = attach start (word x.val) :=
  (generated x).choose_spec.2

theorem source_acc (x : Source) : Acc program.Step x.val.val :=
  through_three (le_of_lt x.property)

theorem target_acc (y : Target) : Acc program.Step y.val.val :=
  through (le_of_lt y.property.2)

theorem position (x : Source) : index (place x).val (target_acc _) =
    type Zero.Native.Earlier + index x.val (source_acc x) := by
  rw [Graft.rank three_accessible x.property (placed x) (source_acc x),three_index]

end Googology.Y.One.Return
