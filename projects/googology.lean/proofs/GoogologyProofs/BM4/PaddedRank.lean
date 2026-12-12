import GoogologyProofs.BM4.Padding

noncomputable section
namespace Googology.BM4
open Ordinal

/-- Rank comparison via nonempty paths. The target may need several
instructions to expose the active rows of a single source instruction. -/
theorem rank_simulation {S T I J : Type} {a : VM S I} {b : VM T J}
    (wa : a.Terminates) (wb : b.Terminates) (rel : S → T → Prop)
    (sim : ∀ x y, rel x y → ∀ u, a.Step u x → ∃ v, b.Steps v y ∧ rel u v)
    {x y} (h : rel x y) : a.ordinalRank wa x ≤ b.ordinalRank wb y := by
  induction x using wa.induction generalizing y with
  | h x ih =>
    rw [a.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨u,e⟩
    obtain ⟨v,p,hv⟩ := sim x y h u e
    have dec {z t} (path : b.Steps z t) : b.ordinalRank wb z < b.ordinalRank wb t := by
      induction path with
      | single e => exact b.rank_lt wb e
      | tail _ e prev => exact prev.trans (b.rank_lt wb e)
    exact Order.succ_le_iff.mpr ((ih u e hv).trans_lt (dec p))

namespace MarkedDomain

abbrev Good := {s : Tape // ∃ f, Marked s f}
def engine : VM Good ℕ where
  exec x d y := machine.exec x.val d y.val

theorem wf : engine.Terminates := by
  constructor
  intro x
  exact InvImage.accessible (r := machine.Step) (a := x) Subtype.val
    (accessible x.property.choose_spec)

def value := engine.ordinalRank wf

theorem closed {s t} (h : ∃ f, Marked s f) (e : machine.Step t s) :
    ∃ f, Marked t f := Pads.marks_on_path h (.single e)

theorem lift {x : Good} {s} (p : Relation.TransGen machine.Step s x.val) :
    ∃ y : Good, engine.Steps y x ∧ y.val = s := by
  induction p using Relation.TransGen.head_induction_on with
  | @single a e => exact ⟨⟨a,closed x.property e⟩,.single e,rfl⟩
  | @head a b e _ ih =>
    obtain ⟨y,path,rfl⟩ := ih
    exact ⟨⟨a,closed y.property e⟩,path.head e,rfl⟩

theorem padded {x y : Good} {o} (pad : Pads x.val y.val o) : value x ≤ value y := by
  refine rank_simulation wf wf (fun a b => Pads a.val b.val o) ?_ pad
  intro a b h u e
  obtain ⟨v,path,more⟩ := h.simulate a.property b.property e
  obtain ⟨w,g,rfl⟩ := lift (x := b) path
  exact ⟨w,g,more⟩

theorem generated (x : State) : value ⟨x.val,marked x⟩ = rank x := by
  apply le_antisymm
  · refine rank_simulation wf terminates (fun a b => a.val = b.val) ?_ rfl
    intro a b eq u e
    have edge : machine.Step u.val b.val := eq ▸ (show machine.Step u.val a.val from e)
    exact ⟨⟨u.val,next_valid b.property edge⟩,.single edge,rfl⟩
  · refine rank_simulation terminates wf (fun a b => a.val = b.val) ?_ rfl
    intro a b eq u e
    have edge : machine.Step u.val b.val := eq ▸ (show machine.Step u.val a.val from e)
    exact ⟨⟨u.val,closed b.property edge⟩,.single edge,rfl⟩

end MarkedDomain
end Googology.BM4
