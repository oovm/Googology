import GoogologyProofs.Y.One.Order

namespace Googology.Y.One
open Ordinal

def seed (h : ℕ) : Term := ⟨[1,h+2],.start ⟨h,rfl⟩⟩
def threshold : Term := ⟨[1,2,4],.next (seed 1).property ⟨2,routes.lift 2⟩⟩

theorem embed_flat {w : List ℕ} (h : Flat.Standard w) : Standard w := by
  have g : Lift.FromSeed raw w := Lift.reachable routes (.inl ⟨w,h⟩)
  clear h
  induction g with
  | start e => exact .start ⟨1,e⟩
  | next _ e ih => exact .next ih e

theorem stay_flat {w v : List ℕ} (h : Flat.Standard w) (e : raw.Step v w) : Flat.Standard v := by
  obtain ⟨x,rfl⟩ := (Flat.generated_iff w).mp h
  obtain ⟨d,live,eq⟩ := e
  rw [flat_instruction x ((Zero.Native.nonempty _).mp live) d] at eq
  exact .next h ⟨d,live,(Option.some.inj eq).symm⟩

theorem flat_iff (x : Term) : Flat.Standard x.val ↔ WordLt x threshold := by
  refine ⟨fun h => Lift.flat_lt ⟨x.val,h⟩ 0,fun lt => ?_⟩
  have p : program.Steps x threshold := by rw [paths];exact lt
  clear lt
  induction p using Relation.TransGen.head_induction_on with
  | single e =>
    obtain ⟨i,_,g⟩ := e
    change instruction [1,2,4] i = _ at g
    rw [stairs i] at g
    exact .start ⟨i+1,Option.some.inj g⟩
  | head e _ ih => exact stay_flat ih e

abbrev Below := {x : Term // WordLt x threshold}
abbrev BelowLt := Subrel WordLt (fun x => WordLt x threshold)

def forget (x : Below) : Flat.Term := ⟨x.val.val,(flat_iff _).mpr x.property⟩

def flatIso : BelowLt ≃r Flat.Earlier where
  toEquiv := {
    toFun := forget
    invFun := fun a =>
      let x : Term := ⟨a.val,embed_flat a.property⟩
      ⟨x,(flat_iff x).mp a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

instance : IsWellOrder Below BelowLt where
  wf := by
    apply Subrelation.wf (r := InvImage Flat.Earlier forget) _
      (InvImage.wf _ (inferInstance : IsWellOrder _ Flat.Earlier).wf)
    exact fun e => e
  trichotomous x y h k := Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt k) (le_of_not_gt h)))

theorem threshold_type : type BelowLt = ε₀ :=
  (type_eq.mpr ⟨flatIso⟩).trans Flat.limit

theorem threshold_accessible : Acc program.Step threshold := by
  have all (x : Below) : Acc program.Step x.val := by
    induction x using (inferInstance : IsWellOrder Below BelowLt).wf.induction with
    | h x ih =>
      constructor
      intro a e
      have lt : WordLt a threshold := lt_trans (sound e) x.property
      exact ih ⟨a,lt⟩ (sound e)
  exact .intro _ (fun a e => all ⟨a,sound e⟩)

theorem accessible_of_path {a b : Term} (path : program.Steps a b) :
    Acc program.Step b → Acc program.Step a := by
  induction path with
  | single e => exact fun acc => acc.inv e
  | tail _ e ih => exact fun acc => ih (acc.inv e)

/-- The first lifted threshold and its entire strict initial segment are accessible,
even before establishing well-foundedness above this threshold. -/
theorem below_terminates {x : Term} (le : x.val ≤ threshold.val) :
    Acc program.Step x := by
  rcases le.lt_or_eq with h | h
  · have p : program.Steps x threshold := by rw [paths];exact h
    exact accessible_of_path p threshold_accessible
  · exact (Subtype.ext h : x = threshold).symm ▸ threshold_accessible

end Googology.Y.One
