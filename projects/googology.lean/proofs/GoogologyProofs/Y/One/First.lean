import GoogologyProofs.Y.One.Three
import GoogologyProofs.BM4.PaddedRank

noncomputable section
namespace Googology.Y.One.First
open BM4 Ordinal
open BM4.MarkedDomain

abbrev Domain := Lift.State raw
abbrev Less := Lift.Before raw
def run : VM Domain ℕ := raw.generated (fun w => w = [1,3])
theorem wf : run.Terminates := three_terminates

def top : Domain := ⟨[1,3],.start rfl⟩
def powers (n : ℕ) : Domain := ⟨Lift.branch n,.next top.property ⟨n,routes.lift n⟩⟩

def asTerm (x : Domain) : Term := by
  refine ⟨x.val,?_⟩
  have g := x.property
  generalize x.val = v at *
  induction g with
  | start h => exact .start ⟨1,h⟩
  | next _ e ih => exact .next ih e

theorem sound : run.Sound Less :=
  fun _ y e => step_lt (legal (asTerm y).property) e

theorem paths : run.Steps = Less := by
  funext a b
  apply propext
  refine ⟨fun p => run.sound_paths Less sound (fun h k => lt_trans h k) p,fun l => ?_⟩
  have p : program.Steps (asTerm a) (asTerm b) := by rw [One.paths];exact l
  suffices ∀ {x y : Term}, program.Steps x y → ∀ u v : Domain, u.val = x.val → v.val = y.val →
      run.Steps u v from this p a b rfl rfl
  intro x y q
  induction q with
  | single e =>
    intro u v eu ev
    apply Relation.TransGen.single
    change raw.Step u.val v.val
    rw [eu,ev]
    exact e
  | @tail x y pre e ih =>
    intro u v eu ev
    have edge : raw.Step x.val v.val := by rw [ev];exact e
    let mid : Domain := ⟨x.val,.next v.property edge⟩
    exact (ih u mid eu rfl).tail edge

instance : IsWellOrder Domain Less where
  wf := by rw [← paths];exact First.wf.transGen
  trichotomous _ _ a b := Subtype.ext (le_antisymm (le_of_not_gt b) (le_of_not_gt a))

def height := run.ordinalRank wf

theorem exact_height (x : Domain) : height x = typein Less x :=
  (run.covers_iff_rank wf Less sound).mp
    ((run.covers_iff_paths Less wf sound (fun h k => lt_trans h k)).mpr paths) x

theorem chart_height {x : Good} {y : Domain} (c : Chart x.val) (eq : Zero.word x.val = y.val) :
    value x = height y := by
  let rel : Good → Domain → Prop := fun t w => Chart t.val ∧ Zero.word t.val = w.val
  apply le_antisymm
  · refine rank_simulation MarkedDomain.wf wf rel ?_ ⟨c,eq⟩
    rintro a b ⟨ch,f⟩ u ⟨d,live,e⟩
    have edge : raw.Step (Zero.word u.val) b.val := by
      rw [← f,e]
      exact ⟨d,(Zero.Native.nonempty _).mpr live,ch.instruction_eq live d⟩
    refine ⟨⟨_,.next b.property edge⟩,.single edge,?_,rfl⟩
    rw [e]
    exact ch.expand live d
  · refine rank_simulation wf MarkedDomain.wf (fun w t => rel t w) ?_ ⟨c,eq⟩
    rintro b a ⟨ch,f⟩ u ⟨d,live,e⟩
    rw [← f] at live e
    have ne := (Zero.Native.nonempty _).mp live
    have next := ch.expand ne d
    rw [ch.instruction_eq ne d] at e
    exact ⟨⟨_,next.marked⟩,.single ⟨d,ne,rfl⟩,next,Option.some.inj e⟩

def ramp (n : ℕ) : Good := ⟨taper n,(taper_chart n).marked⟩

theorem power_height (n) : height (powers n) = value (ramp n) :=
  (chart_height (x := ramp n) (y := powers n) (taper_chart n) (taper_word n)).symm

theorem lower (h : ℕ) : rowType h ≤ height (powers (h+1)) := by
  rw [power_height,rowType_rank,← MarkedDomain.generated]
  apply padded (o := h)
  change Pads (BM4.seed (h+1)) (taper (h+1)) h
  refine ⟨by simp [taper,BM4.seed,Nat.add_assoc],?_,?_⟩
  · intro i hi
    change i < 2 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact Nat.zero_le _
    · rw [taper_at le_rfl];exact le_rfl
  · intro i hi r u
    change i < 2 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (Nat.not_lt_zero _ u).elim
    · rw [taper_at le_rfl];rfl

theorem upper (n : ℕ) : height (powers n) < rowType n := by
  rw [power_height]
  apply lt_of_le_of_lt _ (Cuts.upper n n)
  unfold Cuts.boundary
  rw [← MarkedDomain.generated]
  apply padded (o := 0)
  change Pads (taper n) (diagonal n n).val 0
  obtain ⟨len,z,cols⟩ := diagonal_shape n n
  refine ⟨by simp [len,taper],?_,?_⟩
  · intro i hi
    simp only [taper,tab_length] at hi
    rw [taper_at (Nat.le_of_lt_succ hi),Nat.zero_add]
    cases i with
    | zero => exact Nat.zero_le _
    | succ i =>
      rw [(cols i (by omega)).1]
      exact Nat.le_of_lt_succ hi
  · intro i hi r u
    simp only [taper,tab_length] at hi
    rw [taper_at (Nat.le_of_lt_succ hi)] at u ⊢
    change r < i at u
    rw [Nat.zero_add,Nat.zero_add]
    cases i with
    | zero => omega
    | succ i => exact (cols i (by omega)).2 r (by omega)

theorem limit : height top = ⨆ h, rowType h := by
  apply le_antisymm
  · rw [height,run.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨x,n,_,e⟩
    change instruction [1,3] n = some x.val at e
    rw [lifted_branch] at e
    have same : x = powers n := Subtype.ext (Option.some.inj e).symm
    subst x
    exact (Order.succ_le_iff.mpr (upper n)).trans (Ordinal.le_iSup rowType n)
  · exact Ordinal.iSup_le fun h => (lower h).trans
      (run.rank_lt wf (a := powers (h+1)) (b := top) ⟨h+1,routes.lift _⟩).le

theorem zero_type : typein Less top = type Zero.Native.Earlier :=
  (exact_height top).symm.trans (limit.trans Zero.Native.orderType.symm)

theorem full_domain (x : Term) : Lift.FromSeed raw x.val ↔ x.val ≤ [1,3] := by
  constructor
  · intro h
    let a : Domain := ⟨x.val,h⟩
    exact (below_iff (x := asTerm a) (y := One.seed 1)).mpr (by
      change Reach x.val [1,3]
      clear a
      generalize x.val = w at *
      induction h with
      | start e => rw [show _ = [1,3] from e]
      | next _ e ih => exact ih.head e)
  · intro le
    have p := (below_iff (x := x) (y := One.seed 1)).mp le
    change Reach x.val [1,3] at p
    clear le
    generalize x.val = w at *
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .start rfl
    | head e _ ih => exact .next ih e

abbrev Segment := {x : Term // WordLt x (One.seed 1)}
abbrev SegmentLt := Subrel WordLt (fun x => WordLt x (One.seed 1))
abbrev Part := {x : Domain // Less x top}
abbrev PartLt := Subrel Less (fun x => Less x top)

def segmentIso : SegmentLt ≃r PartLt where
  toEquiv := {
    toFun := fun x =>
      ⟨⟨x.val.val,(full_domain x.val).mpr (le_of_lt x.property)⟩,x.property⟩
    invFun := fun x => ⟨asTerm x.val,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

instance : IsWellOrder Segment SegmentLt where
  wf := by
    apply Subrelation.wf (r := InvImage PartLt segmentIso) _
      (InvImage.wf _ (inferInstance : IsWellOrder _ PartLt).wf)
    exact fun e => segmentIso.map_rel_iff.mpr e
  trichotomous _ _ a b := Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt b) (le_of_not_gt a)))

theorem initial_type : type SegmentLt = type Zero.Native.Earlier :=
  (type_eq.mpr ⟨segmentIso⟩).trans ((type_subrel Less top).trans zero_type)

theorem rank_three (h : program.Terminates) :
    One.rank h (One.seed 1) = type Zero.Native.Earlier := by
  let _ := ordered h
  rw [One.exact_rank,← type_subrel]
  exact initial_type

theorem strict (h : program.Terminates) : type Zero.Native.Earlier < One.limit h := by
  let _ := ordered h
  rw [← rank_three h,One.exact_rank]
  exact typein_lt_type _ _

end Googology.Y.One.First
