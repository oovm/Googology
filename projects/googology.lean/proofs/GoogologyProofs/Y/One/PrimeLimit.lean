import GoogologyProofs.Y.One.PrimePower

noncomputable section
namespace Googology.Y.One.Prime
open Triangle Ordinal

theorem raised (x : Term) (ne : x.val ≠ []) : Single (raise x).val := by
  have l := List.length_pos_iff.mpr ne
  let n := x.val.length-1
  have len : x.val.length = n+1 := by omega
  have a := anchored (legal x.property) len
  change Single (encode x.val)
  refine ⟨List.length_pos_iff.mp (by rwa [length]),fun i lo hi => ?_⟩
  rw [length] at hi
  rw [at_index hi,Triangle.read,ite_eq_left lo]
  exact Nat.add_le_add (Triangle.positive (a.pos _ (by omega)) _)
    (Triangle.positive (a.pos _ (by omega)) _)

def lift (x : Term) : State :=
  ⟨raise (successor x),raised _ (by simp [successor])⟩

theorem strict {x y : Term} (l : WordLt x y) : Earlier (lift x) (lift y) :=
  Triangle.strict (lt_of_le_of_lt (succ_le l) (sound ((successor_step y y).mpr rfl)))

theorem lower {x : Term} (a : Acc program.Step x) (b : Acc program.Step (lift x).val) :
    ω ^ before a ≤ before b := by
  let _ := belowOrder a
  let _ := order b
  let emb : Prior x ↪r OrderOn (lift x) :=
    RelEmbedding.ofMonotone (fun y => ⟨lift y.val,strict y.property⟩) (fun _ _ l => strict l)
  rw [power (lift x) b]
  exact opow_le_opow_right omega0_pos emb.ordinal_type_le

theorem fixed (wf : program.Terminates) : ω ^ One.limit wf = One.limit wf := by
  let _ := ordered wf
  refine le_antisymm ?_ (isNormal_opow one_lt_omega0).strictMono.le_apply
  have e : One.limit wf = ⨆ k, One.rank wf (One.seed k) := limit_eq wf
  conv => lhs; rw [e]
  have cont : ω ^ (⨆ k, One.rank wf (One.seed k)) = ⨆ k, ω ^ One.rank wf (One.seed k) :=
    (isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small
  rw [cont]
  apply Ordinal.iSup_le
  intro k
  let x := One.seed k
  have rank (u : Term) : One.rank wf u = before (wf.apply u) := by
    rw [One.exact_rank,← type_subrel]
    rfl
  rw [rank]
  apply (lower _ (wf.apply (lift x).val)).trans
  rw [← rank,One.exact_rank]
  exact (typein_lt_type _ _).le

abbrev Part (w : Term) := {x : State // Block w x.val}
abbrev InPart (w : Term) := Subrel Earlier (fun x => Block w x.val)

def localMachine (w : Term) : VM (Part w) ℕ where
  exec x d y := machine.exec x.val d y.val

theorem local_of_upper {w : Term} (a : Acc program.Step (raise (successor w))) :
    (localMachine w).Terminates := by
  constructor
  intro x
  have acc : Acc program.Step x.val.val :=
    accessible_of_path (by rw [One.paths];exact x.property.2) a
  exact InvImage.accessible (r := machine.Step) (a := x) Subtype.val ((acc_iff x.val).mpr acc)

theorem internal {w : Term} (base : Acc program.Step (raise w))
    (h : (localMachine w).Terminates) (x : Part w) : Acc machine.Step x.val := by
  induction x using h.induction with
  | h x ih =>
    by_cases e : x.val.val = raise w
    · apply (acc_iff _).mpr
      rwa [e]
    constructor
    intro y f
    exact ih ⟨y,stays x.property e f⟩ f

theorem lift_accessible {w : Term} (a : Acc program.Step w)
    (check : ∀ z, WordLt z w → (localMachine z).Terminates) :
    Acc program.Step (raise w) := by
  induction a with
  | intro w _ ih =>
    by_cases ne : w.val = []
    · have e : (raise w).val = [] := by simp [raise,ne,encode]
      exact Acc.intro _ fun _ ⟨_,live,_⟩ => (live e).elim
    apply to_full (w := ⟨raise w,raised w ne⟩)
    constructor
    intro y f
    obtain ⟨z,edge,b⟩ := exits (x := w) (y := y.val) f
    have lt := sound edge
    have base := ih z edge (fun v l => check v (lt_trans l lt))
    exact internal base (check z lt) ⟨y,b⟩

theorem local_test {w : Term} (a : Acc program.Step w) :
    Acc program.Step (raise w) ↔ ∀ z, WordLt z w → (localMachine z).Terminates := by
  refine ⟨fun h z l => local_of_upper ?_,lift_accessible a⟩
  rcases (monotone (succ_le l)).lt_or_eq with g | eq
  · exact accessible_of_path (by rw [One.paths];exact g) h
  · rwa [show raise (successor z) = raise w from Subtype.ext eq]

theorem four :
    Acc program.Step (One.seed 2) ↔ ∀ z : First.Segment, (localMachine z.val).Terminates := by
  rw [← raise_seed 1,local_test three_accessible]
  exact ⟨fun h z => h _ z.property,fun h w l => h ⟨w,l⟩⟩

theorem all : program.Terminates ↔ ∀ w, (localMachine w).Terminates :=
  ⟨fun h _ => local_of_upper (h.apply _),fun check => seed_test.mpr (by
    intro n
    induction n with
    | zero => exact through_three (by change [1,2] ≤ [1,3];decide)
    | succ n ih => rw [← raise_seed];exact lift_accessible ih (fun w _ => check w))⟩

theorem three :
    type Zero.Native.Earlier = ω ^ index (seed 1) three_accessible :=
  First.initial_type.symm.trans (power (seed 1) three_accessible)

theorem small {w : Term} (l : WordLt w (One.seed 0)) : (localMachine w).Terminates := by
  apply local_of_upper
  apply through_three
  have h := monotone (succ_le l)
  rw [raise_seed] at h
  exact h

theorem mixed :
    Acc program.Step (One.seed 2) ↔
      ∀ w : Term, [1,2] ≤ w.val → w.val < [1,3] → (localMachine w).Terminates := by
  rw [four]
  refine ⟨fun h w _ l => h ⟨w,l⟩,fun h w => ?_⟩
  rcases lt_or_ge w.val.val [1,2] with l | g
  · exact small l
  · exact h _ g w.property

end Googology.Y.One.Prime
