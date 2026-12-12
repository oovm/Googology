import GoogologyProofs.Y.One.Partition

namespace Googology.Y.One.Triangle

abbrev Fiber (w : Term) := {x : Term // Block w x}
abbrev Inside (w : Term) := Subrel WordLt (Block w)

/-- Restrict the VM to a single interval. Crossing its lower endpoint
is a return to the caller and does not count as an internal step. -/
def localVM (w : Term) : VM (Fiber w) ℕ where
  exec x d y := program.exec x.val d y.val

theorem local_paths (w : Term) : (localVM w).Steps = Inside w := by
  funext x y
  apply propext
  constructor
  · intro p
    have q : program.Steps x.val y.val := by
      induction p with
      | single e => exact .single e
      | tail _ e ih => exact ih.tail e
    exact path_lt q
  · intro l
    have p : program.Steps x.val y.val := by rw [paths];exact l
    suffices ∀ {a b : Term}, program.Steps a b → ∀ (ha : Block w a) (hb : Block w b),
        (localVM w).Steps ⟨a,ha⟩ ⟨b,hb⟩ from this p x.property y.property
    intro a b q
    induction q with
    | single e => exact fun _ _ => .single e
    | @tail b c pre e ih =>
      intro ha hc
      have hb : Block w b :=
        ⟨ha.1.trans (le_of_lt (path_lt pre)),lt_trans (sound e) hc.2⟩
      exact (ih ha hb).tail e

theorem local_iff (w : Term) : (localVM w).Terminates ↔ WellFounded (Inside w) := by
  refine ⟨fun wf => ?_,fun wf => Subrelation.wf (fun e => sound e) wf⟩
  rw [← local_paths];exact wf.transGen

theorem local_of_acc {w : Term} (a : Acc program.Step (raise (successor w))) :
    (localVM w).Terminates := by
  constructor
  intro x
  have p : program.Steps x.val (raise (successor w)) := by rw [paths];exact x.property.2
  exact InvImage.accessible (r := program.Step) (a := x) Subtype.val (accessible_of_path p a)

/-- The induction on a source word pays only for transitions between
intervals. All transitions inside an interval are paid for locally. -/
theorem lift_local {w : Term} (a : Acc program.Step w)
    (smaller : ∀ z, WordLt z w → (localVM z).Terminates) :
    Acc program.Step (raise w) := by
  induction a with
  | intro w _ ih =>
    constructor
    intro x e
    obtain ⟨z,edge,b⟩ := exits e
    have lt := sound edge
    have base := ih z edge (fun v l => smaller v (lt_trans l lt))
    suffices ∀ t : Fiber z, Acc program.Step t.val from this ⟨x,b⟩
    intro t
    induction t using (smaller z lt).induction with
    | h t sub =>
      by_cases id : t.val = raise z
      · rwa [id]
      constructor
      intro v f
      exact sub ⟨v,stays t.property id f⟩ f

theorem next_iff {w : Term} (a : Acc program.Step w) :
    Acc program.Step (raise w) ↔ ∀ z, WordLt z w → (localVM z).Terminates := by
  refine ⟨fun h z l => local_of_acc ?_,lift_local a⟩
  rcases (monotone (succ_le l)).lt_or_eq with g | eq
  · exact accessible_of_path (by rw [paths];exact g) h
  · rwa [show raise (successor z) = raise w from Subtype.ext eq]

theorem four_iff :
    Acc program.Step (One.seed 2) ↔ ∀ z : First.Segment, (localVM z.val).Terminates := by
  rw [← raise_seed 1,next_iff three_accessible]
  exact ⟨fun h z => h _ z.property,fun h w l => h ⟨w,l⟩⟩

theorem global_iff : program.Terminates ↔ ∀ w, (localVM w).Terminates := by
  refine ⟨fun h w => local_of_acc (h.apply _),fun check => seed_test.mpr ?_⟩
  intro n
  induction n with
  | zero => exact through_three (by change [1,2] ≤ [1,3];decide)
  | succ n ih => rw [← raise_seed];exact lift_local ih (fun w _ => check w)

theorem local_cut {w : Term} (live : w.val ≠ []) :
    (localVM w).Terminates ↔ ∀ d, Acc (localVM w).Step ⟨point w live d,in_block live d⟩ := by
  refine ⟨fun h d => h.apply _,fun check => ⟨fun x => ?_⟩⟩
  obtain ⟨d,l⟩ := block_cofinal live x.property
  have p : (localVM w).Steps x ⟨point w live d,in_block live d⟩ := by rw [local_paths];exact l
  suffices ∀ {u v}, (localVM w).Steps u v → Acc (localVM w).Step v → Acc (localVM w).Step u from
    this p (check d)
  intro u v path
  induction path with
  | single e => exact fun h => h.inv e
  | tail _ e ih => exact fun h => ih (h.inv e)

end Googology.Y.One.Triangle
