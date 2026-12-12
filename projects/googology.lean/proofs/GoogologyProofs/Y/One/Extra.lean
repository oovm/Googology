import GoogologyProofs.Y.One.Synchronize

namespace Googology.Y.One.Triangle

def raise (x : Term) : Term := ⟨encode x.val,standard x.property⟩

theorem raise_seed (k) : raise (One.seed k) = One.seed (k+1) := Subtype.ext (seed k)

theorem raise_step {x y : Term} (e : program.Step x y) : program.Step (raise x) (raise y) :=
  step (One.legal y.property) e

theorem strict {x y : Term} (lt : WordLt x y) : WordLt (raise x) (raise y) := by
  rw [← paths] at lt ⊢
  induction lt with
  | single e => exact .single (raise_step e)
  | tail _ e ih => exact ih.tail (raise_step e)

theorem reflects {x y : Term} : WordLt (raise x) (raise y) ↔ WordLt x y := by
  refine ⟨fun h => ?_,strict⟩
  rcases lt_trichotomy x.val y.val with l | e | g
  · exact l
  · obtain rfl := Subtype.ext e
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (strict (x := y) (y := x) g)).elim

def embedding : WordLt ↪r WordLt where
  toFun := raise
  inj' := by
    intro x y e
    rcases lt_trichotomy x.val y.val with l | eq | g
    · have b := strict (x := x) (y := y) l
      rw [e] at b
      exact (lt_irrefl _ b).elim
    · exact Subtype.ext eq
    · have b := strict (x := y) (y := x) g
      rw [e] at b
      exact (lt_irrefl _ b).elim
  map_rel_iff' := reflects

theorem cofinal (x : Term) : ∃ y, WordLt x (raise y) := by
  obtain ⟨n,l⟩ := seed_cofinal x
  refine ⟨One.seed n,?_⟩
  rw [raise_seed]
  exact lt_trans l (sound (a := One.seed n) (b := One.seed (n+1)) (seed_step n))

/-- At a unit-ending word only the positive copy counts can escape
the image of the simulated instruction. -/
def Extra (x : Term) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ y, program.exec (raise x) d y → Acc program.Step y

def UnitEnd (x : Term) : Prop := x.val ≠ [] ∧ (initial x.val).value (x.val.length-1) = 1

theorem lift_acc {x : Term} (acc : Acc program.Step x)
    (endings : ∀ z : Term, z.val ≤ x.val → UnitEnd z → Extra z) :
    Acc program.Step (raise x) := by
  induction acc with
  | intro x _ ih =>
    constructor
    rintro y ⟨d,ne,eq⟩
    have l : x.val ≠ [] := by
      intro h
      exact ne (by change encode x.val = [];rw [h];rfl)
    let n := x.val.length-1
    have len : x.val.length = n+1 := by have := List.length_pos_iff.mpr l;omega
    have a := One.legal x.property
    obtain ⟨v,e⟩ := progress a l d
    let z : Term := ⟨v,.next x.property ⟨d,e⟩⟩
    have edge : program.Step z x := ⟨d,e⟩
    have smaller := ih z edge (fun w le => endings w (le.trans (show z.val < x.val from sound edge).le))
    change instruction (encode x.val) d = some y.val at eq
    have same (s : instruction (encode x.val) d = some (encode v)) : Acc program.Step y := by
      have id : y = raise z := Subtype.ext (Option.some.inj (eq.symm.trans s))
      rwa [id]
    by_cases u : (initial x.val).value n = 1
    · rcases Nat.eq_zero_or_pos d with rfl | pos
      · apply same
        have e0 : instruction x.val 0 = some v := e.2
        rw [zero a l] at e0
        rw [zero (legal a) ne,← Option.some.inj e0,drop]
      · exact endings x le_rfl ⟨l,u⟩ d pos y ⟨ne,eq⟩
    · have pos := (anchored a len).pos n le_rfl
      have e0 : instruction x.val d = some v := e.2
      apply same
      rw [commute a len (by omega),e0]
      rfl

theorem next_seed (k : ℕ) (acc : Acc program.Step (One.seed k)) :
    Acc program.Step (One.seed (k+1)) ↔
      ∀ z : Term, z.val ≤ (One.seed k).val → UnitEnd z → Extra z := by
  rw [← raise_seed]
  refine ⟨fun h z le _ d _ y e => ?_,fun check => lift_acc acc check⟩
  have az : Acc program.Step (raise z) := by
    rcases le.lt_or_eq with l | eq
    · apply accessible_of_path _ h
      rw [paths]
      exact strict l
    · rwa [show z = One.seed k from Subtype.ext eq]
  exact az.inv ⟨d,e⟩

theorem criterion :
    program.Terminates ↔ ∀ z : Term, UnitEnd z → Extra z := by
  refine ⟨fun h _ _ _ _ _ _ => h.apply _,fun check => seed_test.mpr ?_⟩
  intro k
  induction k with
  | zero => exact through_three (by change [1,2] ≤ [1,3];decide)
  | succ k ih => exact (next_seed k ih).mpr fun z _ => check z

theorem four :
    Acc program.Step (One.seed 2) ↔
      ∀ z : Term, z.val ≤ [1,3] → UnitEnd z → Extra z :=
  next_seed 1 three_accessible

end Googology.Y.One.Triangle
