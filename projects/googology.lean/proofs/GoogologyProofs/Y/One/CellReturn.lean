import GoogologyProofs.Y.One.CellRow

namespace Googology.Y.One.Cell
open Triangle Spine

/-- The cumulative-sum description of the first instruction cannot be
iterated as a same-index simulation. A trailing unit becomes a copy. -/
theorem copy (d : ℕ) :
    instruction [1,3,1] d = some [1,3] ∧
    Suffix.machine.exec [5,6] d (Prime.copies [5] d) := by
  refine ⟨rfl,.inr ⟨by decide,?_⟩⟩
  exact plain_output (a := 5) (t := []) (by decide) (by simp) [1,2] d

/-- Only a return to an accessible base is at issue. -/
def Returns (w : Term) : Prop :=
  Acc program.Step (raise w) → Acc program.Step (raise (successor w))

theorem lift {x : Term} (a : Acc program.Step x) :
    Acc program.Step (raise x) ↔ ∀ w, WordLt w x → Returns w := by
  constructor
  · intro h w l _
    rcases (Triangle.monotone (succ_le l)).lt_or_eq with g|eq
    · exact accessible_of_path (by rw [paths];exact g) h
    · rwa [show raise (successor w) = raise x from Subtype.ext eq]
  · intro check
    induction a with
    | intro x _ ih =>
      constructor
      intro y e
      obtain ⟨z,f,b⟩ := exits e
      have r := check z (sound f) (ih z f fun w l => check w (lt_trans l (sound f)))
      exact accessible_of_path (by rw [paths];exact b.2) r

theorem four : Acc program.Step (One.seed 2) ↔ ∀ w : Term, w.val < [1,3] → Returns w := by
  rw [← raise_seed 1]
  exact lift three_accessible

theorem global : program.Terminates ↔ ∀ w, Returns w := by
  refine ⟨fun wf w _ => wf.apply _,fun h => seed_test.mpr ?_⟩
  intro n
  induction n with
  | zero => exact through_three (by change [1,2] ≤ [1,3];decide)
  | succ n ih => rw [← raise_seed];exact (lift ih).mpr fun w _ => h w

theorem failure (w : Term) : ¬Returns w ↔
    Acc program.Step (raise w) ∧ ∃ d : ℕ, 0 < d ∧ ∃ y : Term,
      program.exec (raise (successor w)) d y ∧ ¬Acc program.Step y := by
  constructor
  · intro bad
    obtain ⟨a,b⟩ := not_imp.mp bad
    refine ⟨a,?_⟩
    by_contra! no
    apply b
    constructor
    rintro y ⟨d,e⟩
    rcases Nat.eq_zero_or_pos d with rfl|p
    · have h : y = raise w := Subtype.ext
        (Option.some.inj (e.2.symm.trans (One.zero (One.legal (raise (successor w)).property) e.1))
          |>.trans (drop_raised w))
      rwa [h]
    · exact no d p y e
  · rintro ⟨a,d,_,y,e,b⟩ f
    exact b ((f a).inv ⟨d,e⟩)

/-- Two different source words cannot both straddle the end of the
accessible initial segment. -/
theorem unique_failure {w z : Term} (a : ¬Returns w) (b : ¬Returns z) : w = z := by
  have no {u v : Term} (f : ¬Returns u) (g : ¬Returns v) (l : WordLt u v) : False := by
    have av := (not_imp.mp g).1
    apply (not_imp.mp f).2
    rcases (Triangle.monotone (succ_le l)).lt_or_eq with lt|eq
    · exact accessible_of_path (by rw [paths];exact lt) av
    · rwa [show raise (successor u) = raise v from Subtype.ext eq]
  exact Subtype.ext (le_antisymm (le_of_not_gt (no b a)) (le_of_not_gt (no a b)))

theorem first_failure : ¬Acc program.Step (One.seed 2) ↔
    ∃! w : Term, w.val < [1,3] ∧ ¬Returns w := by
  rw [four]
  constructor
  · intro h
    obtain ⟨w,b⟩ := not_forall.mp h
    exact ⟨w,not_imp.mp b,fun _ t => unique_failure t.2 (not_imp.mp b).2⟩
  · rintro ⟨w,⟨l,b⟩,_⟩ h
    exact b (h w l)

theorem cutoff {w : Term} (bad : ¬Returns w) :
    ∃ k : ℕ, 0 < k ∧ ∀ d y, program.exec (raise (successor w)) d y →
      (Acc program.Step y ↔ d < k) := by
  classical
  let F (d : ℕ) := ∃ y, program.exec (raise (successor w)) d y ∧ ¬Acc program.Step y
  obtain ⟨a,d,_,y,e,b⟩ := (failure w).mp bad
  have ex : ∃ d, F d := ⟨d,y,e,b⟩
  let k := Nat.find ex
  obtain ⟨u,r,t⟩ := Nat.find_spec ex
  have p : 0 < k := by
    by_contra! z
    have f : program.exec (raise (successor w)) 0 u := (show k = 0 by omega) ▸
      (show program.exec (raise (successor w)) k u from r)
    have eq : u = raise w := Subtype.ext
      ((Option.some.inj (f.2.symm.trans (One.zero (One.legal (raise (successor w)).property) f.1))).trans
        (drop_raised w))
    exact t (eq.symm ▸ a)
  refine ⟨k,p,fun i v g => ⟨fun good => ?_,fun l => ?_⟩⟩
  · by_contra! le
    have pre := One.branches le r.2 g.2
    apply t
    rcases (prefix_le pre).lt_or_eq with lt|eq
    · exact accessible_of_path (by rw [paths];exact lt) good
    · rwa [show u = v from Subtype.ext eq]
  · exact Classical.byContradiction fun no => (Nat.find_min ex l) ⟨v,g,no⟩

end Googology.Y.One.Cell
