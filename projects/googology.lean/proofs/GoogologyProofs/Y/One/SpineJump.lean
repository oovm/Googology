import GoogologyProofs.Y.One.SpineHard

namespace Googology.Y.One.Spine

variable {v w u : Word} {x : ℕ → Word} {i b : ℕ → ℕ} {n : ℕ}

/-- Stop exactly at the first subsequent hard word. The source need not
be hard, so the same relation can also start inside a skipped interval. -/
inductive Hop : Word → Word → Prop
  | land {v w : Word} : machine.Step v w → Hard v → Hop v w
  | pass {v w u : Word} : machine.Step u w → ¬Hard u → Hop v u → Hop v w

def jumps : VM Word Unit where
  exec w _ v := Hop v w

theorem hop_iff : jumps.Step v w ↔ Hop v w := ⟨fun ⟨_,h⟩ => h,fun h => ⟨(),h⟩⟩

theorem Hop.spec (h : Hop v w) : Hard v ∧ machine.Steps v w := by
  induction h with
  | land e g => exact ⟨g,.single e⟩
  | pass e _ _ ih => exact ⟨ih.1,ih.2.tail e⟩

theorem compress (a : Acc machine.Step w) : Acc jumps.Step w := by
  have r : Acc machine.Steps w := a.transGen
  clear a
  induction r with
  | intro w _ ih =>
    constructor
    intro v e
    exact ih _ (hop_iff.mp e).spec.2

theorem Trace.land (t : Trace x i b) (z : x 0 = [1,n+3]) (m : ℕ) :
    ∃ j, jumps.Step (x j) (x m) := by
  obtain ⟨r,l,h⟩ := t.hard z (m+1)
  suffices ∀ d a : ℕ, r = a+1+d → ∃ j, Hop (x j) (x a) by
    obtain ⟨j,e⟩ := this (r-(m+1)) m (by omega)
    exact ⟨_,hop_iff.mpr e⟩
  intro d
  induction d with
  | zero =>
    intro a eq
    exact ⟨a+1,.land (t.step a) (by rwa [show a+1 = r by omega])⟩
  | succ d ih =>
    intro a eq
    by_cases g : Hard (x (a+1))
    · exact ⟨a+1,.land (t.step a) g⟩
    obtain ⟨j,e⟩ := ih (a+1) (by omega)
    exact ⟨j,.pass (t.step a) g e⟩

theorem Trace.inaccessible (t : Trace x i b) (z : x 0 = [1,n+3]) (m : ℕ) :
    ¬Acc jumps.Step (x m) := by
  suffices ∀ v, Acc jumps.Step v → ∀ k, x k = v → False from fun a => this _ a m rfl
  intro v a
  induction a with
  | intro v _ ih =>
    rintro k rfl
    obtain ⟨j,e⟩ := t.land z k
    exact ih _ e j rfl

theorem seed_jump (n : ℕ) :
    Acc jumps.Step [1,n+3] ↔ Acc machine.Step [1,n+3] := by
  refine ⟨fun a => Classical.byContradiction fun bad => ?_,compress⟩
  obtain ⟨x,i,b,z,t⟩ := (trace_iff _).mp bad
  exact t.inaccessible z 0 (by rwa [z])

def JumpAll := ∀ n : ℕ, Acc jumps.Step [1,n+4]

theorem jump_all : JumpAll ↔ All := by
  constructor
  · intro a n
    cases n with
    | zero => exact three
    | succ n => exact (seed_jump (n+1)).mp (a n)
  · exact fun a n => compress (a (n+1))

theorem jump_global : program.Terminates ↔ JumpAll := global.trans jump_all.symm

theorem jump_four : Acc program.Step (One.seed 2) ↔ Acc jumps.Step [1,4] := by
  rw [seed_equiv 1,and_iff_right three_accessible]
  exact (seed_jump 1).symm

theorem jump_limit (a : JumpAll) :
    One.limit (jump_global.mpr a) = ⨆ n, cumulative (jump_all.mp a) n :=
  limit (jump_all.mp a)

end Googology.Y.One.Spine
