import GoogologyProofs.Y.One.SpineChain

namespace Googology.Y.One.Spine

variable {w v : Word} {x : ℕ → Word} {i b : ℕ → ℕ} {n : ℕ}

/-- Keep only choices unsupported by the settled prefix. -/
def gaps : VM Word (ℕ × ℕ) where
  exec w i y := machine.exec w i y ∧ ¬ Chain y.dropLast i.2

theorem gaps_step (e : gaps.Step v w) : machine.Step v w := by
  obtain ⟨i,h,_⟩ := e
  exact ⟨i,h⟩

theorem gaps_of_acc (a : Acc machine.Step w) : Acc gaps.Step w := by
  induction a with
  | intro w _ ih =>
    constructor
    intro v e
    exact ih _ (gaps_step e)

theorem restore_gaps (g : Node w) (a : Acc gaps.Step w) (k : Ready (read w 1)) :
    Ready w := by
  induction a with
  | intro w _ ih =>
    have extend (n b : ℕ) (l : 0 < n) (r : Ready (read w n)) (p : 0 < b)
        (e : b ≤ digit w n) : Ready (read w n ++ [b]) := by
      induction b with
      | zero => omega
      | succ b sub =>
        have std := contains g.std g.active p e
        by_cases c : Chain (read w n) (b+1)
        · exact c.ready r std
        rcases b with _|⟨_|b⟩
        · exact ready_one r
        · exact ready_two (g.single_read l) r std
        have edge : gaps.Step (read w n ++ [b+3]) w :=
          ⟨(n,b+3),⟨l,(by change 2 < b+3;omega),e,rfl⟩,by rw [List.dropLast_concat];exact c⟩
        apply ih _ edge (g.child (gaps_step edge))
        rw [one std (by omega)]
        exact sub (by omega) (by omega)
    have ready (n) : Ready (read w (n+1)) := by
      induction n with
      | zero => exact k
      | succ n prev =>
        rw [next g.std g.active (n+1)]
        exact extend (n+1) _ (by omega) prev
          (positive g.std g.active _) le_rfl
    apply (ready_iff g.std).mpr
    constructor
    rintro y ⟨d,_,e⟩
    have t := original g.std g.active e
    let i := y.val.length - (w.length-1)
    have smaller : y.val < read w (i+1) :=
      lt_of_eq_of_lt t.symm (rise g.std g.active (Nat.lt_succ_self i))
    exact (ready_iff y.property).mp (ready_down (ready i) y.property smaller)

theorem gaps_divide (g : Node w) :
    Ready w ↔ Ready (read w 1) ∧ Acc gaps.Step w :=
  ⟨fun a => ⟨((divide g).mp a).1,gaps_of_acc (of_ready g a)⟩,
    fun a => restore_gaps g a.2 a.1⟩

theorem gaps_global : program.Terminates ↔ ∀ n : ℕ, Acc gaps.Step [1,n+3] := by
  refine ⟨fun wf n => gaps_of_acc (global.mp wf n),fun a => seed_test.mpr ?_⟩
  intro n
  induction n with
  | zero => exact through_three (by change [1,2] ≤ [1,3];decide)
  | succ n ih =>
    apply (ready_iff (One.seed (n+1)).property).mp
    apply restore_gaps (seed_node n) (a n)
    rw [seed_read]
    exact ⟨(One.seed n).property,ih⟩

theorem gaps_four : Acc program.Step (One.seed 2) ↔ Acc gaps.Step [1,4] := by
  rw [← ready_iff (One.seed 2).property]
  change Ready [1,4] ↔ _
  rw [gaps_divide (seed_node 1),seed_read 1]
  exact and_iff_right ⟨(One.seed 1).property,three_accessible⟩

theorem gaps_trace (h : ¬Acc gaps.Step w) :
    ∃ x i b, x 0 = w ∧ Trace x i b ∧ (∀ k, ¬ Chain (x (k+1)).dropLast (b k)) := by
  let Bad := {v // ¬Acc gaps.Step v}
  have advance (v : Bad) : ∃ u : Bad, gaps.Step u.val v.val := by
    by_contra g
    apply v.property
    constructor
    intro y e
    exact Classical.byContradiction fun k => g ⟨⟨y,k⟩,e⟩
  choose f hf using advance
  let seq := Nat.rec (motive := fun _ => Bad) ⟨w,h⟩ (fun _ a => f a)
  have step (k : ℕ) : ∃ p, gaps.exec (seq k).val p (seq (k+1)).val := hf (seq k)
  choose p e using step
  exact ⟨fun k => (seq k).val,fun k => (p k).1,fun k => (p k).2,rfl,
    fun k => (e k).1,fun k => (e k).2⟩

theorem gaps_criterion : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i b, x 0 = [1,n+3] ∧ Trace x i b ∧
      ∀ k, ¬ Chain (x (k+1)).dropLast (b k) := by
  refine ⟨fun wf ⟨n,x,i,b,z,t,_⟩ => no_trace.mp wf ⟨n,x,i,b,z,t⟩,fun h => ?_⟩
  apply gaps_global.mpr
  intro n
  by_contra bad
  obtain ⟨x,i,b,z,t,gate⟩ := gaps_trace bad
  exact h ⟨n,x,i,b,z,t,gate⟩

end Googology.Y.One.Spine
