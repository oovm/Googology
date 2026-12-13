import GoogologyProofs.Y.One.SpineUpper

namespace Googology.Y.One.Spine

variable {w v : Word} {x : ℕ → Word} {i b : ℕ → ℕ} {n : ℕ}

/-- At most one chosen 3 can survive this filter on a path. -/
def reduced : VM Word (ℕ × ℕ) where
  exec w i y := machine.exec w i y ∧ (i.2 = 3 → 2 ∉ y.dropLast)

theorem reduced_step (e : reduced.Step v w) : machine.Step v w := by
  obtain ⟨i,h,_⟩ := e
  exact ⟨i,h⟩

theorem reduced_of_acc (a : Acc machine.Step w) : Acc reduced.Step w := by
  induction a with
  | intro w _ ih =>
    constructor
    intro v e
    exact ih _ (reduced_step e)

theorem restore_reduced (g : Node w) (a : Acc reduced.Step w) (k : Ready (read w 1)) :
    Ready w := by
  induction a with
  | intro w _ ih =>
    refine restore_children g ?_ ?_ k
    · rintro v ⟨i,e,l⟩
      have move : machine.Step v w := ⟨i,e⟩
      exact ih v ⟨i,e,fun b => (l.ne' b).elim⟩ (g.child move)
    intro n l old std
    by_cases seen : 2 ∈ read w n
    · exact ready_three (g.single_read l) old seen std
    have h : machine.exec w (n,3) (read w n ++ [3]) :=
      ⟨l,(by decide : 2 < 3),maximal g.std g.active l std,rfl⟩
    have e : reduced.Step (read w n ++ [3]) w :=
      ⟨_,h,fun _ => by rw [List.dropLast_concat];exact seen⟩
    apply ih _ e (g.child (reduced_step e))
    rw [one std (by decide : 0 < 2)]
    exact ready_two (g.single_read l) old
      (contains g.std g.active (by decide) (le_trans (by decide : 2 ≤ 3) (maximal g.std g.active l std)))

theorem reduced_divide (g : Node w) :
    Ready w ↔ Ready (read w 1) ∧ Acc reduced.Step w :=
  ⟨fun a => ⟨((divide g).mp a).1,reduced_of_acc (of_ready g a)⟩,
    fun a => restore_reduced g a.2 a.1⟩

theorem reduced_global : program.Terminates ↔ ∀ n : ℕ, Acc reduced.Step [1,n+3] := by
  refine ⟨fun wf n => reduced_of_acc (global.mp wf n),fun a => seed_test.mpr ?_⟩
  intro n
  induction n with
  | zero => exact through_three (by change [1,2] ≤ [1,3];decide)
  | succ n ih =>
    apply (ready_iff (One.seed (n+1)).property).mp
    apply restore_reduced (seed_node n) (a n)
    rw [seed_read]
    exact ⟨(One.seed n).property,ih⟩

theorem reduced_four : Acc program.Step (One.seed 2) ↔ Acc reduced.Step [1,4] := by
  rw [← ready_iff (One.seed 2).property]
  change Ready [1,4] ↔ _
  rw [reduced_divide (seed_node 1),seed_read 1]
  exact and_iff_right ⟨(One.seed 1).property,three_accessible⟩

theorem reduced_trace (h : ¬Acc reduced.Step w) :
    ∃ x i b, x 0 = w ∧ Trace x i b ∧ (∀ k, b k = 3 → 2 ∉ (x (k+1)).dropLast) := by
  let Bad := {v // ¬Acc reduced.Step v}
  have advance (v : Bad) : ∃ u : Bad, reduced.Step u.val v.val := by
    by_contra g
    apply v.property
    constructor
    intro y e
    exact Classical.byContradiction fun k => g ⟨⟨y,k⟩,e⟩
  choose f hf using advance
  let seq := Nat.rec (motive := fun _ => Bad) ⟨w,h⟩ (fun _ a => f a)
  have step (k : ℕ) : ∃ p, reduced.exec (seq k).val p (seq (k+1)).val := hf (seq k)
  choose p e using step
  exact ⟨fun k => (seq k).val,fun k => (p k).1,fun k => (p k).2,rfl,
    fun k => (e k).1,fun k => (e k).2⟩

theorem Trace.once (t : Trace x i b) (z : x 0 = [1,n+3])
    (gate : ∀ k, b k = 3 → 2 ∉ (x (k+1)).dropLast)
    {k l : ℕ} (h : b k = 3) (u : b l = 3) : k = l := by
  have later (a c : ℕ) (le : a < c) (f : b a = 3) (g : b c = 3) : False := by
    have m := t.node z (a+1)
    have e := t.step (a+1)
    have eq := (t a).2.2.2
    rw [f] at eq
    rw [eq] at m e
    have v := m.leaves_two e
    exact gate c g ((t.keep z (show a+2 ≤ c+1 by omega)).mem v)
  exact le_antisymm (le_of_not_gt fun e => later l k e u h)
    (le_of_not_gt fun e => later k l e h u)

theorem Trace.eventually_upper (t : Trace x i b) (z : x 0 = [1,n+3])
    (gate : ∀ k, b k = 3 → 2 ∉ (x (k+1)).dropLast) :
    ∃ m, ∀ k ≥ m, 3 < b k := by
  by_cases hit : ∃ k, b k = 3
  · obtain ⟨l,h⟩ := hit
    refine ⟨l+1,fun k le => ?_⟩
    have u := (t k).2.1
    have v : b k ≠ 3 := fun f => (show l ≠ k by omega) (t.once z gate h f)
    omega
  · exact ⟨0,fun k _ => by have := (t k).2.1;have ne : b k ≠ 3 := fun f => hit ⟨k,f⟩;omega⟩

theorem upper_trace_criterion : program.Terminates ↔
    ¬ ∃ n : ℕ, ∃ x i b, x 0 = [1,n+3] ∧ Trace x i b ∧ ∃ m, ∀ k ≥ m, 3 < b k := by
  refine ⟨fun wf ⟨n,x,i,b,z,t,_⟩ => no_trace.mp wf ⟨n,x,i,b,z,t⟩,fun h => ?_⟩
  apply reduced_global.mpr
  intro n
  by_contra bad
  obtain ⟨x,i,b,z,t,gate⟩ := reduced_trace bad
  exact h ⟨n,x,i,b,z,t,t.eventually_upper z gate⟩

end Googology.Y.One.Spine
