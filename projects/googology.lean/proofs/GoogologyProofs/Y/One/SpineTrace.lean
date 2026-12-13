import GoogologyProofs.Y.One.SpineLimit

namespace Googology.Y.One.Spine

theorem seed_prefix (k n : ℕ) : read [1,k+3] n = geometric (k+2) n := by
  have h : instruction [1,k+3] n = some (geometric (k+2) n) := seed_instruction (k+1) n
  rw [read,h,Option.getD_some,List.take_of_length_le]
  simp [geometric]

theorem seed_digit (k n : ℕ) : digit [1,k+3] n = (k+2)^(n+1) := by
  rw [digit,seed_prefix]
  simp [geometric,Nat.add_comm 1 n]

theorem seed_children (k : ℕ) (v : Word) :
    machine.Step v [1,k+3] ↔
      ∃ n b : ℕ, 0 < n ∧ 2 < b ∧ b ≤ (k+2)^(n+1) ∧ v = geometric (k+2) n ++ [b] := by
  simp only [VM.Step,machine,Prod.exists,seed_digit,seed_prefix]

/-- A trace is checked directly on finite lists by the original
instruction. Neither the standard domain nor a ranking occurs here. -/
def Trace (x : ℕ → Word) (i b : ℕ → ℕ) : Prop :=
  ∀ k, 0 < i k ∧ 2 < b k ∧ b k ≤ digit (x k) (i k) ∧
    x (k+1) = read (x k) (i k) ++ [b k]

theorem Trace.step {x i b} (t : Trace x i b) (k) : machine.Step (x (k+1)) (x k) :=
  ⟨(i k,b k),t k⟩

theorem trace_iff (w : Word) : ¬Acc machine.Step w ↔
    ∃ x i b, x 0 = w ∧ Trace x i b := by
  constructor
  · intro h
    let Bad := {v // ¬Acc machine.Step v}
    have advance (v : Bad) : ∃ u : Bad, machine.Step u.val v.val := by
      by_contra g
      apply v.property
      constructor
      intro y e
      exact Classical.byContradiction fun k => g ⟨⟨y,k⟩,e⟩
    choose f hf using advance
    let seq := Nat.rec (motive := fun _ => Bad) ⟨w,h⟩ (fun _ a => f a)
    have next (k : ℕ) : ∃ p, machine.exec (seq k).val p (seq (k+1)).val := hf (seq k)
    choose p e using next
    exact ⟨fun k => (seq k).val,fun k => (p k).1,fun k => (p k).2,rfl,e⟩
  · rintro ⟨x,i,b,rfl,t⟩ a
    suffices ∀ v, Acc machine.Step v → ∀ k, x k = v → False from this _ a 0 rfl
    intro v h
    induction h with
    | intro v _ ih =>
      rintro k rfl
      exact ih _ (t.step k) (k+1) rfl

theorem Trace.node {x i b n} (t : Trace x i b) (z : x 0 = [1,n+3]) (k) : Node (x k) := by
  induction k with
  | zero => rw [z];exact seed_node _
  | succ k ih => exact ih.child (t.step k)

theorem Trace.grows {x i b n} (t : Trace x i b) (z : x 0 = [1,n+3]) :
    StrictMono (fun k => (x k).length) :=
  strictMono_nat_of_lt_succ fun k => (t.node z k).longer (t.step k)

theorem Trace.prefix {x i b n} (t : Trace x i b) (z : x 0 = [1,n+3]) (k) :
    (x k).dropLast <+: (x (k+1)).dropLast := by
  have g := t.node z k
  rw [(t k).2.2.2,List.dropLast_concat,← zero g.std g.active]
  exact nested g.std g.active (Nat.zero_le _)

theorem no_trace : program.Terminates ↔
    ¬∃ n : ℕ, ∃ x i b, x 0 = [1,n+3] ∧ Trace x i b := by
  rw [global]
  exact ⟨fun h ⟨n,x,i,b,z,t⟩ => (trace_iff _).mpr ⟨x,i,b,z,t⟩ (h n),
    fun h n => Classical.byContradiction fun a => h ⟨n,(trace_iff _).mp a⟩⟩

theorem four : Acc program.Step (One.seed 2) ↔
    ∀ n b : ℕ, 0 < n → 2 < b → b ≤ 3^(n+1) →
      Acc machine.Step (geometric 3 n ++ [b]) := by
  rw [seed_equiv 1,and_iff_right three_accessible]
  constructor
  · intro a n b l g k
    exact a.inv ((seed_children 1 _).mpr ⟨n,b,l,g,k,rfl⟩)
  · intro h
    constructor
    intro v e
    obtain ⟨n,b,l,g,k,rfl⟩ := (seed_children 1 _).mp e
    exact h _ _ l g k

end Googology.Y.One.Spine
