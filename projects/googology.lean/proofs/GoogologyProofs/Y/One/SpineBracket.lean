import GoogologyProofs.Y.One.SpineCut

namespace Googology.Y.One.Spine

variable {x : ℕ → Word} {i r : ℕ → ℕ} {w p v : Word} {a k : ℕ}

/-- A word between adjacent final digits must extend the lower endpoint. -/
theorem between_digits (l : p ++ [a] < v) (h : v < p ++ [a+1]) :
    (p ++ [a]).length < v.length := by
  induction p generalizing v with
  | nil =>
    cases v with
    | nil => cases l
    | cons b v =>
      cases l with
      | rel e =>
        cases h with
        | rel f => omega
        | cons f => cases f
      | cons e =>
        cases v with
        | nil => cases e
        | cons => simp
  | cons x p ih =>
    cases v with
    | nil => cases l
    | cons b v =>
      cases l with
      | rel e =>
        cases h with
        | rel f => omega
        | cons => exact (lt_irrefl _ e).elim
      | cons e =>
        cases h with
        | rel f => exact (lt_irrefl _ f).elim
        | cons f => exact Nat.succ_lt_succ (ih e f)

theorem Critical.tight (c : Critical w) (len : v.length ≤ w.length) (lt : v < w) :
    v ≤ read w 1 := by
  cases w using List.reverseRecOn with
  | nil => exact (c.single.1 rfl).elim
  | append_singleton p b =>
    have t := c.tip_large
    rw [tip_end] at t
    cases b with
    | zero => omega
    | succ b =>
      rw [one c.std (by omega)]
      exact le_of_not_gt fun h => (between_digits h lt).not_ge (by simpa using len)

theorem Critical.shorter (c : Critical w) (g : Standard v) (len : v.length ≤ w.length) :
    Ready v ↔ v < w :=
  ⟨fun r => lt_of_not_ge fun le => c.fails (ready_le r c.std le),
   fun lt => ready_le c.below g (c.tight len lt)⟩

theorem Cut.bracket (c : Cut x i r) (g : Standard v) (len : v.length ≤ (x k).length) :
    (Ready v ↔ v < x k) ∧ (Ready v ↔ v ≤ read (x k) 1) := by
  refine ⟨(c.critical k).shorter g len,?_,fun le => ready_le (c.critical k).below g le⟩
  intro ready
  exact (c.critical k).tight len (((c.critical k).shorter g len).mp ready)

theorem Cut.classify (c : Cut x i r) (g : Standard v) :
    Ready v ↔ v < x v.length := by
  obtain ⟨n,z⟩ := c.seed
  exact (c.bracket g ((c.trace.grows z).id_le v.length)).1

theorem Cut.cofinal (c : Cut x i r) (g : Standard v) :
    Ready v ↔ ∃ k, v ≤ read (x k) 1 := by
  obtain ⟨n,z⟩ := c.seed
  exact ⟨fun h => ⟨_,(c.bracket g ((c.trace.grows z).id_le v.length)).2.mp h⟩,
    fun ⟨k,l⟩ => ready_le (c.critical k).below g l⟩

theorem Cut.coinitial (c : Cut x i r) (g : Standard v) :
    ¬Ready v ↔ ∃ k, x k ≤ v :=
  ⟨fun h => ⟨_,le_of_not_gt fun lt => h ((c.classify g).mpr lt)⟩,
   fun ⟨k,l⟩ h => (c.critical k).fails (ready_le h (c.critical k).std l)⟩

end Googology.Y.One.Spine
