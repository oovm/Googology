import Googology.VM.Calls

/-! Two-register nested recursion. The outer call may receive *any* result
from the inner call. Neither proof nor evaluation has a cutoff. -/
namespace Googology.Growth.Nested

inductive Call : Nat × Nat → Unit → Nat × Nat → Prop where
  | inner (m n : Nat) : Call (m + 1, n + 1) () (m + 1, n)
  | outer (m n result : Nat) : Call (m + 1, n) () (m, result)

def machine : VM (Nat × Nat) Unit := ⟨Call⟩

theorem terminates : machine.Terminates := by
  apply machine.terminates_of_rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf id
  intro s i t h
  cases h with
  | inner m n => exact Prod.Lex.right _ (Nat.lt_succ_self n)
  | outer m n r => exact Prod.Lex.left _ _ (Nat.lt_succ_self m)

def ackBody : machine.Body Nat
  | (0, n), _ => n + 1
  | (m + 1, 0), rec => rec (m, 1) ⟨(), .outer m 0 1⟩
  | (m + 1, n + 1), rec =>
    let r := rec (m + 1, n) ⟨(), .inner m n⟩
    rec (m, r) ⟨(), .outer m (n + 1) r⟩

noncomputable def ack (m n : Nat) := machine.evaluate terminates ackBody (m, n)

theorem ack_zero (n : Nat) : ack 0 n = n + 1 := by
  unfold ack
  rw [VM.evaluate_eq]
  rfl

theorem ack_succ_zero (m : Nat) : ack (m + 1) 0 = ack m 1 := by
  unfold ack
  rw [VM.evaluate_eq]
  rfl

theorem ack_succ_succ (m n : Nat) : ack (m + 1) (n + 1) = ack m (ack (m + 1) n) := by
  unfold ack
  rw [VM.evaluate_eq]
  rfl

/-- Zero arrows mean multiplication; one arrow means exponentiation. -/
def arrowBody (a : Nat) : machine.Body Nat
  | (0, n), _ => a * n
  | (_ + 1, 0), _ => 1
  | (m + 1, n + 1), rec =>
    let r := rec (m + 1, n) ⟨(), .inner m n⟩
    rec (m, r) ⟨(), .outer m (n + 1) r⟩

noncomputable def arrows (a m n : Nat) :=
  machine.evaluate terminates (arrowBody a) (m, n)

theorem arrows_zero (a n : Nat) : arrows a 0 n = a * n := by
  unfold arrows
  rw [VM.evaluate_eq]
  rfl

theorem arrows_succ_zero (a m : Nat) : arrows a (m + 1) 0 = 1 := by
  unfold arrows
  rw [VM.evaluate_eq]
  rfl

theorem arrows_succ_succ (a m n : Nat) :
    arrows a (m + 1) (n + 1) = arrows a m (arrows a (m + 1) n) := by
  unfold arrows
  rw [VM.evaluate_eq]
  rfl

theorem one_arrow (a n : Nat) : arrows a 1 n = a ^ n := by
  induction n with
  | zero => exact arrows_succ_zero a 0
  | succ n ih =>
    rw [arrows_succ_succ, arrows_zero, ih, Nat.pow_succ, Nat.mul_comm]

end Googology.Growth.Nested
