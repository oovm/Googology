import Googology.VM.Calls

/-!
A state lists a chain from right to left. Entries and results are positive
integers stored minus one. In particular a stored 0 triggers a shortening.
-/
namespace Googology.Growth.Conway

abbrev State := List Nat

inductive Call : State → Unit → State → Prop where
  | dropLast (p a : Nat) (xs : State) : Call (0 :: p :: a :: xs) () (p :: a :: xs)
  | dropPair (q a : Nat) (xs : State) : Call ((q + 1) :: 0 :: a :: xs) () (a :: xs)
  | inner (q p a : Nat) (xs : State) :
      Call ((q + 1) :: (p + 1) :: a :: xs) () ((q + 1) :: p :: a :: xs)
  | outer (q p a : Nat) (xs : State) (r : Nat) :
      Call ((q + 1) :: (p + 1) :: a :: xs) () (q :: r :: a :: xs)

def machine : VM State Unit := ⟨Call⟩

def rank (s : State) : Nat × Nat × Nat :=
  (s.length, s.headD 0, s.tail.headD 0)

theorem terminates : machine.Terminates := by
  apply machine.terminates_of_rank
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf rank
  intro s i t h
  cases h with
  | dropLast => exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  | dropPair => exact Prod.Lex.left _ _ (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  | inner => exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _))
  | outer => exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self _))

def body : machine.Body Nat
  | [], _ => 0
  | [a], _ => a
  | [b, a], _ => (a + 1) ^ (b + 1) - 1
  | 0 :: p :: a :: xs, rec => rec _ ⟨(), .dropLast p a xs⟩
  | (q + 1) :: 0 :: a :: xs, rec => rec _ ⟨(), .dropPair q a xs⟩
  | (q + 1) :: (p + 1) :: a :: xs, rec =>
    let r := rec _ ⟨(), .inner q p a xs⟩
    rec _ ⟨(), .outer q p a xs r⟩

noncomputable def value := machine.evaluate terminates body

/-- The inner chain's value is substituted, not copied as a subexpression. -/
theorem nest (q p a : Nat) (xs : State) :
    value ((q + 1) :: (p + 1) :: a :: xs) =
      value (q :: value ((q + 1) :: p :: a :: xs) :: a :: xs) := by
  unfold value
  rw [VM.evaluate_eq]
  rfl

end Googology.Growth.Conway
