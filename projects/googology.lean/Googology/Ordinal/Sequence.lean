import Googology.VM.Expansion

/-! A domain obstruction for sequence machines. Even a leading one and
positive entries cannot justify using lexicographic order as a global rank. -/
namespace Googology.Sequence

def Legal (xs : List Nat) := (∀ n ∈ xs, 0 < n) ∧ (xs = [] ∨ xs.head? = some 1)
abbrev Word := {xs // Legal xs}

private def chain : Nat → List Nat
  | 0 => [1, 2]
  | k + 1 => 1 :: chain k

private theorem legal (k : Nat) : Legal (chain k) := by
  induction k with
  | zero => simp [Legal, chain]
  | succ k ih =>
    refine ⟨?_, Or.inr rfl⟩
    intro n hn
    rcases List.mem_cons.mp hn with h | h
    · exact h ▸ Nat.zero_lt_one
    · exact ih.1 n h

private theorem down (k : Nat) : List.Lex (· < ·) (chain (k + 1)) (chain k) := by
  induction k with
  | zero => exact .cons (.rel (by decide))
  | succ k ih => exact .cons ih

theorem legal_lex_not_wellFounded :
    ¬ WellFounded (fun a b : Word => List.Lex (· < ·) a.val b.val) := by
  let M : VM Word Unit := ⟨fun s _ t => List.Lex (· < ·) t.val s.val⟩
  intro h
  have wf : M.Terminates := Subrelation.wf (fun ⟨_, step⟩ => step) h
  exact M.no_infinite_run wf (fun k => ⟨chain k, legal k⟩) (fun k => ⟨(), down k⟩)

end Googology.Sequence
