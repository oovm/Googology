import Googology.Growth.Nested
import Googology.Growth.Conway
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! These are ordinal bounds on the specified call graphs, not
proof-theoretic ordinals of arithmetical theories or growth indices. -/

noncomputable section
namespace Googology.Growth
open Ordinal
open scoped Ordinal

abbrev PairLt := Prod.Lex (α := Nat) (β := Nat) (· < ·) (· < ·)
abbrev TripleLt := Prod.Lex (α := Nat) (· < ·) PairLt

theorem pair_type : type PairLt = ω * ω := by
  rw [type_prod_lex]
  exact congrArg₂ (· * ·) type_nat_lt type_nat_lt

theorem triple_type : type TripleLt = ω * ω * ω := by
  change type (Prod.Lex (α := Nat) (· < ·) PairLt) = _
  rw [type_prod_lex, pair_type]
  exact congrArg (fun b => ω * ω * b) type_nat_lt

namespace Nested

private theorem downFirst {i j : Nat} (h : i < j) (x y : Nat) :
    machine.Steps (i, x) (j, y) := by
  induction h generalizing y with
  | refl => exact .single ⟨(), .outer _ _ _⟩
  | step _ ih => exact .tail (ih 0) ⟨(), .outer _ _ _⟩

private theorem downSecond {x y : Nat} (h : x < y) (i : Nat) :
    machine.Steps (i+1, x) (i+1, y) := by
  induction h with
  | refl => exact .single ⟨(), .inner _ _⟩
  | step _ ih => exact .tail ih ⟨(), .inner _ _⟩

theorem decreases {a b} (h : machine.Step a b) : PairLt a b := by
  obtain ⟨i, c⟩ := h
  cases c with
  | inner => exact .right _ (Nat.lt_succ_self _)
  | outer => exact .left _ _ (Nat.lt_succ_self _)

/-- At level zero all calls are leaves. On positive levels the
arbitrary-result call relation realizes the entire lexicographic order. -/
def active (a : Nat × Nat) := (a.1 + 1, a.2)
def ActiveLt (a b : Nat × Nat) := machine.Steps (active a) (active b)

theorem active_eq : ActiveLt = PairLt := by
  funext a b
  apply propext
  constructor
  · intro h
    have aux : ∀ {s t}, machine.Steps s t → PairLt s t := by
      intro s t p
      induction p with
      | single u => exact decreases u
      | tail _ u ih => exact _root_.trans_of PairLt ih (decreases u)
    obtain ⟨i,x⟩ := a
    obtain ⟨j,y⟩ := b
    have l : PairLt (i+1,x) (j+1,y) := aux h
    cases l with
    | left _ _ u => exact .left _ _ (Nat.lt_of_succ_lt_succ u)
    | right _ u => exact .right _ u
  · intro h
    cases h with
    | left _ _ u => exact downFirst (Nat.succ_lt_succ u) _ _
    | right _ u => exact downSecond u _

instance : IsWellOrder (Nat × Nat) ActiveLt := by rw [active_eq]; infer_instance

theorem active_type : type ActiveLt = ω * ω := by
  have e := active_eq
  exact (show type ActiveLt = type PairLt from by congr 1).trans pair_type

end Nested

namespace Conway

theorem decreases {s t} (h : machine.Step t s) : TripleLt (rank t) (rank s) := by
  obtain ⟨i, c⟩ := h
  cases c with
  | dropLast => exact .left _ _ (Nat.lt_succ_self _)
  | dropPair => exact .left _ _ (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  | inner => exact .right _ (.right _ (Nat.lt_succ_self _))
  | outer => exact .right _ (.left _ _ (Nat.lt_succ_self _))

theorem ordinal_bound (s : State) : typein TripleLt (rank s) < ω * ω * ω :=
  (typein_lt_type TripleLt (rank s)).trans_eq triple_type

end Conway
end Googology.Growth
