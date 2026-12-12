import GoogologyProofs.Y.One.Powers
import GoogologyProofs.BM4.Absorption

noncomputable section
namespace Googology.Y.One.Triangle
open Ordinal BM4

/-- The index consists of n+1 units. -/
def units (n : ℕ) : Term :=
  ⟨geometric 1 n,.next (One.seed 0).property ⟨n,by decide,seed_instruction 0 n⟩⟩

theorem units_word (n : ℕ) : (units n).val = List.replicate (n+1) 1 := by
  change geometric 1 n = _
  apply List.ext_getElem
  · simp [geometric]
  intro i hi hj
  simp [geometric]

theorem units_succ (n : ℕ) : successor (units n) = units (n+1) := by
  apply Subtype.ext
  change (units n).val ++ [1] = (units (n+1)).val
  rw [units_word,units_word]
  conv => rhs;rw [List.replicate_succ']

theorem raised_units (n : ℕ) : raise (units n) = powerTerm n := by
  apply Subtype.ext
  change encode (geometric 1 n) = Lift.branch n
  rw [geometric_succ 0]
  have e : Lift.double = fun i => 2^i := funext Lift.double_eq
  simp [geometric,Lift.branch,e]

theorem units_acc (n) : Acc program.Step (raise (units n)) := by
  rw [raised_units]
  exact First.power_acc _

theorem units_terminate (n) : (localVM (units n)).Terminates :=
  local_of_acc (by rw [units_succ];exact units_acc _)

theorem units_before (h : ℕ) : before (units_acc (h+1)) = rowType h := by
  have eq : ∀ (x : Term) (a : Acc program.Step x), x = powerTerm (h+1) →
      before a = rowType h := by
    rintro _ _ rfl
    exact First.power_type h
  exact eq _ _ (raised_units _)

theorem units_width (h : ℕ) : width (units_terminate (h+1)) = rowType (h+1) := by
  have acc : Acc program.Step (raise (successor (units (h+1)))) := by
    rw [units_succ];exact units_acc _
  have up : before acc = rowType (h+1) := by
    have eq : ∀ (x : Term) (a : Acc program.Step x), x = raise (units (h+2)) →
        before a = rowType (h+1) := by
      rintro _ _ rfl
      exact units_before (h+1)
    exact eq _ _ (congrArg raise (units_succ _))
  have sum := successor_width acc
  rw [up] at sum
  change rowType (h+1) = before (units_acc (h+1)) + width (units_terminate (h+1)) at sum
  rw [units_before] at sum
  exact add_left_cancel (sum.symm.trans (Cuts.successive h).symm)

theorem units_limit :
    (⨆ h, width (units_terminate (h+1))) = type Zero.Native.Earlier := by
  simp only [units_width,Zero.Native.orderType]
  apply le_antisymm
  · exact Ordinal.iSup_le fun i => Ordinal.le_iSup rowType (i+1)
  · exact Ordinal.iSup_le fun i => (rowType_strict (Nat.lt_succ_self i)).le.trans
      (Ordinal.le_iSup (fun h => rowType (h+1)) i)

end Googology.Y.One.Triangle
