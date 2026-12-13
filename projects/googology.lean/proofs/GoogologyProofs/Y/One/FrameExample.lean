import GoogologyProofs.Y.One.FrameLoop

noncomputable section
namespace Googology.Y.One.Level
open Spine Ordinal
open Prime (zeroIndex)

def A := epsilon (zeroIndex+1)
def B := epsilon (zeroIndex+ω)

theorem caller_height : ∃ a : Acc Suffix.machine.Step [5,4], a.rank = A :=
  ⟨five_four,(fives_height 0 1 five_four).trans (by rw [Nat.cast_one];rfl)⟩

theorem before_copy : ∃ a : Acc Suffix.machine.Step [5,4,5], a.rank = B :=
  (from_five [true]).base

theorem after_copy : ∃ a : Acc Suffix.machine.Step [5,4,3,6,5], a.rank = A + A := by
  have p : Above 1 [5,4] := by simp [Above]
  have s : Above 2 [6,5] := by simp [Above]
  have b := all_fours 1 1
  have c : Acc (vm 2).Step [6,5] := restore s b
  have eq : c.rank = A := by simpa [A] using fives_height 1 1 c
  obtain ⟨a,f⟩ := price s c [5,4] p caller_height.choose
  have x : (show Acc (vm 1).Step [5,4] from caller_height.choose).rank = A :=
    caller_height.choose_spec
  exact ⟨a,f.trans (by rw [x,eq,A,omega0_opow_epsilon])⟩

theorem after_pop : ∃ a : Acc Suffix.machine.Step [5,4,3], a.rank = A + 1 := by
  obtain ⟨a,f⟩ := returned (n := 1) (p := [5,4]) caller_height.choose
  have x : (show Acc (vm 1).Step [5,4] from caller_height.choose).rank = A :=
    caller_height.choose_spec
  exact ⟨a,f.trans (by rw [x,Order.succ_eq_add_one])⟩

/-- This is an actual interval of the two-call problem. Equal argument
rows can correspond to two different known ordinal ranks. -/
theorem example_path :
    Suffix.machine.Steps [5,4,5] [5,5] ∧
    Suffix.machine.Steps [5,4,3,6,5] [5,4,5] ∧
    Suffix.machine.Steps [5,4,3] [5,4,3,6,5] ∧
    Address.args [5,4,5] = Address.args [5,4,3] ∧
    A + 1 < A + A ∧ A + A < B := by
  have r : Suffix.machine.Steps [5,4,5] [5,5] := Address.reachable (le_refl 1)
  have t : (vm 1).Step [5,4,4] [5,4,5] := ⟨1,repeat_step 0 [5] 1⟩
  have u : (vm 1).Step [5,4,3,6,5] [5,4,4] :=
    ⟨1,launch (n := 0) (s := [5,4]) (by simp [Above]) 1⟩
  have v : Suffix.machine.Steps [5,4,3,6,5] [5,4,5] := .tail (.single u) t
  have q : Suffix.machine.Steps [5,4,3] [5,4,3,6,5] :=
    .tail (.single (Suffix.discard (s := [5,4,3]) (a := 6) (by simp [Tail])))
      (Suffix.discard (s := [5,4,3,6]) (a := 5) (by simp [Tail]))
  have e : Address.args [5,4,5] = Address.args [5,4,3] :=
    (Address.same (le_refl 1)).trans (Address.same (Nat.zero_le 1)).symm
  refine ⟨r,v,q,e,?_,?_⟩
  · rw [← after_pop.choose_spec,← after_copy.choose_spec]
    exact rank_lt (n := 1) after_pop.choose after_copy.choose q
  · rw [← after_copy.choose_spec,← before_copy.choose_spec]
    exact rank_lt (n := 1) after_copy.choose before_copy.choose v

end Googology.Y.One.Level
end
