import GoogologyProofs.Y.One.Repeat

noncomputable section
namespace Googology.Y.One.Repeat
open Ordinal Triangle

theorem standard (k : ℕ) : Standard [1,k+2,2] := by
  have top : Standard (geometric (k+2) 2) :=
    .next (One.seed (k+1)).property ⟨2,by simp [One.seed],seed_instruction (k+1) 2⟩
  have high : Standard [1,k+2,(k+2)^2] := by
    simpa [geometric,List.range_succ] using top
  have descend (m : ℕ) (h : Standard [1,k+2,m+2]) : Standard [1,k+2,2] := by
    induction m with
    | zero => exact h
    | succ m ih => exact ih (lower_last (w := [1,k+2]) (k := m+1) h)
  apply descend ((k+2)^2-2)
  rwa [Nat.sub_add_cancel (by exact le_trans (show 2 ≤ 2^2 by decide) (Nat.pow_le_pow_left (by omega) _) : 2 ≤ (k+2)^2)]

def boundary (k : ℕ) : Term := ⟨[1,k+2,2],standard k⟩
def copies (k d : ℕ) : Term := ⟨pairs (k+2) d,.next (standard k) ⟨d,by simp,instruction_eq k d⟩⟩
theorem branch (k d) : program.exec (boundary k) d (copies k d) :=
  ⟨by simp [boundary],instruction_eq k d⟩

variable {k : ℕ} (a : Acc program.Step (One.seed k))

theorem finite_acc (a : Acc program.Step (One.seed k)) (d) : Acc program.Step (copies k d) := by
  induction d with
  | zero => exact a
  | succ d ih => exact Offset.append_acc ih a rfl

theorem finite_rank (d) : before (finite_acc a d) = before a * (↑d + 1) := by
  induction d with
  | zero => simp; rfl
  | succ d ih =>
    have e : (copies k (d+1)).val = (copies k d).val ++ (One.seed k).val := rfl
    rw [Offset.append_rank (finite_acc a d) a e,ih,Nat.cast_succ,mul_add_one (before a) (↑d + 1)]

theorem accessible (a : Acc program.Step (One.seed k)) : Acc program.Step (boundary k) := by
  constructor
  rintro y ⟨d,e⟩
  rw [Offset.unique e (branch k d)]
  exact finite_acc a d

theorem accessible_iff (k) : Acc program.Step (boundary k) ↔ Acc program.Step (One.seed k) :=
  ⟨fun h => h.inv ⟨0,branch k 0⟩,accessible⟩

theorem exact_rank : before (accessible a) = before a * ω := by
  have l (d) : before (finite_acc a d) < before (accessible a) :=
    Offset.rank_lt _ _ (sound ⟨d,branch k d⟩)
  have rise (d) : before (finite_acc a d) < before (finite_acc a (d+1)) := by
    apply Offset.rank_lt
    change (copies k d).val < (copies k d).val ++ [1,k+2]
    have b : (copies k d).val ++ [] < (copies k d).val ++ [1,k+2] := by
      apply List.Lex.append_left
      exact .nil
    simpa using b
  rw [← iSup_natCast,Ordinal.mul_iSup]
  apply le_antisymm
  · apply (Offset.rank_le _ _).mpr
    rintro y ⟨d,e⟩
    obtain rfl := Offset.unique e (branch k d)
    apply (rise d).trans_le
    rw [finite_rank,← Nat.cast_succ]
    exact Ordinal.le_iSup (fun n : ℕ => before a * ↑n) (d+2)
  · apply Ordinal.iSup_le
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.cast_succ,← finite_rank a]
      exact (l n).le

theorem three : before (accessible three_accessible) = type Zero.Native.Earlier * ω := by
  rw [exact_rank three_accessible]
  exact congrArg (· * ω) First.initial_type

theorem through {x : Term} (h : x.val ≤ [1,3,2]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) (accessible three_accessible)
  · rw [show x = boundary 1 from Subtype.ext e]
    exact accessible three_accessible

end Googology.Y.One.Repeat
