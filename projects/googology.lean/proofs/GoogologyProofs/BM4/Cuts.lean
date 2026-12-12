import GoogologyProofs.BM4.Digits
import GoogologyProofs.BM4.OneRow

noncomputable section
namespace Googology.BM4
open Ordinal
namespace Cuts

def boundary (h i : ℕ) := rank (diagonal h i)

theorem increasing (h : ℕ) : StrictMono (boundary h) := by
  intro i j lt
  have p : Reach (diagonal h i).val (diagonal h j).val := branches _ lt.le
  rcases lift_reach (t := diagonal h j) p (diagonal h i) rfl with e | e
  · have len := congrArg (fun x : State => x.val.length) e
    change (diagonal h i).val.length = (diagonal h j).val.length at len
    rw [(diagonal_shape h i).1,(diagonal_shape h j).1] at len
    omega
  · exact rank_lt.mpr e

theorem upper (h i : ℕ) : boundary h i < rowType h := by
  rw [rowType_rank,boundary,rank_lt]
  exact .single ⟨i,by simp [seedAt,seed],rfl⟩

theorem lower (h : ℕ) : boundary (h+1) 1 = rowType h := by
  rw [rowType_rank,boundary]
  have e : diagonal (h+1) 1 = seedAt (h+1) := by
    apply Subtype.ext
    change [blank, splice (h+1) blank ⟨h+2,fun _ => 0⟩] = seed (h+1)
    simp [seed,splice,blank]
  rw [e]

theorem limit (h : ℕ) : (⨆ i, boundary h i) = rowType h := by
  apply le_antisymm (Ordinal.iSup_le fun i => (upper h i).le)
  rw [rowType_diagonal]
  exact Ordinal.iSup_le fun i =>
    (Order.succ_le_iff.mpr (increasing h (Nat.lt_succ_self i))).trans
      (Ordinal.le_iSup (boundary h) (i+1))

def pivot : State :=
  next (next (diagonal 3 2) 1 (by apply List.length_pos_iff.mp; decide +kernel)) 1 (by apply List.length_pos_iff.mp; decide +kernel)
def point : State := next pivot 0 (by apply List.length_pos_iff.mp; decide +kernel)

theorem point_digits : matrix point.val 3 = [[0,0,0],[1,1,1],[2,2,0]] := by decide +kernel

theorem point_bounds : rowType 2 < rank point ∧ rank point < boundary 3 2 := by
  rw [rowType_rank,boundary,rank_lt,rank_lt]
  constructor
  · refine .single ⟨0, by apply List.length_pos_iff.mp; decide +kernel, ?_⟩
    change [blank,⟨3,fun _ => 0⟩] = [blank,splice 3 blank ⟨4,fun _ => 0⟩]
    simp [splice,blank]
  · have step (s : State) (i : ℕ) (live : s.val ≠ []) : vm.Step (next s i live) s :=
      ⟨i,live,rfl⟩
    exact .tail (.tail (.single (step _ _ _)) (step _ _ _)) (step _ _ _)

theorem strata :
    ε₀ < rowType 2 ∧ rowType 2 < rank point ∧ rank point < boundary 3 2 ∧
    boundary 3 2 < rowType 3 ∧ rowType 3 < rowType 4 ∧ rowType 4 < type vm.Steps := by
  rw [← OneRow.rowType_one]
  refine ⟨rowType_strict (by decide),point_bounds.1,point_bounds.2,upper _ _,
    rowType_strict (by decide),?_⟩
  rw [rowType_rank,rank_exact]
  exact typein_lt_type _ _

end Cuts
end Googology.BM4
