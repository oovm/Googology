import GoogologyProofs.Y.One.ShiftRank

noncomputable section
namespace Googology.Y.One.ShiftRows
open Prime Period Ordinal BM4.MarkedDomain

variable {p z : Prime.State} (a : Acc program.Step p.val) (e : z.val.val = head p ++ [2,4])
include a e

theorem bound {x : Good} (c : Chart x.val) (g : Standard (push (head p) (Zero.word x.val)))
    (l : push (head p) (Zero.word x.val) < z.val.val) : value x < ε₀ := by
  let y : Prime.State := ⟨⟨_,g⟩,single p x.val⟩
  have b := accessible a (z := y) (x := x) c rfl
  have h := index_lt b (boundary_acc (p := p) a e) l
  rw [rank a (z := y) (x := x) c rfl,boundary_index a e] at h
  exact (add_lt_add_iff_left _).mp h

/-- An apparently legal shift of the first three powers cannot occur
inside this strip. The obstruction persists under arbitrary extension. -/
theorem excluded (v : List ℕ) : ¬ Standard (head p ++ [2,3,5] ++ v) := by
  intro g
  have small := prefix_standard g (List.prefix_append (head p ++ [2,3,5]) v)
  have eq : push (head p) (Zero.word (taper 2)) = head p ++ [2,3,5] := by
    rw [taper_word];rfl
  have t := bound a e (x := First.ramp 2) (taper_chart 2) (by rw [← eq] at small;exact small)
    (by
      change push (head p) (Zero.word (taper 2)) < _
      rw [eq,e]
      exact List.Lex.append_left _ (show [2,3,5] < [2,4] by decide) _)
  have big := First.lower 1
  rw [BM4.OneRow.rowType_one,First.power_height] at big
  exact t.not_ge big

theorem no_taper (n : ℕ) : ¬ Standard (push (head p) (Zero.word (taper (n+2)))) := by
  rw [taper_word]
  have pre : Lift.branch 2 <+: Lift.branch (n+2) := by
    induction n with
    | zero => exact List.prefix_rfl
    | succ n ih =>
      apply ih.trans
      unfold Lift.branch
      rw [show n+1+2+1 = (n+2+1)+1 by omega,List.range_succ (n := n+2+1),List.map_append]
      exact List.prefix_append _ _
  obtain ⟨w,h⟩ := pre
  unfold push
  rw [← h,List.map_append,← List.append_assoc]
  exact excluded a e _

omit a e in
theorem first_excluded (v : List ℕ) : ¬ Standard ([1,3,2,3,5] ++ v) :=
  excluded (p := Prime.seed 1) (z := Period.top) three_accessible rfl v

end Googology.Y.One.ShiftRows
