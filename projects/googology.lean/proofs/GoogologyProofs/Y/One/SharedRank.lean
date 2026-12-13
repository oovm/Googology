import GoogologyProofs.Y.One.SharedReturn

noncomputable section
namespace Googology.Y.One.SharedRoot
open Spine Triangle Ordinal
open Graft (word)
open Suffix (weight)

variable {w : ℕ}

theorem length (w) : (word (block (w+1))).length = w+1+1 := by
  simp [word,block,threes]

theorem big (w) : 2 < (initial (word (block (w+1)))).value (w+1) := by
  simp [word,block,threes,initial]

theorem cost (a : Acc program.Step (block (w+1)).val)
    (p : Acc program.Step (block w).val) (b : Acc Suffix.machine.Step (fives (w+1))) :
    before a = before p * weight b.rank := by
  let f (d) := (b.inv (show Suffix.machine.Step (part w d) _ from ⟨d,part_exec w d⟩)).rank
  have price (d) : before (a.inv (show program.Step (child w d).val _ from ⟨_,positive w d⟩)) =
      before p * weight (f d) :=
    (Suffix.factor (part_tail w d) (b.inv ⟨d,part_exec w d⟩) (z := child w d) (p := block w) p rfl).choose_spec
  have rise (d) : WordLt (child w d).val (child w (d+1)).val :=
    Prime.branching (length w) (big w) (positive w d) (positive w (d+1))
  have inc (d) : f d < f (d+1) := by
    have lt := Offset.rank_lt (a.inv ⟨_,positive w d⟩) (a.inv ⟨_,positive w (d+1)⟩) (rise d)
    rw [price,price] at lt
    exact lt_of_not_ge fun le => lt.not_ge (mul_le_mul_right (Suffix.monotone le) _)
  have sup : b.rank = ⨆ d, f d := by
    apply le_antisymm
    · rw [Acc.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨t,d,e⟩
      obtain rfl := unique (high _) e (part_exec w d)
      exact (Order.succ_le_iff.mpr (inc d)).trans (Ordinal.le_iSup f (d+1))
    · exact Ordinal.iSup_le fun d => (b.rank_lt_of_rel ⟨d,part_exec w d⟩).le
  rw [sup,Suffix.sup,Ordinal.mul_iSup]
  have cap (d) : before (a.inv (show program.Step (child w d).val _ from ⟨_,positive w d⟩)) ≤
      ⨆ i, before p * weight (f i) :=
    (price d).le.trans (Ordinal.le_iSup (fun i => before p * weight (f i)) d)
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,e⟩
    cases d with
    | zero =>
      obtain rfl := Offset.unique e (zero w)
      exact (Offset.rank_lt p (a.inv ⟨_,positive w 0⟩) (Prime.branching (length w) (big w) (zero w) (positive w 0))).trans_le (cap 0)
    | succ d =>
      obtain rfl := Offset.unique e (positive w d)
      exact (Offset.rank_lt (a.inv ⟨_,positive w d⟩) (a.inv ⟨_,positive w (d+1)⟩) (rise d)).trans_le (cap (d+1))
  · apply Ordinal.iSup_le
    intro d
    rw [← price d]
    exact (Offset.rank_lt _ a (One.sound ⟨_,positive w d⟩)).le

theorem absorb {α β : Ordinal.{0}} (l : α < β) : weight α * weight β = weight β := by
  unfold weight
  rw [← opow_add,add_omega0_opow ((isNormal_opow one_lt_omega0).strictMono l)]

theorem exact (a : Acc program.Step (block (w+1)).val)
    (b : Acc Suffix.machine.Step (fives (w+1))) : before a = weight b.rank := by
  induction w with
  | zero =>
    change before (show Acc program.Step (One.seed 1) from a) =
      weight (show Acc Suffix.machine.Step [5] from b).rank
    rw [show before three_accessible = Double.H from One.First.initial_type,
      Grid.five_height,weight,show ω ^ Double.H = Double.H from Prime.zero_fixed,
      show ω ^ Double.H = Double.H from Prime.zero_fixed]
  | succ w ih =>
    let p := a.inv (show program.Step (block (w+1)).val _ from ⟨_,zero _⟩)
    rw [cost a p b,ih p (b.inv (pop _)),absorb (b.rank_lt_of_rel (pop _))]

theorem exact_resume (a : Acc program.Step top.val) (b : Acc Suffix.machine.Step [5,6]) :
    before a = weight b.rank := by
  let f (d) := (b.inv (show Suffix.machine.Step (fives (d+1)) _ from ⟨_,target d⟩)).rank
  have sup : b.rank = ⨆ d, f d := by
    apply le_antisymm
    · rw [Acc.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨t,d,e⟩
      obtain rfl := unique (by decide) e (target d)
      have lt : f d < f (d+1) := (b.inv ⟨_,target (d+1)⟩).rank_lt_of_rel (pop _)
      exact (Order.succ_le_iff.mpr lt).trans (Ordinal.le_iSup f (d+1))
    · exact Ordinal.iSup_le fun d => (b.rank_lt_of_rel ⟨_,target d⟩).le
  rw [sup,Suffix.sup]
  exact (Double.evaluate (z := top) (n := 2) rfl (by decide) (fun d => weight (f d))
    (fun d => ⟨block (d+1),call d,a.inv ⟨_,call d⟩,exact _ (b.inv ⟨_,target d⟩)⟩)).choose_spec

theorem second (b : Acc Suffix.machine.Step [5,5]) : before Stack.seven_acc < b.rank := by
  have e : Suffix.machine.Step [5,4,9] [5,5] := by
    refine ⟨1,.inr ⟨by decide,?_⟩⟩
    exact five 1 1
  exact (Grid.second_bound (b.inv e)).trans (b.rank_lt_of_rel e)

/-- Any fixed number of independent calls to the one-cell program
underestimates the first pair of waiting siblings. -/
theorem not_additive (b : Acc Suffix.machine.Step [5,5]) (n : ℕ) :
    Grid.five_ready.rank * ↑n < b.rank := by
  have h : Double.H < before Stack.seven_acc := by
    rw [← show before three_accessible = Double.H from One.First.initial_type]
    exact Offset.rank_lt _ _ (by change [1,3] < [1,3,2,5,4,8,9,7];decide)
  have fp := omega0_opow_epsilon (before Stack.seven_acc)
  rw [Stack.seven_fixed] at fp
  rw [Grid.five_height]
  have u := mul_lt_omega0_opow (Double.positive.trans h) (h.trans_eq fp.symm) (natCast_lt_omega0 n)
  exact (u.trans_eq fp).trans (second b)

theorem certificate {L : Type} {lt : L → L → Prop} (D : Suffix.machine.Descent lt)
    {x : L} (a : Acc lt x) (h : D.holds [5,5] x) (n : ℕ) :
    Grid.five_ready.rank * ↑n < a.rank :=
  (not_additive (D.accessible a h) n).trans_le (D.rank_le a h)

end Googology.Y.One.SharedRoot
end
