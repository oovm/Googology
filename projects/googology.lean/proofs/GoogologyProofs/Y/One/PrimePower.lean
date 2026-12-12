import GoogologyProofs.Y.One.BasePower

noncomputable section
namespace Googology.Y.One.Prime
open Triangle Ordinal

variable {x : State} {n : ℕ}

theorem successor_case (a : Acc program.Step x.val) (len : x.val.val.length = n+1)
    (pos : 0 < n) (h : (initial x.val.val).value n = 2)
    (ih : ∀ y, ∀ e : machine.Step y x, before (a.inv e) = ω ^ index y (a.inv e)) :
    before a = ω ^ index x a := by
  let v : State := ⟨⟨_,prefix_standard x.val.property (List.dropLast_prefix _)⟩,
    single_drop x.property len pos⟩
  have e : machine.Step v x := drop_step x.val x.property.1
  have b := a.inv (show program.Step v.val x.val from e)
  have eq (d) : instruction x.val.val d = some (copies v.val.val d) :=
    two (legal x.val.property) x.property len h d
  have ix : index x a = Order.succ (index v b) := by
    refine le_antisymm ((index_le a _).mpr ?_) (Order.succ_le_iff.mpr (index_lt b a (sound e)))
    rintro y ⟨d,f⟩
    have l := cap (x := y) (u := v.val) (d := d) y.val
      (Option.some.inj (f.2.symm.trans (eq d))) v.property le_rfl
    apply Order.lt_succ_iff.mpr
    rcases l.lt_or_eq with lt | id
    · exact (index_lt _ b lt).le
    · obtain rfl : y = v := Subtype.ext (Subtype.ext id)
      exact le_rfl
  rw [ix,Order.succ_eq_add_one,opow_add_one,← ih v e,← iSup_natCast,Ordinal.mul_iSup]
  let f (d) : Term := ⟨_,.next x.val.property ⟨d,x.property.1,eq d⟩⟩
  have edge (d) : program.Step (f d) x.val := ⟨d,x.property.1,eq d⟩
  have rank (d) : before (a.inv (edge d)) = before b * (↑d + 1) :=
    copies_rank b _ d rfl
  apply le_antisymm
  · apply (Offset.rank_le a _).mpr
    rintro y ⟨d,u⟩
    have id : y = f d := Subtype.ext (Option.some.inj (u.2.symm.trans (eq d)))
    subst y
    have rise : WordLt (f d) (f (d+1)) := by
      change copies v.val.val d < copies v.val.val (d+1)
      rw [copies_succ]
      have ne := v.property.1
      have g : [] < v.val.val := by
        generalize v.val.val = w at ne ⊢
        cases w with
        | nil => contradiction
        | cons a w => exact List.Lex.nil
      have t : copies v.val.val d ++ [] < copies v.val.val d ++ v.val.val := by
        apply List.Lex.append_left
        exact g
      simpa using t
    apply (Offset.rank_lt _ (a.inv (edge (d+1))) rise).trans_le
    rw [rank,← Nat.cast_succ]
    exact Ordinal.le_iSup (fun i : ℕ => before b * ↑i) (d+2)
  · apply Ordinal.iSup_le
    intro i
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.cast_succ,← rank]
      exact (Offset.rank_lt _ a (sound (edge i))).le

/-- The exponent is measured inside the single-block machine. No global
termination hypothesis is needed to evaluate a particular accessible word. -/
theorem power (x : State) (a : Acc program.Step x.val) :
    before a = ω ^ index x a := by
  have wf := (acc_iff x).mpr a
  induction wf with
  | intro w _ ih =>
    let n := w.val.val.length-1
    have len : w.val.val.length = n+1 := by
      have := List.length_pos_iff.mpr w.property.1
      omega
    by_cases z : n = 0
    · exact leaf a (by omega)
    have pos : 0 < n := by omega
    have big := w.property.2 n pos (by omega)
    have lower : ∀ y, ∀ e : machine.Step y w, before (a.inv e) = ω ^ index y (a.inv e) :=
      fun y e => ih y e (a.inv e)
    by_cases h : (initial w.val.val).value n = 2
    · exact successor_case a len pos h lower
    · exact limit_case a len (by omega) lower

end Googology.Y.One.Prime
