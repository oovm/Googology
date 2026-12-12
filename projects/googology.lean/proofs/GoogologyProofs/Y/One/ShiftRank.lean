import GoogologyProofs.Y.One.ShiftBlock

noncomputable section
namespace Googology.Y.One.ShiftRows
open Prime Triangle Ordinal BM4.MarkedDomain

variable {p z : Prime.State} (a : Acc program.Step p.val)
include a

theorem accessible {x : Good} (c : Chart x.val) (e : z.val.val = Period.push (head p) (Zero.word x.val)) :
    Acc program.Step z.val := by
  induction x using wf.induction generalizing z with
  | h x ih =>
    by_cases ne : x.val = []
    · have same : z = p := Subtype.ext (Subtype.ext (by simpa [head,Period.push,ne,Zero.word] using e))
      rwa [same]
    apply Prime.to_full
    constructor
    intro y s
    obtain ⟨d,h⟩ := recover c ne e s
    have step : engine.Step ⟨_,(c.expand ne d).marked⟩ x := ⟨d,ne,rfl⟩
    exact (acc_iff _).mpr (ih _ step (c.expand ne d) h)

theorem rank {x : Good} (c : Chart x.val) (e : z.val.val = Period.push (head p) (Zero.word x.val))
    (b : Acc program.Step z.val) : index z b = index p a + value x := by
  induction x using wf.induction generalizing z with
  | h x ih =>
    by_cases ne : x.val = []
    · have same : z = p := Subtype.ext (Subtype.ext (by simpa [head,Period.push,ne,Zero.word] using e))
      have zero : value x = 0 := by
        rw [value,engine.rank_eq]
        exact le_bot_iff.mp (Ordinal.iSup_le fun t => (t.property.choose_spec.1 ne).elim)
      subst z
      rw [zero,add_zero]
    let child (d) : Good := ⟨_,(c.expand ne d).marked⟩
    have step (d) : engine.Step (child d) x := ⟨d,ne,rfl⟩
    have recur (d) (y : Prime.State) (s : machine.Step y z)
        (f : y.val.val = Period.push (head p) (Zero.word (BM4.expand x.val d))) :
        index y (b.inv s) = index p a + value (child d) :=
      ih _ (step d) (c.expand ne d) f (b.inv s)
    apply le_antisymm
    · apply (index_le b _).mpr
      intro y s
      obtain ⟨d,f⟩ := recover c ne e s
      rw [recur d y s f]
      exact (add_lt_add_iff_left _).mpr (engine.rank_lt wf (step d))
    · have lt (d) : index p a + value (child d) < index z b := by
        obtain ⟨y,s,f⟩ := transport c ne e d
        rw [← recur d y s f]
        exact index_lt _ _ (sound s)
      have le := (le_add_right (le_refl (index p a))).trans (lt 0).le
      suffices h : value x ≤ index z b - index p a from
        ((add_le_add_iff_left (index p a)).mpr h).trans_eq (Ordinal.add_sub_cancel_of_le le)
      rw [value,engine.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨y,d,_,eq⟩
      obtain rfl : y = child d := Subtype.ext eq
      apply Order.succ_le_iff.mpr
      apply (add_lt_add_iff_left (index p a)).mp
      rw [Ordinal.add_sub_cancel_of_le le]
      exact lt d

theorem full_rank {x : Good} (c : Chart x.val) (e : z.val.val = Period.push (head p) (Zero.word x.val)) :
    before (accessible a (x := x) c e) = before a * ω ^ value x := by
  rw [power z _,rank a (x := x) c e,power p a,opow_add]

end Googology.Y.One.ShiftRows
