import GoogologyProofs.Y.One.GraftBlock

noncomputable section
namespace Googology.Y.One.Graft
open Prime Triangle Ordinal

variable {p x y : State} (a : Acc program.Step p.val)

theorem base (l : (word x).length = 1) (b : Acc program.Step x.val) : index x b = 0 := by
  have h : word x = [1] := by
    have g := first x
    generalize word x = w at *
    match w with
    | [] => contradiction
    | _::w => simp at l;rw [l];exact congrArg (fun i => [i]) g
  apply le_bot_iff.mp
  apply (index_le b _).mpr
  rintro z ⟨d,_,eq⟩
  change instruction (word x) d = some (word z) at eq
  rw [h] at eq
  exact (z.property.1 (Option.some.inj eq).symm).elim

include a

theorem accessible (l : word x < [1,3]) (e : word y = attach p (word x)) :
    Acc program.Step y.val := by
  have b := (acc_iff x).mpr (through_three l.le)
  induction b generalizing y with
  | intro x _ ih =>
    have len := size x
    by_cases z : gap x = 0
    · have t : (word x).tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_tail,len,z])
      have same : y = p := Subtype.ext (Subtype.ext (by simpa [attach,t,word] using e))
      rwa [same]
    apply to_full
    constructor
    intro v h
    obtain ⟨u,s,f⟩ := recover l e len (Nat.pos_of_ne_zero z) h
    exact (acc_iff _).mpr (ih u s (lt_trans (sound s) l) f)

theorem rank (l : word x < [1,3]) (e : word y = attach p (word x))
    (b : Acc program.Step x.val) (c : Acc program.Step y.val) :
    index y c = index p a + index x b := by
  have wf := (acc_iff x).mpr b
  induction wf generalizing y with
  | intro x _ ih =>
    have len := size x
    by_cases z : gap x = 0
    · have t : (word x).tail = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_tail,len,z])
      have same : y = p := Subtype.ext (Subtype.ext (by simpa [attach,t,word] using e))
      subst y
      rw [base (by omega) b,add_zero]
    have pos := Nat.pos_of_ne_zero z
    have recur {u v} (s : machine.Step u x) (h : machine.Step v y)
        (f : word v = attach p (word u)) :
        index v (c.inv h) = index p a + index u (b.inv s) :=
      ih u s (lt_trans (sound s) l) f (b.inv s) (c.inv h)
    apply le_antisymm
    · apply (index_le c _).mpr
      intro v h
      obtain ⟨u,s,f⟩ := recover l e len pos h
      rw [recur s h f]
      exact (add_lt_add_iff_left _).mpr (index_lt _ b (sound s))
    · have lt (u) (s : machine.Step u x) : index p a + index u (b.inv s) < index y c := by
        obtain ⟨v,h,f⟩ := transport l e len pos s
        rw [← recur s h f]
        exact index_lt _ c (sound h)
      obtain ⟨u,s,_⟩ := chopped len pos
      have le := (le_add_right (le_refl (index p a))).trans (lt u s).le
      suffices h : index x b ≤ index y c - index p a from
        ((add_le_add_iff_left (index p a)).mpr h).trans_eq (Ordinal.add_sub_cancel_of_le le)
      apply (index_le b _).mpr
      intro w g
      apply (add_lt_add_iff_left (index p a)).mp
      rw [Ordinal.add_sub_cancel_of_le le]
      exact lt w g

theorem full_rank (l : word x < [1,3]) (e : word y = attach p (word x))
    (b : Acc program.Step x.val) (c : Acc program.Step y.val) :
    before c = before a * before b := by
  rw [power y c,rank a l e b c,power p a,power x b,opow_add]

end Googology.Y.One.Graft
