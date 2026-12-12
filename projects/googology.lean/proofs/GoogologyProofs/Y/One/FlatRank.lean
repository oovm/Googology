import GoogologyProofs.Y.One.FlatBlock

noncomputable section
namespace Googology.Y.One.Period
open Prime Triangle Ordinal

variable {p z : Prime.State} (a : Acc program.Step p.val)

theorem transport (x : BM4.Rows 1) (e : z.val.val = push p.val.val (Zero.word x.val.val))
    (d : ℕ) (ne : x.val.val ≠ []) :
    ∃ y : Prime.State, machine.Step y z ∧
      y.val.val = push p.val.val (Zero.word (BM4.next x.val d ne).val) := by
  have g := (Flat.generated_iff _).mpr ⟨x,rfl⟩
  have h := push_branch g ((Zero.Native.nonempty _).mpr ne) e d
  rw [Flat.commute x ne] at h
  exact h

theorem recover (x : BM4.Rows 1) (e : z.val.val = push p.val.val (Zero.word x.val.val))
    (ne : x.val.val ≠ []) {y} (s : machine.Step y z) :
    ∃ d, y.val.val = push p.val.val (Zero.word (BM4.next x.val d ne).val) := by
  have g := (Flat.generated_iff _).mpr ⟨x,rfl⟩
  obtain ⟨d,h⟩ := pull_branch g ((Zero.Native.nonempty _).mpr ne) e s
  rw [Flat.commute x ne] at h
  exact ⟨d,h⟩

include a

theorem accessible (x : BM4.Rows 1) (e : z.val.val = push p.val.val (Zero.word x.val.val)) :
    Acc program.Step z.val := by
  obtain ⟨x,l⟩ := x
  induction x using BM4.terminates.induction generalizing z with
  | h x ih =>
    by_cases ne : x.val = []
    · have same : z = p := Subtype.ext (Subtype.ext (by simpa [push,ne,Zero.word] using e))
      rwa [same]
    apply Prime.to_full
    constructor
    intro y s
    obtain ⟨d,h⟩ := recover ⟨x,l⟩ e ne s
    have step : BM4.vm.Step (BM4.next x d ne) x := ⟨d,ne,rfl⟩
    exact (acc_iff _).mpr (ih _ step (l.head step) h)

theorem rank (x : BM4.Rows 1) (e : z.val.val = push p.val.val (Zero.word x.val.val))
    (b : Acc program.Step z.val) :
    index z b = index p a + BM4.rank x.val := by
  obtain ⟨x,l⟩ := x
  induction x using BM4.terminates.induction generalizing z with
  | h x ih =>
    change z.val.val = push p.val.val (Zero.word x.val) at e
    change index z b = index p a + BM4.rank x
    by_cases ne : x.val = []
    · have same : z = p := Subtype.ext (Subtype.ext (by simpa [push,ne,Zero.word] using e))
      have zero : BM4.rank x = 0 := by
        rw [BM4.rank,BM4.vm.rank_eq]
        exact le_bot_iff.mp (Ordinal.iSup_le fun t => (t.property.choose_spec.1 ne).elim)
      subst z
      rw [zero,add_zero]
    have recur (d) (y : Prime.State) (s : machine.Step y z)
        (f : y.val.val = push p.val.val (Zero.word (BM4.next x d ne).val)) :
        index y (b.inv s) = index p a + BM4.rank (BM4.next x d ne) := by
      have step : BM4.vm.Step (BM4.next x d ne) x := ⟨d,ne,rfl⟩
      exact ih _ step (b.inv s) (l.head step) f
    apply le_antisymm
    · apply (index_le b _).mpr
      intro y s
      obtain ⟨d,f⟩ := recover ⟨x,l⟩ e ne s
      rw [recur d y s f]
      exact (add_lt_add_iff_left _).mpr (BM4.rank_lt.mpr (.single ⟨d,ne,rfl⟩))
    · have lt (d) : index p a + BM4.rank (BM4.next x d ne) < index z b := by
        obtain ⟨y,s,f⟩ := transport ⟨x,l⟩ e d ne
        rw [← recur d y s f]
        exact index_lt _ _ (sound s)
      have le := (le_add_right (le_refl (index p a))).trans (lt 0).le
      suffices h : BM4.rank x ≤ index z b - index p a from
        ((add_le_add_iff_left (index p a)).mpr h).trans_eq (Ordinal.add_sub_cancel_of_le le)
      rw [BM4.rank_eq _ ne]
      apply Ordinal.iSup_le
      intro d
      apply Order.succ_le_iff.mpr
      apply (add_lt_add_iff_left (index p a)).mp
      rw [Ordinal.add_sub_cancel_of_le le]
      exact lt d

theorem full_rank (x : BM4.Rows 1) (e : z.val.val = push p.val.val (Zero.word x.val.val)) :
    before (accessible a x e) = before a * ω ^ BM4.rank x.val := by
  rw [power z _,rank a x e,power p a,opow_add]

end Googology.Y.One.Period
