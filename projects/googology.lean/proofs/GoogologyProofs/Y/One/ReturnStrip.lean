import GoogologyProofs.Y.One.ReturnMap

noncomputable section
namespace Googology.Y.One.Return
open Prime Graft Ordinal

private theorem reflect {x y : State} (a : Acc program.Step x.val) (b : Acc program.Step y.val) :
    index x a < index y b ↔ Prime.Earlier x y := by
  refine ⟨fun l => ?_,index_lt a b⟩
  apply lt_of_not_ge (a := word x) (b := word y)
  intro g
  rcases g.lt_or_eq with h | e
  · exact lt_asymm l (index_lt b a h)
  · obtain rfl : y = x := Subtype.ext (Subtype.ext e)
    exact lt_irrefl _ l

theorem compare (x y : Source) : Period.Inside start endpoint (place x) (place y) ↔
    OrderOn start x y := by
  change Prime.Earlier (place x).val (place y).val ↔ Prime.Earlier x.val y.val
  rw [← reflect (target_acc _) (target_acc _),position,position,add_lt_add_iff_left,
    reflect (source_acc _) (source_acc _)]

theorem onto (y : Target) : ∃ x, place x = y := by
  let H := type Zero.Native.Earlier
  let b := target_acc y
  have lo : H ≤ index y.val b := by
    rw [show H = index start three_accessible from three_index.symm]
    rcases y.property.1.lt_or_eq with l | eq
    · exact (index_lt three_accessible b l).le
    · have same {u v : State} (h : u = v) (a : Acc program.Step u.val)
          (c : Acc program.Step v.val) : index u a = index v c := by subst v;rfl
      exact (same (Subtype.ext (Subtype.ext eq)) three_accessible b).le
  have hi : index y.val b < H + H := (index_lt b accessible y.property.2).trans_eq exact_index
  let r := index y.val b - H
  have eq : H + r = index y.val b := Ordinal.add_sub_cancel_of_le lo
  have lt : r < index start three_accessible := by
    rw [show index start three_accessible = H from three_index]
    exact (add_lt_add_iff_left H).mp (eq.trans_lt hi)
  let _ := order (x := start) three_accessible
  obtain ⟨x,g⟩ := typein_surj (OrderOn start) lt
  have f : index x.val (source_acc x) = r :=
    (Prime.position (source_acc x) three_accessible x.property).trans g
  have c : index (place x).val (target_acc _) = index y.val b := by
    rw [position,f];exact eq
  refine ⟨x,Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
  exact le_antisymm
    (le_of_not_gt fun h => c.not_gt (index_lt b (target_acc _) h))
    (le_of_not_gt fun h => c.not_lt (index_lt (target_acc _) b h))

def iso : OrderOn start ≃r Period.Inside start endpoint where
  toEquiv := Equiv.ofBijective place ⟨by
    intro x y h
    have g (u v : Source) (e : place u = place v) : word v.val ≤ word u.val := by
      apply le_of_not_gt
      intro t
      have q := (compare u v).mpr t
      rw [e] at q
      exact lt_irrefl (word (place v).val) q
    exact Subtype.ext (Subtype.ext (Subtype.ext (le_antisymm (g _ _ h.symm) (g _ _ h)))),onto⟩
  map_rel_iff' := compare _ _

theorem strip_type : ∃ w : IsWellOrder Target (Period.Inside start endpoint),
    @type _ (Period.Inside start endpoint) w = type Zero.Native.Earlier := by
  let _ := order (x := start) three_accessible
  have w : IsWellOrder Target (Period.Inside start endpoint) := {
    wf := Subrelation.wf (r := InvImage (OrderOn start) iso.symm) (fun h => iso.symm.map_rel_iff.mpr h)
      (InvImage.wf _ IsWellOrder.wf)
    trichotomous := fun _ _ h g =>
      Subtype.ext (Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt g) (le_of_not_gt h)))) }
  let _ := w
  exact ⟨w,(type_eq.mpr ⟨iso.symm⟩).trans three_index⟩

end Googology.Y.One.Return
