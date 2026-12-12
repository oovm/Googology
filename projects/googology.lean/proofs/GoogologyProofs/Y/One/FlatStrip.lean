import GoogologyProofs.Y.One.StairLimit

noncomputable section
namespace Googology.Y.One.Period
open Triangle Prime Ordinal

variable {p z : Prime.State} (a : Acc program.Step p.val) (e : z.val.val = p.val.val ++ [2,4])

def Between (p z v : Prime.State) := p.val.val ≤ v.val.val ∧ Prime.Earlier v z
abbrev Strip (p z : Prime.State) := {v // Between p z v}
abbrev Inside (p z : Prime.State) := Subrel Prime.Earlier (Between p z)

include e in
theorem generated {v : List ℕ} (g : Flat.Standard v) :
    ∃ y : Prime.State, Prime.Earlier y z ∧ y.val.val = push p.val.val v := by
  induction g with
  | start h =>
    obtain ⟨d,rfl⟩ := h
    obtain ⟨y,b,f⟩ := branch e d
    exact ⟨y,sound ⟨d,b⟩,by simpa [diagonal,Flat.stair_word] using f⟩
  | next h step ih =>
    obtain ⟨d,ne,rfl⟩ := step
    obtain ⟨u,l,f⟩ := ih
    obtain ⟨y,b,g⟩ := push_branch h ne f d
    exact ⟨y,lt_trans (sound b) l,g⟩

def place (e : z.val.val = p.val.val ++ [2,4]) (x : BM4.Rows 1) : Strip p z := by
  let g := generated e ((Flat.generated_iff _).mpr ⟨x,rfl⟩)
  refine ⟨g.choose,?_,g.choose_spec.1⟩
  apply (below_iff (x := p.val) (y := g.choose.val)).mpr
  exact reach_prefix (legal g.choose.val.property) ⟨_,g.choose_spec.2.symm⟩

theorem placed (e : z.val.val = p.val.val ++ [2,4]) (x : BM4.Rows 1) :
    (place e x).val.val.val = push p.val.val (Zero.word x.val.val) :=
  (generated e ((Flat.generated_iff _).mpr ⟨x,rfl⟩)).choose_spec.2

include a e

theorem member (y : Strip p z) : Acc program.Step y.val.val :=
  accessible_of_path (by rw [paths];exact y.property.2) (boundary_acc a e)

theorem position (x : BM4.Rows 1) : index (place e x).val (member a e _) =
    index p a + BM4.rank x.val := rank a x (placed e x) _

theorem compare (x y : BM4.Rows 1) : Inside p z (place e x) (place e y) ↔ BM4.RowLt 1 x y := by
  constructor
  · intro l
    have g := index_lt (member a e (place e x)) (member a e (place e y)) l
    rw [position a e,position a e] at g
    exact BM4.rank_lt.mp ((add_lt_add_iff_left _).mp g)
  · intro l
    have b : index p a + BM4.rank x.val < index p a + BM4.rank y.val :=
      (add_lt_add_iff_left _).mpr (BM4.rank_lt.mpr l)
    rw [← position a e,← position a e] at b
    apply lt_of_not_ge (a := (place e x).val.val.val) (b := (place e y).val.val.val)
    intro h
    rcases h.lt_or_eq with h | h
    · exact lt_asymm b (index_lt (member a e _) (member a e _) h)
    · have q : place e y = place e x := Subtype.ext (Subtype.ext (Subtype.ext h))
      rw [q] at b
      exact lt_irrefl _ b

theorem onto (y : Strip p z) : ∃ x, place e x = y := by
  have b := member a e y
  have lo : index p a ≤ index y.val b := by
    rcases y.property.1.lt_or_eq with h | h
    · exact (index_lt a b h).le
    · have g : p = y.val := Subtype.ext (Subtype.ext h)
      have same {u v : Prime.State} (h : u = v) (b : Acc program.Step u.val)
          (c : Acc program.Step v.val) : index u b = index v c := by subst v;rfl
      exact (same g a b).le
  have hi := index_lt b (boundary_acc a e) y.property.2
  rw [boundary_index a e] at hi
  let r := index y.val b - index p a
  have lt : r < ε₀ := by
    apply (add_lt_add_iff_left (index p a)).mp
    rw [show index p a + r = index y.val b from Ordinal.add_sub_cancel_of_le lo]
    exact hi
  rw [← BM4.OneRow.rowType_one,BM4.rowType_rank,BM4.rank_exact] at lt
  obtain ⟨u,k⟩ := typein_surj BM4.vm.Steps (lt.trans (typein_lt_type _ _))
  let x : BM4.Rows 1 := ⟨u,(typein_lt_typein _).mp (k.trans_lt lt)⟩
  have eq := position a e x
  rw [show BM4.rank x.val = r from (BM4.rank_exact u).trans k,
    show index p a + r = index y.val b from Ordinal.add_sub_cancel_of_le lo] at eq
  refine ⟨x,Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
  exact le_antisymm
    (le_of_not_gt fun h => eq.not_gt (index_lt b (member a e _) h))
    (le_of_not_gt fun h => eq.not_lt (index_lt (member a e _) b h))

def iso (a : Acc program.Step p.val) (e : z.val.val = p.val.val ++ [2,4]) :
    BM4.RowLt 1 ≃r Inside p z where
  toEquiv := Equiv.ofBijective (place e) ⟨by
    intro x y h
    have g := position a e x
    rw [h,position a e] at g
    have k : BM4.rank y.val = BM4.rank x.val :=
      le_antisymm ((add_le_add_iff_left _).mp g.le) ((add_le_add_iff_left _).mp g.ge)
    rw [BM4.rank_exact,BM4.rank_exact] at k
    exact Subtype.ext (typein_injective _ k.symm),onto a e⟩
  map_rel_iff' := compare a e _ _

theorem strip_type : ∃ w : IsWellOrder (Strip p z) (Inside p z), @type _ (Inside p z) w = ε₀ := by
  let i := iso a e
  have w : IsWellOrder (Strip p z) (Inside p z) := {
    wf := Subrelation.wf (r := InvImage (BM4.RowLt 1) i.symm) (fun h => i.symm.map_rel_iff.mpr h)
      (InvImage.wf _ IsWellOrder.wf)
    trichotomous := fun _ _ h g =>
      Subtype.ext (Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt g) (le_of_not_gt h)))) }
  let _ := w
  exact ⟨w,(type_eq.mpr ⟨i.symm⟩).trans BM4.OneRow.rowType_one⟩

end Googology.Y.One.Period
