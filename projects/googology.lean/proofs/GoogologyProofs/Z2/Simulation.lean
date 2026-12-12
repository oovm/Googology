import GoogologyProofs.Z2.Successor
import GoogologyProofs.VM.Realization

namespace Googology.Z2
open BM4 Ordinal

/-- A fixed-height restriction keeps the original natural instructions. -/
def rowVM (h : Nat) : VM (Rows h) Nat where
  exec x d y := vm.exec x.val d y.val

theorem row_paths (h) : (rowVM h).Steps = RowLt h := by
  funext x y
  apply propext
  constructor
  · intro p
    induction p with
    | single e => exact Relation.TransGen.single e
    | tail _ e ih => exact Relation.TransGen.tail ih e
  · intro p
    suffices ∀ {a b : State}, vm.Steps a b → ∀ (ha : vm.Steps a (seedAt (h+1)))
        (hb : vm.Steps b (seedAt (h+1))), (rowVM h).Steps ⟨a,ha⟩ ⟨b,hb⟩ from
      this p x.property y.property
    intro a b path
    induction path with
    | single e => exact fun _ _ => .single e
    | @tail b c _ e ih =>
      intro ha hc
      exact (ih ha (hc.head e)).tail e

theorem bounds_by_machines :
    type Y.Zero.Native.Earlier = pto ↔
      (∀ P : Presentation, ∃ h, ∃ D : P.machine.Descent (RowLt h), ∀ n, ∃ a, D.holds n a) ∧
      (∀ h, ∃ P : Presentation, ∃ D : (rowVM h).Descent P.earlier, ∀ a, ∃ n, D.holds a n) := by
  rw [equality_iff]
  apply and_congr
  · apply forall_congr'
    intro P
    apply exists_congr
    intro h
    have : IsWellOrder Nat P.machine.Steps := by rw [P.paths];infer_instance
    exact (show Nonempty (P.earlier ↪r RowLt h) ↔ Nonempty (P.machine.Steps ↪r RowLt h)
      by rw [P.paths]).trans VM.realized_iff
  · apply forall_congr'
    intro h
    apply exists_congr
    intro P
    have : IsWellOrder (Rows h) (rowVM h).Steps := by rw [row_paths];infer_instance
    exact (show Nonempty (RowLt h ↪r P.earlier) ↔ Nonempty ((rowVM h).Steps ↪r P.earlier)
      by rw [row_paths]).trans VM.realized_iff

def countColumns : (rowVM 0).Descent Natural.presentation.earlier where
  holds x n := x.val.val.length = n
  lower := by
    rintro s t _ rfl ⟨d,ne,e⟩
    have b := (below_seed_iff s.val 0).mp s.property
    have pos := List.length_pos_iff.mpr ne
    have z := Nat.eq_zero_of_le_zero (b (s.val.val.length-1) (by omega))
    have fixed : grow s.val.val = s.val.val := by simp only [grow,z]
    refine ⟨t.val.val.length,?_,rfl⟩
    change t.val.val.length < s.val.val.length
    rw [e,BM4.expand,Function.iterate_fixed fixed,List.length_dropLast]
    omega

def zeroDiagonal (n : Nat) : Rows 0 :=
  ⟨diagonal 0 n,.single ⟨n,by simp [seedAt,seed],rfl⟩⟩

def countDown : Natural.presentation.machine.Descent (RowLt 0) where
  holds n x := x = zeroDiagonal n
  lower := by
    rintro s t _ rfl e
    have lt : t < s := Natural.presentation.instruction.mp e
    exact ⟨zeroDiagonal t,rank_lt.mp (Cuts.increasing 0 lt),rfl⟩

theorem match_zero :
    (∀ x, ∃ n, countColumns.holds x n) ∧ (∀ n, ∃ x, countDown.holds n x) :=
  ⟨fun x => ⟨x.val.val.length,rfl⟩,fun n => ⟨zeroDiagonal n,rfl⟩⟩

end Googology.Z2
