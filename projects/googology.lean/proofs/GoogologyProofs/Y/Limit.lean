import GoogologyProofs.Y.Flat

noncomputable section
namespace Googology.Y
open Ordinal

/-- A family of actual initial segments. The domains can have different representations.
Only their images in the common comparison are required to exhaust the limit. -/
structure Exhaustion {S : Type} (r : S → S → Prop) where
  Layer : ℕ → Type
  lt : ∀ n, Layer n → Layer n → Prop
  well : ∀ n, IsWellOrder (Layer n) (lt n)
  map : ∀ n, InitialSeg (lt n) r
  cover : ∀ x, ∃ n a, map n a = x

namespace Exhaustion
variable {S : Type} {r : S → S → Prop} (e : Exhaustion r)

def size (n : ℕ) : Ordinal.{0} := by
  letI := e.well n
  exact type (e.lt n)

include e

theorem wellFounded : WellFounded r := by
  constructor
  intro x
  obtain ⟨n,a,rfl⟩ := e.cover x
  induction a using (e.well n).wf.induction with
  | h a ih =>
    constructor
    intro y hy
    obtain ⟨b,rfl⟩ := (e.map n).mem_range_of_rel hy
    exact ih b ((e.map n).map_rel_iff.mp hy)

theorem terminates {I : Type} (m : VM S I) (sound : m.Sound r) : m.Terminates :=
  Subrelation.wf (fun h => sound h) e.wellFounded

theorem limit [IsWellOrder S r] : type r = ⨆ n, e.size n := by
  apply le_antisymm
  · apply le_of_not_gt
    intro lt
    obtain ⟨x,eq⟩ := typein_surj r lt
    obtain ⟨n,a,rfl⟩ := e.cover x
    let _ := e.well n
    rw [typein_apply (e.map n)] at eq
    exact (typein_lt_type (e.lt n) a).not_ge (eq.symm ▸ Ordinal.le_iSup e.size n)
  · apply Ordinal.iSup_le
    intro n
    let _ := e.well n
    exact (e.map n).ordinal_type_le

theorem isLimit [IsWellOrder S r] (strict : StrictMono e.size) :
    Order.IsSuccLimit (type r) := by
  rw [e.limit,Ordinal.isSuccLimit_iff]
  have below (n : ℕ) : e.size n < ⨆ i, e.size i :=
    (strict (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup e.size (n+1))
  refine ⟨(zero_le.trans_lt (below 0)).ne',Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro a ha
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp ha
  exact (Order.succ_le_iff.mpr h).trans_lt (below n)

end Exhaustion

namespace Zero
open BM4

def boundary (h : ℕ) : Words := iso (seedAt (h+1))

theorem boundary_val (h : ℕ) : (boundary h).val = [1,h+2] := seed_word (h+1)

theorem boundary_rank (h : ℕ) : typein EarlierWord (boundary h) = rowType h := by
  rw [rowType_rank,rank_exact]
  exact typein_apply iso.toInitialSeg _

def slices : Exhaustion EarlierWord where
  Layer := Rows
  lt := RowLt
  well _ := inferInstance
  map h := (show InitialSeg (RowLt h) vm.Steps from
    ↑(PrincipalSeg.ofElement vm.Steps (seedAt (h+1)))).trans iso.toInitialSeg
  cover x := by
    obtain ⟨y,rfl⟩ := iso.surjective x
    have lt := typein_lt_type vm.Steps y
    rw [full_eq_sup,Ordinal.lt_iSup_iff] at lt
    obtain ⟨h,b⟩ := lt
    rw [rowType_rank,rank_exact,typein_lt_typein] at b
    exact ⟨h,⟨y,b⟩,rfl⟩

theorem isLimit : Order.IsSuccLimit (type EarlierWord) :=
  slices.isLimit rowType_strict

theorem diagonal_limit (h : ℕ) :
    (⨆ i, typein EarlierWord (iso (diagonal h i))) = typein EarlierWord (boundary h) := by
  rw [boundary_rank,← Cuts.limit]
  exact congrArg iSup (funext fun i =>
    (typein_apply iso.toInitialSeg (diagonal h i)).trans (rank_exact _).symm)

theorem epsilon_cut : typein EarlierWord (boundary 1) = ε₀ :=
  (boundary_rank 1).trans OneRow.rowType_one

end Zero
end Googology.Y
