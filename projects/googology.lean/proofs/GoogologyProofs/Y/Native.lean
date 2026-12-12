import GoogologyProofs.Y.Mountain
import GoogologyProofs.Y.Limit

namespace Googology.Y.Zero.Native
open BM4 Ordinal

def raw : VM (List ℕ) ℕ where
  exec w d u := w ≠ [] ∧ u = instruction w d

def entry (w : List ℕ) := ∃ h : ℕ, w = [1,h+1]
abbrev Standard := raw.Generated entry
abbrev Term := {w // Standard w}
def program : VM Term ℕ := raw.generated entry
abbrev Earlier (a b : Term) := a.val < b.val

theorem nonempty (s : Tape) : word s ≠ [] ↔ s ≠ [] := by
  rw [← List.length_pos_iff,word_length,List.length_pos_iff]

theorem generated_iff (w : List ℕ) : Standard w ↔ ∃ x : State, encode x = w := by
  constructor
  · intro g
    induction g with
    | start h =>
      obtain ⟨i,rfl⟩ := h
      exact ⟨seedAt i,seed_word i⟩
    | next _ e ih =>
      obtain ⟨x,rfl⟩ := ih
      obtain ⟨i,live,rfl⟩ := e
      have ne := (nonempty x.val).mp live
      exact ⟨BM4.next x i ne,(commute x ne i).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨h,p⟩ := x.property
    unfold encode
    generalize x.val = v at *
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .start ⟨h,seed_word h⟩
    | @head a b e path ih =>
      obtain ⟨d,live,rfl⟩ := e
      exact .next ih ⟨d,(nonempty b).mpr live,(commute ⟨b,h,path⟩ live d).symm⟩

def showWord (x : State) : Term := ⟨encode x,(generated_iff _).mpr ⟨x,rfl⟩⟩

theorem onto : Function.Surjective showWord := by
  intro w
  obtain ⟨x,e⟩ := (generated_iff _).mp w.property
  exact ⟨x,Subtype.ext e⟩

noncomputable def orderIso : vm.Steps ≃r Earlier where
  toEquiv := Equiv.ofBijective showWord ⟨fun _ _ h => faithful (congrArg Subtype.val h),onto⟩
  map_rel_iff' := word_order.symm

theorem exec_iff (x y : State) (d : ℕ) :
    program.exec (showWord x) d (showWord y) ↔ vm.exec x d y := by
  change (word x.val ≠ [] ∧ word y.val = instruction (word x.val) d) ↔
    (x.val ≠ [] ∧ y.val = expand x.val d)
  rw [nonempty]
  by_cases h : x.val ≠ []
  · rw [commute x h]
    exact and_congr_right fun _ => ⟨fun e =>
      congrArg Subtype.val (faithful (a₁ := y) (a₂ := BM4.next x d h) e),
      fun e => congrArg word e⟩
  · simp [h]

theorem step_iff (x y : State) : program.Step (showWord x) (showWord y) ↔ vm.Step x y :=
  exists_congr fun d => exec_iff y x d

instance : IsWellOrder Term Earlier where
  wf := by
    apply Subrelation.wf (r := InvImage vm.Steps orderIso.symm) _
      (InvImage.wf _ BM4.terminates.transGen)
    intro x y h
    exact orderIso.symm.map_rel_iff.mpr h
  trichotomous x y h k := Subtype.ext (le_antisymm (le_of_not_gt k) (le_of_not_gt h))

theorem sound : program.Sound Earlier := by
  intro x y e
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  exact step_lt ((step_iff a b).mp e)

theorem terminates : program.Terminates :=
  Subrelation.wf (fun h => sound h) (inferInstance : IsWellOrder Term Earlier).wf

theorem progress (x : Term) (live : x.val ≠ []) (d : ℕ) :
    ∃ y, program.exec x d y ∧ Earlier y x := by
  let y : Term := ⟨instruction x.val d,.next x.property ⟨d,live,rfl⟩⟩
  exact ⟨y,⟨live,rfl⟩,sound (a := y) (b := x) ⟨d,live,rfl⟩⟩

theorem paths : program.Steps = Earlier := by
  funext x y
  apply propext
  refine ⟨fun p => program.sound_paths Earlier sound (fun h k => lt_trans h k) p,?_⟩
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  intro lt
  have p : vm.Steps a b := word_order.mpr lt
  clear lt
  induction p with
  | single e => exact .single ((step_iff _ _).mpr e)
  | tail _ e ih => exact .tail ih ((step_iff _ _).mpr e)

theorem exact_rank (x : Term) : program.ordinalRank terminates x = typein Earlier x :=
  (program.covers_iff_rank terminates Earlier sound).mp
    ((program.covers_iff_paths Earlier terminates sound (fun h k => lt_trans h k)).mpr paths) x

theorem rank_eq (x : State) : program.ordinalRank terminates (showWord x) = BM4.rank x :=
  (exact_rank _).trans ((typein_apply orderIso.toInitialSeg x).trans (rank_exact x).symm)

def seedTerm (h : ℕ) : Term := ⟨[1,h+1],.start ⟨h,rfl⟩⟩

theorem seed_rank (h : ℕ) : program.ordinalRank terminates (seedTerm (h+1)) = rowType h := by
  rw [show seedTerm (h+1) = showWord (seedAt (h+1)) from
    Subtype.ext (seed_word (h+1)).symm,rank_eq,rowType_rank]

theorem epsilon : program.ordinalRank terminates (seedTerm 2) = ε₀ :=
  (seed_rank 1).trans OneRow.rowType_one

theorem orderType : type Earlier = ⨆ h, rowType h :=
  (Ordinal.type_eq.mpr ⟨orderIso.symm⟩).trans full_eq_sup

theorem isLimit : Order.IsSuccLimit (type Earlier) := by
  rw [orderType,← Zero.limit]
  exact Zero.isLimit

theorem stair_expansion (n : ℕ) : instruction [1,3] n = Flat.stair n := by
  rw [← seed_word 2]
  exact (commute (seedAt 2) (by simp [seedAt,seed]) n).trans (Flat.stair_word n)

theorem reaches_empty (run : ℕ → List ℕ) (start : Standard (run 0))
    (step : ∀ n, ∃ d, run (n+1) = instruction (run n) d) : ∃ n, run n = [] := by
  by_contra never
  have live (n) : run n ≠ [] := fun h => never ⟨n,h⟩
  have edge (n) : raw.Step (run (n+1)) (run n) := by
    obtain ⟨d,e⟩ := step n
    exact ⟨d,live n,e⟩
  have std (n) : Standard (run n) := by
    induction n with
    | zero => exact start
    | succ n ih => exact .next ih (edge n)
  exact program.no_infinite_run terminates (fun n => ⟨run n,std n⟩) edge

end Googology.Y.Zero.Native
