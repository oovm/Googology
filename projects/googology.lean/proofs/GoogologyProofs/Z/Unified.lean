import GoogologyProofs.Z.FullRows

noncomputable section
namespace Googology.Z.Trial
open Arithmetic Uniform Ordinal

/-- The arithmetical comparison is unchanged in the translation from
    the row budget to a proof in the specified language. -/
theorem appears_sorted (n : Nat) (p : Z2.Formula) :
    Appears (.finite (n+1)) p ↔ Z2.Formula.arithmetic 2 p ∧ Sorts.accepts n p := by
  rw [appears_iff]
  exact and_congr_right fun a => (Sorts.admits n a).symm

theorem finite_orders (m : Nat) (h : 1 ≤ m) :
    zmsRank (.finite m) = Sorts.pto (m-1) ∧ zssRank [1,m] = Sorts.pto (m-1) := by
  rw [Sorts.exact_finite]
  exact positive m h

theorem omega_order : zmsRank .omega = Sorts.omega ∧ zssRank [1] = Sorts.omega := by
  rw [Sorts.exact_omega]
  exact limit

namespace Notation
variable {A : Type} [DecidableEq A] (N : Notation A)

theorem lower_segment (b : Bound) (α : O) :
    (∃ x, N.Data b x ∧ N.vm.ordinalRank N.terminates x = α) ↔
    ∃ x, N.vm.Steps x (N.write (.inl b)) ∧ N.vm.ordinalRank N.terminates x = α := by
  rw [N.data_spectrum,N.spectrum]

/-- Even a malformed word or an arbitrary ungenerated list of checks
    cannot raise the supremum. Here we include the root, so use rank
    itself, not its successor. -/
theorem all_ranks : (⨆ x, N.vm.ordinalRank N.terminates x) = Sorts.omega := by
  rw [Sorts.exact_omega,← limit_exact]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro x
    cases h : N.read x with
    | none =>
      rw [N.vm.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨_,i,e⟩
      change N.expand x i = _ at e
      simp [expand,h] at e
    | some s =>
      rw [← N.canonical h,N.exact_rank]
      rcases s with (b|⟨c,a⟩)
      · cases b with
        | omega => exact le_rfl
        | finite k =>
          change height (.finite k) ≤ _
          rw [omega_exact]
          exact (mono (Nat.le_succ k)).trans (Ordinal.le_iSup
            (fun n => height (.finite (n+1))) k)
      · cases r : c.rows with
        | none =>
          rw [rank,program.rank_eq]
          apply Ordinal.iSup_le
          rintro ⟨z,e⟩
          obtain ⟨_,_,g,_⟩ := (move_iff ..).mp e
          simp [r] at g
        | some k => exact (point_below r a (b := .omega) trivial).le
  · exact (N.exact_rank (.inl .omega)).ge.trans
      (Ordinal.le_iSup (N.vm.ordinalRank N.terminates) _)

theorem all_data : (⨆ x : {x // N.Data .omega x},
    Order.succ (N.vm.ordinalRank N.terminates x.val)) = Sorts.omega := by
  rw [Sorts.exact_omega,← limit_exact]
  refine le_antisymm (Ordinal.iSup_le fun x => Order.succ_le_iff.mpr
    ((N.data_spectrum .omega _).mp ⟨x.val,x.property,rfl⟩)) ?_
  apply le_of_not_gt
  intro l
  obtain ⟨x,h,t⟩ := (N.data_spectrum .omega _).mpr l
  exact (Order.lt_succ _).not_ge ((Ordinal.le_iSup
    (fun y : {y // N.Data .omega y} => Order.succ (N.vm.ordinalRank N.terminates y.val))
      ⟨x,h⟩).trans_eq t.symm)

end Notation

/-- The limit is attained at the root. Among data words the realized
    ranks form precisely its open initial segment. -/
theorem sequence_limit :
    (⨆ w, zssRank w) = Sorts.omega ∧
    (⨆ w : {w // zss.Data .omega w}, Order.succ (zssRank w.val)) = Sorts.omega ∧
    (∀ α, (∃ w, zss.vm.Steps w [1] ∧ zssRank w = α) ↔ α < Sorts.omega) :=
  ⟨zss.all_ranks,zss.all_data,fun α => by rw [Sorts.exact_omega]; exact word_exhaustion α⟩

end Googology.Z.Trial
