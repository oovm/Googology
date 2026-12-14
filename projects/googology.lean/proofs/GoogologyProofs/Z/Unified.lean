import GoogologyProofs.Z.FullRows

noncomputable section
namespace Googology.Z.Trial
open Arithmetic Uniform Ordinal

/-- 在从行预算到所择语言中证明的翻译过程中，
    算术比较保持不变。 -/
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

/-- 即使是一个不合式的词或任意未生成出来的检查列表，
    也无法抬高上确界。这里我们把根包含在内，所以使用秩
    本身，而不是它的后继。 -/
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

/-- 该极限在根处被取到。在数据词之中，所实现的
    秩恰好构成它的开放初始段。 -/
theorem sequence_limit :
    (⨆ w, zssRank w) = Sorts.omega ∧
    (⨆ w : {w // zss.Data .omega w}, Order.succ (zssRank w.val)) = Sorts.omega ∧
    (∀ α, (∃ w, zss.vm.Steps w [1] ∧ zssRank w = α) ↔ α < Sorts.omega) :=
  ⟨zss.all_ranks,zss.all_data,fun α => by rw [Sorts.exact_omega]; exact word_exhaustion α⟩

end Googology.Z.Trial
