import GoogologyProofs.Z.Certified
import GoogologyProofs.Z.Reach
import GoogologyProofs.Z.FirstBound

noncomputable section
namespace Googology.Z
open Z2 Formula Arithmetic Uniform Ordinal

theorem Table.internal_of_induction {n : Nat} (l : 2 ≤ n) {p : Formula} (a : arithmetic 2 p)
    (h : Provable n (Form.include₂ (Arithmetic.inductionOn p))) : Table.Internal n p := by
  obtain ⟨C,d⟩ := Table.adjacent_proofs p a
  exact C.internal a l d h

namespace Trial

theorem appears_two (p : Formula) :
    Appears (.finite 2) p ↔ Formula.arithmetic 2 p ∧ First.TI p := by
  rw [appears_iff 1]
  exact and_congr_right fun a => First.evidence_iff a

theorem bounded_first : BoundedAt 1 (finitePTO 1) := by
  apply Table.bounded_of_internal
  intro p a h
  obtain ⟨C,d⟩ := Table.adjacent_proofs p a
  exact C.internal_first a d h

theorem two_exact : height (.finite 2) = finitePTO 1 :=
  (exact_iff 1 (absorb_above First.epsilon_lower)).mpr bounded_first

theorem bounded_higher (n : Nat) (l : 2 ≤ n) : BoundedAt n (finitePTO n) :=
  Table.bounded_of_internal (fun _ a h => Table.internal_of_induction l a h)

theorem higher_exact (n : Nat) (l : 2 ≤ n) : height (.finite (n+1)) = finitePTO n :=
  (higher_iff n l).mpr (bounded_higher n l)

/-- The VM and admission test are fixed; only the proof of the bound
    varies with the available quantifiers. -/
theorem finite_exact (n : Nat) : height (.finite (n+1)) = finitePTO n := by
  match n with
  | 0 => exact one_exact.trans zero_pto.symm
  | 1 => exact two_exact
  | k+2 => exact higher_exact (k+2) (by omega)

theorem three_exact : height (.finite 3) = Z2.pto :=
  (higher_exact 2 le_rfl).trans second_pto

theorem limit_exact : height .omega = omegaPTO :=
  omega_exact.trans ((congrArg iSup (funext finite_exact)).trans exhausted.symm)

abbrev zmsRank (b : Bound) := zms.vm.ordinalRank zms.terminates (.seed b)
abbrev zssRank (w : Word) := zss.vm.ordinalRank zss.terminates w

theorem finite_ranks {n : Nat} {α : O} (h : height (.finite n) = α) :
    zmsRank (.finite n) = α ∧ zssRank [1,n] = α :=
  ⟨(zms.exact_rank (.inl (.finite n))).trans h,(zss.exact_rank (.inl (.finite n))).trans h⟩

theorem positive (m : Nat) (h : 1 ≤ m) :
    zmsRank (.finite m) = finitePTO (m-1) ∧ zssRank [1,m] = finitePTO (m-1) := by
  apply finite_ranks
  simpa only [Nat.sub_add_cancel h] using finite_exact (m-1)

theorem one : zmsRank (.finite 1) = omega0 ∧ zssRank [1,1] = omega0 :=
  finite_ranks one_exact

theorem two : zmsRank (.finite 2) = finitePTO 1 ∧ zssRank [1,2] = finitePTO 1 :=
  finite_ranks two_exact

theorem two_lower : ε₀ ≤ zmsRank (.finite 2) ∧ ε₀ ≤ zssRank [1,2] := by
  rw [two.1,two.2]
  exact ⟨First.epsilon_lower,First.epsilon_lower⟩

theorem three : zmsRank (.finite 3) = Z2.pto ∧ zssRank [1,3] = Z2.pto :=
  finite_ranks three_exact

theorem higher (m : Nat) (h : 3 ≤ m) :
    zmsRank (.finite m) = finitePTO (m-1) ∧ zssRank [1,m] = finitePTO (m-1) := by
  exact positive m (by omega)

theorem limit : zmsRank .omega = omegaPTO ∧ zssRank [1] = omegaPTO :=
  ⟨(zms.exact_rank (.inl .omega)).trans limit_exact,
    (zss.exact_rank (.inl .omega)).trans limit_exact⟩

theorem limit_by_rows :
    zmsRank .omega = (⨆ n, zmsRank (.finite (n+1))) ∧
    zssRank [1] = ⨆ n, zssRank [1,n+1] := by
  have f (n : Nat) := finite_ranks (n := n+1) (α := height (.finite (n+1))) rfl
  constructor
  · exact (zms.exact_rank (.inl .omega)).trans (omega_exact.trans
      (congrArg iSup (funext fun n => (f n).1.symm)))
  · exact (zss.exact_rank (.inl .omega)).trans (omega_exact.trans
      (congrArg iSup (funext fun n => (f n).2.symm)))

end Trial
end Googology.Z
