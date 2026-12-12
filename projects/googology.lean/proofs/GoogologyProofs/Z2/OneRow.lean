import GoogologyProofs.Z2.SelfPower

noncomputable section
namespace Googology.Z2.Hereditary
open Ordinal BM4 Digits

theorem epsilon_limit : Order.IsSuccLimit (ε₀ : O) := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(epsilon_pos _).ne',
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro a l
  rw [← OneRow.rowType_one,← Cuts.limit] at l ⊢
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l
  exact (Order.succ_le_iff.mpr h).trans_lt ((Cuts.increasing 1 (Nat.lt_succ_self n)).trans_le
    (Ordinal.le_iSup (Cuts.boundary 1) (n+1)))

theorem address_eq : presentation.earlier = Address presentation :=
  self_power.trans presentation.power_order

theorem restrict_rank {x : ℕ} {b : O} (l : b ≤ presentation.height)
    (h : Below presentation b (digit x)) :
    typein presentation.earlier x ≤ ω * ω ^ b := by
  obtain ⟨w,e⟩ := measure presentation b l
  let _ := w
  let A := {y // presentation.earlier y x}
  let R := Subrel presentation.earlier (fun y => presentation.earlier y x)
  let B := Digits.Earlier presentation b
  let D := Prod.Lex B (fun i j : ℕ => i < j)
  have read (i j : ℕ) : presentation.earlier i j ↔ Address presentation i j := by
    rw [address_eq]
  have keep (y : A) : Below presentation b (digit y.val) := by
    have r := (read _ _).mp y.property
    rcases r with t | ⟨u,_⟩
    · exact bounded_left h t
    · rwa [show digit y.val = digit x from congrArg Subtype.val u]
  let f := fun y : A => (⟨digit y.val,(decode presentation y.val).property.1,keep y⟩ :
    Slice presentation b)
  have mono : ∀ y z : A, R y z → D (f y,y.val) (f z,z.val) := by
    intro y z g
    change presentation.earlier y.val z.val at g
    have g := (read _ _).mp g
    rcases g with t | ⟨u,v⟩
    · exact .left _ _ t
    · have eq : f y = f z := Subtype.ext (congrArg (fun t : Digits.Vector presentation => t.val) u)
      rw [eq]
      exact .right _ v
  let emb : R ↪r D := RelEmbedding.ofMonotone (fun y => (f y,y.val)) mono
  have bound := emb.ordinal_type_le
  unfold R D B at bound
  rw [type_subrel,type_prod_lex,type_nat_lt,e] at bound
  exact bound

theorem rank_lt_epsilon (x : ℕ) : typein presentation.earlier x < ε₀ := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have small : Below presentation ε₀ (digit x) :=
      fun i h => outside (n := x) le_rfl (fun l => (ih i l).not_ge h)
    let u : Slice presentation ε₀ :=
      ⟨digit x,(decode presentation x).property.1,small⟩
    obtain ⟨b,l,k⟩ := Digits.bounded epsilon_limit u
    have low := epsilon_zero_le_of_omega0_opow_le fixed.le
    have mult := isPrincipal_mul_omega0_opow_opow (ε₀ : O)
    simp only [omega0_opow_epsilon] at mult
    exact (restrict_rank (x := x) (l.le.trans low) k).trans_lt
      (mult (omega0_lt_epsilon _) (isPrincipal_opow_epsilon _ (omega0_lt_epsilon _) l))

theorem height : presentation.height = ε₀ := by
  refine le_antisymm (le_of_not_gt ?_) (epsilon_zero_le_of_omega0_opow_le fixed.le)
  intro h
  obtain ⟨x,e⟩ := typein_surj presentation.earlier h
  exact (rank_lt_epsilon x).ne e

theorem match_one :
    (∀ x : Rows 1, ∃ m, (fromSegment (seedAt 2) presentation).holds x m) ∧
    (∀ m, ∃ x : Rows 1, (intoSegment (seedAt 2) presentation).holds m x) :=
  match_segment (height.trans (OneRow.rowType_one.symm.trans (rowType_rank 1)))

theorem one_machine : ∃ D : (rowVM 1).Descent presentation.earlier, ∀ x, ∃ m, D.holds x m :=
  ⟨fromSegment (seedAt 2) presentation,match_one.1⟩

theorem one_seed : Y.Zero.Native.program.ordinalRank Y.Zero.Native.terminates
    (Y.Zero.Native.seedTerm 2) = presentation.height :=
  (Y.Zero.Native.seed_rank 1).trans (OneRow.rowType_one.trans height.symm)

theorem strict_lower : ε₀ < pto := height.symm.trans_lt presentation.height_lt

theorem next_lower : epsilon 1 ≤ pto := by
  have l : epsilon 0 < epsilon ptoIndex := strict_lower.trans_eq epsilon_pto.symm
  have m := Y.One.Prime.normal_epsilon.strictMono
  have h : (1 : O) ≤ ptoIndex := by
    simpa using Order.succ_le_iff.mpr (m.lt_iff_lt.mp l)
  exact (m.monotone h).trans_eq epsilon_pto

end Googology.Z2.Hereditary
