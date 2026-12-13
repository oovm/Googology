import GoogologyProofs.Y.One.TowerRank

noncomputable section
namespace Googology.Y.One.Tower
open Prime Graft Triangle Ordinal Double Batch

def height : ℕ → Ordinal.{0}
  | 0 => H
  | d+1 => H ^ height d

def ceiling := ⨆ d, height d

def chain : ℕ → ℕ → List ℕ
  | k, 0 => [k+2,k+5]
  | k, d+1 => [k+2,k+5] ++ chain (k+1) d

theorem root_pair (k) : Rooted [k+2,k+5] (k+2) := by
  refine ⟨by omega,rfl,fun i a b => ?_⟩
  change i < 2 at b
  rw [show i = 1 by omega]
  exact show k+2 < k+5 by omega

theorem action (k d) : Acts k (chain k d) (height d) := by
  induction d generalizing k with
  | zero => exact pair k
  | succ d ih =>
    rw [chain,height]
    exact ih (k+1) (root_pair k) Batch.one_lt (pair k)

theorem next (k d) : chain k (d+1) = chain k d ++ [k+d+1+2,k+d+1+5] := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    conv => rhs; lhs; rw [chain]
    rw [chain,ih,List.append_assoc,show k+1+d = k+(d+1) by omega]

theorem word_eq (d : ℕ) : word (Ladder.child d) = [1,3] ++ chain 0 d := by
  change Ladder.branch d = _
  induction d with
  | zero => rfl
  | succ d ih => rw [Ladder.next_pair,ih,next,List.append_assoc];simp [Nat.add_comm]

theorem rank (d) : ∃ a : Acc program.Step (Ladder.child d).val,
    before a = H * height d := by
  have g : Factor (chain 0 d) (height d) := action 0 d
  obtain ⟨b,h⟩ := g (p := Prime.seed 1) (z := Ladder.child d) three_accessible (word_eq d)
  exact ⟨b,h.trans (congrArg (· * height d) First.initial_type)⟩

theorem accessible : Acc program.Step Ladder.top.val :=
  Ladder.criterion.mpr (fun d => (rank (d+2)).choose)

theorem fixed : H ^ ceiling = ceiling := by
  have c : H ^ (⨆ d, height d) = ⨆ d, H ^ height d :=
    (isNormal_opow Batch.one_lt).leftOrdContinuous.map_ciSup bddAbove_of_small
  unfold ceiling
  rw [c]
  apply le_antisymm
  · exact Ordinal.iSup_le fun d => Ordinal.le_iSup height (d+1)
  · apply Ordinal.iSup_le
    intro d
    cases d with
    | zero =>
      have l := (isNormal_opow Batch.one_lt).strictMono.monotone Batch.one_lt.le
      rw [opow_one] at l
      exact l.trans (Ordinal.le_iSup (fun d => H ^ height d) 0)
    | succ d => exact Ordinal.le_iSup (fun i => H ^ height i) d

theorem least {α : Ordinal.{0}} (a : H ≤ α) (b : H ^ α ≤ α) : ceiling ≤ α := by
  apply Ordinal.iSup_le
  intro d
  induction d with
  | zero => exact a
  | succ d ih => exact ((isNormal_opow Batch.one_lt).strictMono.monotone ih).trans b

theorem absorb : H * ceiling = ceiling := by
  have h : 1 < ceiling := Batch.one_lt.trans_le (Ordinal.le_iSup height 0)
  have l : (1 : Ordinal) + ceiling = ceiling := by
    have b : ω ^ (H * ceiling) = ceiling := by
      rw [opow_mul,show ω ^ H = H from zero_fixed,fixed]
    simpa only [b] using
      (Ordinal.add_omega0_opow (a := 1) (b := H * ceiling) (by rw [b];exact h))
  have q := opow_add H 1 ceiling
  rw [l,opow_one,fixed] at q
  exact q.symm

theorem exact_rank : before accessible = ceiling := by
  rw [Ladder.limit]
  have h (d) : before (accessible.inv ⟨d,Ladder.step d⟩) = H * height d := (rank d).choose_spec
  simp_rw [h]
  rw [← Ordinal.mul_iSup]
  exact absorb

theorem exact_index : index Ladder.top accessible = ceiling := by
  have e : ω ^ ceiling = before accessible := by
    calc
      ω ^ ceiling = ω ^ (H * ceiling) := congrArg (ω ^ ·) absorb.symm
      _ = before accessible := by rw [opow_mul,show ω ^ H = H from zero_fixed,fixed,exact_rank]
  exact (isNormal_opow one_lt_omega0).strictMono.injective ((power Ladder.top accessible).symm.trans e.symm)

theorem through {x : Term} (h : x.val ≤ [1,3,2,5,4]) : Acc program.Step x := by
  rcases h.lt_or_eq with l | e
  · exact accessible_of_path (by rw [paths];exact l) accessible
  · rw [show x = Ladder.top.val from Subtype.ext e];exact accessible

theorem above : H < ceiling := by
  have g := (isNormal_opow Batch.one_lt).strictMono Batch.one_lt
  rw [opow_one] at g
  exact g.trans_le (Ordinal.le_iSup height 1)

theorem epsilon_eq : ceiling = epsilon (zeroIndex+1) := by
  have eps : ω ^ ceiling = ceiling := by
    exact (congrArg (fun z : Ordinal => ω ^ z) exact_index.symm).trans
      ((power Ladder.top accessible).symm.trans exact_rank)
  apply le_antisymm
  · have h : H < epsilon (zeroIndex+1) := by
      rw [show H = epsilon zeroIndex from epsilon_zero_type.symm]
      exact normal_epsilon.strictMono (by rw [← Order.succ_eq_add_one];exact Order.lt_succ _)
    apply Ordinal.iSup_le
    intro d
    suffices height d < epsilon (zeroIndex+1) from this.le
    induction d with
    | zero => exact h
    | succ d ih => exact isPrincipal_opow_epsilon _ h ih
  · obtain ⟨i,e⟩ := mem_range_epsilon.mpr eps
    have l : epsilon zeroIndex < epsilon i := by
      rw [e,epsilon_zero_type];exact above
    rw [← e,← Order.succ_eq_add_one]
    exact normal_epsilon.strictMono.monotone
      (Order.succ_le_iff.mpr (normal_epsilon.strictMono.lt_iff_lt.mp l))

theorem calibrated : before accessible = epsilon (zeroIndex+1) ∧
    index Ladder.top accessible = epsilon (zeroIndex+1) :=
  ⟨exact_rank.trans epsilon_eq,exact_index.trans epsilon_eq⟩

theorem cross_bound (a : Acc program.Step Cross.top) : epsilon (zeroIndex+1) < before a := by
  rw [← calibrated.1]
  exact Offset.rank_lt _ a (by change [1,3,2,5,4] < [1,3,3];decide)

end Googology.Y.One.Tower
