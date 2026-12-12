import GoogologyProofs.BM4.PaddedRank

noncomputable section
namespace Googology.BM4
open Ordinal

namespace MarkedDomain

theorem path_lt {x y : Good} (p : engine.Steps x y) : value x < value y := by
  induction p with
  | single e => exact engine.rank_lt wf e
  | tail _ e ih => exact ih.trans (engine.rank_lt wf e)

theorem prefix_le {x y : Good} (p : x.val <+: y.val) : value x ≤ value y := by
  rcases (prefix_run p).cases_tail with eq | ⟨z,q,e⟩
  · exact (congrArg value (Subtype.ext eq.symm : x = y)).le
  · obtain ⟨u,r,b⟩ := lift (x := y) (Relation.TransGen.tail' q e)
    rw [show x = u from Subtype.ext b.symm]
    exact (path_lt r).le

/-- A suffix simulation leaves the whole leading tape available at
the end. This contributes its rank on the left of the ordinal sum. -/
theorem padded_add {x y z : Good} (start : x.val <+: z.val)
    (pads : Pads y.val z.val x.val.length) : value x + value y ≤ value z := by
  induction y using wf.induction generalizing z with
  | h y ih =>
    by_cases zero : value y = 0
    · rw [zero,add_zero];exact prefix_le start
    apply (Ordinal.add_le_iff zero).mpr
    intro a ha
    unfold value at ha
    rw [engine.rank_eq,Ordinal.lt_iSup_iff] at ha
    obtain ⟨⟨u,e⟩,l⟩ := ha
    obtain ⟨v,path,pre,more⟩ := pads.simulate_keep y.property z.property e
    obtain ⟨t,p,rfl⟩ := lift (x := z) path
    have short : x.val <+: z.val.dropLast := by
      have len := pads.len
      have ne : y.val ≠ [] := e.choose_spec.1
      have pos := List.length_pos_iff.mpr ne
      apply List.prefix_iff_getElem?.mpr
      intro i hi
      rw [List.getElem?_dropLast,ite_eq_left (by omega)]
      exact List.prefix_iff_getElem?.mp start _ hi
    have le : value x + a ≤ value x + value u :=
      add_le_add_right (Order.lt_succ_iff.mp l) _
    exact (le.trans (ih u e (short.trans pre) more)).trans_lt (path_lt p)

end MarkedDomain

namespace Cuts

theorem append_bound (h i j : ℕ) :
    boundary h i + boundary h j ≤ boundary h (i+1+j) := by
  unfold boundary
  rw [← MarkedDomain.generated,← MarkedDomain.generated,← MarkedDomain.generated]
  apply MarkedDomain.padded_add
  · change (diagonal h i).val <+: (diagonal h (i+1+j)).val
    suffices ∀ k, i ≤ k → (diagonal h i).val <+: (diagonal h k).val from this _ (by omega)
    intro k le
    induction le with
    | refl => exact List.prefix_rfl
    | @step k _ ih =>
      apply ih.trans
      change (expand (seed (h+1)) k) <+: (expand (seed (h+1)) (k+1))
      unfold expand
      rw [Function.iterate_succ_apply']
      exact grow_prefix _
  · change Pads (diagonal h j).val (diagonal h (i+1+j)).val (diagonal h i).val.length
    obtain ⟨lj,z,c⟩ := diagonal_shape h j
    obtain ⟨lt,_,d⟩ := diagonal_shape h (i+1+j)
    rw [(diagonal_shape h i).1]
    refine ⟨by omega,?_,?_⟩
    · intro a ha
      cases a with
      | zero => rw [z];exact Nat.zero_le _
      | succ a =>
        rw [(c a (by omega)).1,← Nat.add_assoc,(d (i+1+a) (by omega)).1]
    · intro a ha r u
      cases a with
      | zero => rw [z] at u;omega
      | succ a =>
        rw [(c a (by omega)).1] at u
        rw [← Nat.add_assoc,(d (i+1+a) (by omega)).2 r u,(c a (by omega)).2 r u]

theorem absorb {h : ℕ} {a : Ordinal.{0}} (lt : a < rowType h) :
    a + rowType h = rowType h := by
  rw [← limit] at lt ⊢
  rw [Ordinal.lt_iSup_iff] at lt
  obtain ⟨i,l⟩ := lt
  apply le_antisymm _ le_add_self
  rw [Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro j
  exact ((add_le_add_left l.le (boundary h j)).trans (append_bound h i j)).trans
    (Ordinal.le_iSup (boundary h) (i+1+j))

theorem successive (h : ℕ) : rowType h + rowType (h+1) = rowType (h+1) :=
  absorb (rowType_strict (Nat.lt_succ_self h))

end Cuts
end Googology.BM4
