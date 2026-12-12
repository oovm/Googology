import GoogologyProofs.Y.One.Width

noncomputable section
namespace Googology.Y.One.First
open BM4 BM4.MarkedDomain Ordinal Triangle

theorem branch_bound (h d : ℕ) :
    Pads (BM4.expand (taper (h+1)) d) (diagonal h (h+d)).val 0 := by
  obtain ⟨len,c⟩ := taper_expanded h d
  obtain ⟨size,_,cols⟩ := diagonal_shape h (h+d)
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    rw [(c i hi).1,Nat.zero_add]
    cases i with
    | zero => simp
    | succ i => rw [(cols i (by omega)).1];exact min_le_right _ _
  · intro i hi r l
    rw [(c i hi).1] at l
    rw [Nat.zero_add,Nat.zero_add,(c i hi).2 r l]
    cases i with
    | zero => omega
    | succ i => exact (cols i (by omega)).2 r (by omega)

/-- Each direct expansion is bounded by a diagonal of height h. The
unexpanded last column alone needs h+1 rows. -/
theorem power_exact (h : ℕ) : height (powers (h+1)) = rowType h := by
  refine le_antisymm ?_ (lower h)
  rw [power_height,value,engine.rank_eq]
  apply Ordinal.iSup_le
  rintro ⟨x,d,_,e⟩
  apply Order.succ_le_iff.mpr
  apply lt_of_le_of_lt _ (Cuts.upper h (h+d))
  unfold Cuts.boundary
  rw [← MarkedDomain.generated]
  apply padded (o := 0)
  rw [e]
  exact branch_bound h d

theorem power_seed (h : ℕ) : height (powers (h+1)) =
    Zero.Native.program.ordinalRank Zero.Native.terminates (Zero.Native.seedTerm (h+1)) :=
  (power_exact h).trans (Zero.Native.seed_rank h).symm

theorem power_acc (n : ℕ) : Acc program.Step (powerTerm n) :=
  three_accessible.inv ⟨n,routes.lift n⟩

def beforeIso (n : ℕ) : Prior (powerTerm n) ≃r Subrel Less (fun a => Less a (powers n)) where
  toEquiv := {
    toFun := fun x =>
      let l : (powerTerm n).val < [1,3] :=
        One.sound (a := powerTerm n) (b := One.seed 1) ⟨n,routes.lift n⟩
      ⟨⟨x.val.val,(full_domain x.val).mpr (le_of_lt (lt_trans x.property l))⟩,x.property⟩
    invFun := fun x => ⟨asTerm x.val,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

theorem power_type (h : ℕ) : before (power_acc (h+1)) = rowType h := by
  let _ := belowOrder (power_acc (h+1))
  change type (Prior (powerTerm (h+1))) = _
  rw [type_eq.mpr ⟨beforeIso (h+1)⟩,type_subrel,← exact_height,power_exact]

end Googology.Y.One.First
