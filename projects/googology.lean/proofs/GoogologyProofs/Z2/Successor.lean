import GoogologyProofs.Z2.Transport
import GoogologyProofs.Z2.Comparison

namespace Googology.Z2
open Ordinal
namespace Presentation
variable (P : Presentation)

abbrev above := rel (Extend.code P.code)
theorem zero_first (x : Nat) : ¬P.above 0 x := by
  rw [above,Extend.relation P.arith];simp

theorem zero_last (x : Nat) : P.above (x+1) 0 := by
  rw [above,Extend.relation P.arith];simp

theorem shifted (x y : Nat) : P.above (x+1) (y+1) ↔ P.earlier x y := by
  rw [above,Extend.relation P.arith];simp [earlier]

theorem decidable_extension : ComputablePred (fun t : Nat × Nat => P.above t.1 t.2) := by
  obtain ⟨f,cf,hf⟩ := ComputablePred.computable_iff.mp P.recursive
  have eq (x y) : P.earlier x y ↔ f (x,y) = true := Iff.of_eq (congrFun hf (x,y))
  have positiveX : Computable (fun t : Nat × Nat => decide (0 < t.1)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.fst).decide.to_comp
  have positiveY : Computable (fun t : Nat × Nat => decide (0 < t.2)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide.to_comp
  have old := cf.comp ((Computable.pred.comp (Computable.fst (α := Nat) (β := Nat))).pair
    (Computable.pred.comp Computable.snd))
  apply ComputablePred.computable_iff.mpr
  refine ⟨_,positiveX.cond (positiveY.cond old (Computable.const true)) (Computable.const false),?_⟩
  funext t
  apply propext
  rcases t with ⟨_ | i,_ | j⟩ <;>
    simp [P.zero_first,P.zero_last,P.shifted,eq]

def extend : Presentation where
  code := Extend.code P.code
  arith := Extend.arith P.arith
  recursive := P.decidable_extension
  proof := Extend.least_extend P.arith P.proof
  linear x y := by
    change P.above x y ∨ x = y ∨ P.above y x
    cases x <;> cases y <;> simp [P.zero_first,P.zero_last,P.shifted]
    exact P.linear _ _
  trans := by
    intro x y z
    change P.above x y → P.above y z → P.above x z
    cases x <;> cases y <;> cases z <;> simp [P.zero_first,P.zero_last,P.shifted]
    exact fun a b => P.trans a b

def belowTop : P.earlier ≃r Subrel P.extend.earlier (fun n => P.extend.earlier n 0) where
  toEquiv := {
    toFun := fun n => ⟨n+1,P.zero_last n⟩
    invFun := fun n => n.val.pred
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨_ | n,h⟩
      · exact (P.zero_first _ h).elim
      · rfl }
  map_rel_iff' := P.shifted _ _

theorem top_rank : typein P.extend.earlier 0 = P.height := by
  rw [← type_subrel,type_eq.mpr ⟨P.belowTop.symm⟩]
  rfl

theorem extend_height : P.extend.height = Order.succ P.height := by
  rw [← P.top_rank]
  apply le_antisymm
  · apply le_of_not_gt
    intro l
    obtain ⟨n,e⟩ := typein_surj P.extend.earlier l
    have g := (typein_lt_typein P.extend.earlier).mp ((Order.lt_succ _).trans_eq e.symm)
    exact P.zero_first _ g
  · exact Order.succ_le_iff.mpr (typein_lt_type _ _)

theorem height_lt : P.height < pto :=
  (Order.lt_succ _).trans_le (P.extend_height ▸ height_le P.extend : Order.succ P.height ≤ pto)

def extendBy : Nat → Presentation
  | 0 => P
  | n+1 => (extendBy n).extend

theorem extendBy_height (n : Nat) : (P.extendBy n).height = P.height + n := by
  induction n with
  | zero => simp [extendBy]
  | succ n ih => rw [extendBy,extend_height,ih,Order.succ_eq_add_one,Nat.cast_succ,add_assoc]

theorem add_omega_le : P.height + ω ≤ pto := by
  rw [← iSup_natCast,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro n
  rw [← P.extendBy_height]
  exact height_le _

end Presentation

theorem omega_twice : ω + ω ≤ pto := by
  simpa only [Natural.height] using Natural.presentation.add_omega_le

theorem pto_limit : Order.IsSuccLimit pto := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(omega0_pos.trans_le Natural.lower).ne',
    Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro a l
  obtain ⟨P,h⟩ := lt_pto.mp l
  exact (Order.succ_le_iff.mpr h).trans_lt P.height_lt

theorem finite_cap_iff :
    pto ≤ type Y.Zero.Native.Earlier ↔
      ∀ P : Presentation, ∃ h, Nonempty (P.earlier ↪r BM4.RowLt h) := by
  rw [Y.Zero.Native.orderType]
  constructor
  · intro le P
    obtain ⟨h,b⟩ := Ordinal.lt_iSup_iff.mp (P.height_lt.trans_le le)
    exact ⟨h,type_le_iff'.mp b.le⟩
  · intro caps
    apply Ordinal.iSup_le
    intro P
    obtain ⟨h,e⟩ := caps P
    exact (type_le_iff'.mpr e).trans (Ordinal.le_iSup BM4.rowType h)

theorem equality_iff :
    type Y.Zero.Native.Earlier = pto ↔
      (∀ P : Presentation, ∃ h, Nonempty (P.earlier ↪r BM4.RowLt h)) ∧
      (∀ h, ∃ P : Presentation, Nonempty (BM4.RowLt h ↪r P.earlier)) := by
  rw [← finite_cap_iff,← lower_iff]
  exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩

end Googology.Z2
