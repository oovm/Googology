import GoogologyProofs.Z2.ProductStep

namespace Googology.Z2.Presentation
open Ordinal
variable (P Q : Presentation)

abbrev lex := rel (Product.code P.code Q.code)

theorem lex_iff (x y : Nat) : P.lex Q x y ↔
    P.earlier x.unpair.1 y.unpair.1 ∨
      (x.unpair.1 = y.unpair.1 ∧ Q.earlier x.unpair.2 y.unpair.2) := by
  have h := Product.relation P.arith Q.arith x.unpair.1 x.unpair.2 y.unpair.1 y.unpair.2
  rwa [Nat.pair_unpair,Nat.pair_unpair] at h

theorem lex_recursive : ComputablePred (fun t : Nat × Nat => P.lex Q t.1 t.2) := by
  obtain ⟨f,cf,hf⟩ := ComputablePred.computable_iff.mp P.recursive
  obtain ⟨g,cg,hg⟩ := ComputablePred.computable_iff.mp Q.recursive
  have left (x y) : P.earlier x y ↔ f (x,y) = true := Iff.of_eq (congrFun hf (x,y))
  have right (x y) : Q.earlier x y ↔ g (x,y) = true := Iff.of_eq (congrFun hg (x,y))
  have x : Computable (fun t : Nat × Nat => t.1.unpair) := Primrec.unpair.to_comp.comp Computable.fst
  have y : Computable (fun t : Nat × Nat => t.2.unpair) := Primrec.unpair.to_comp.comp Computable.snd
  have lo := cf.comp ((Computable.fst.comp x).pair (Computable.fst.comp y))
  have hi := cf.comp ((Computable.fst.comp y).pair (Computable.fst.comp x))
  have same := cg.comp ((Computable.snd.comp x).pair (Computable.snd.comp y))
  apply ComputablePred.computable_iff.mpr
  refine ⟨_,lo.cond (Computable.const true) (hi.cond (Computable.const false) same),?_⟩
  funext t
  apply propext
  rw [lex_iff]
  generalize t.1.unpair = a
  generalize t.2.unpair = b
  rcases P.linear a.1 b.1 with h | h | h
  · simp [h,(left _ _).mp h]
  · have e := P.wf.irrefl.irrefl a.1
    have n := mt (left _ _).mpr e
    simp [← h,e,n,right]
  · have e : ¬P.earlier a.1 b.1 := fun l => P.wf.irrefl.irrefl _ (P.trans h l)
    have u : a.1 ≠ b.1 := fun eq => P.wf.irrefl.irrefl _ (eq ▸ h)
    simp [e,u,(left _ _).mp h,mt (left _ _).mpr e]

def product : Presentation where
  code := Product.code P.code Q.code
  arith := Product.arith P.arith Q.arith
  recursive := P.lex_recursive Q
  proof := Product.least_product P.arith Q.arith P.proof Q.proof
  linear x y := by
    change P.lex Q x y ∨ x = y ∨ P.lex Q y x
    rw [P.lex_iff Q x y,P.lex_iff Q y x]
    rcases P.linear x.unpair.1 y.unpair.1 with h | h | h
    · exact .inl (.inl h)
    · rcases Q.linear x.unpair.2 y.unpair.2 with l | l | l
      · exact .inl (.inr ⟨h,l⟩)
      · exact .inr (.inl (Nat.pairEquiv.symm.injective (Prod.ext h l)))
      · exact .inr (.inr (.inr ⟨h.symm,l⟩))
    · exact .inr (.inr (.inl h))
  trans := by
    intro x y z
    change P.lex Q x y → P.lex Q y z → P.lex Q x z
    intro l r
    rw [P.lex_iff Q x y] at l
    rw [P.lex_iff Q y z] at r
    rw [P.lex_iff Q x z]
    rcases l with l | ⟨e,l⟩ <;> rcases r with r | ⟨u,r⟩
    · exact .inl (P.trans l r)
    · exact .inl (by rw [← u];exact l)
    · exact .inl (by rw [e];exact r)
    · exact .inr ⟨e.trans u,Q.trans l r⟩

def productOrder : Prod.Lex P.earlier Q.earlier ≃r (P.product Q).earlier where
  toEquiv := Nat.pairEquiv
  map_rel_iff' := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    change P.lex Q (Nat.pair i j) (Nat.pair k l) ↔ _
    rw [P.lex_iff Q,Nat.unpair_pair,Nat.unpair_pair]
    constructor
    · rintro (h | ⟨rfl,h⟩)
      · exact .left _ _ h
      · exact .right _ h
    · intro h
      cases h with
      | left _ _ g => exact .inl g
      | right _ g => exact .inr ⟨rfl,g⟩

theorem product_height : (P.product Q).height = Q.height * P.height := by
  unfold height
  rw [type_eq.mpr ⟨(P.productOrder Q).symm⟩,type_prod_lex]

theorem product_paths (x y : Nat) : (P.product Q).machine.Steps x y ↔
    Prod.Lex P.earlier Q.earlier x.unpair y.unpair := by
  rw [(P.product Q).paths]
  exact ((P.productOrder Q).symm.map_rel_iff).symm

/-- The inner coordinate runs fastest; each new outer index starts another copy. -/
def powers : Nat → Presentation
  | 0 => P
  | n+1 => P.product (powers n)

theorem powers_height (n : Nat) : (P.powers n).height = P.height ^ ((n : Ordinal)+1) := by
  induction n with
  | zero => simp [powers]
  | succ n ih => rw [powers,product_height,ih,Nat.cast_succ,opow_add_one P.height (↑n + 1)]

end Googology.Z2.Presentation

namespace Googology.Z2
open Ordinal

theorem mul_closed {α β : Ordinal.{0}} (a : α < pto) (b : β < pto) : α * β < pto := by
  obtain ⟨P,h⟩ := lt_pto.mp a
  obtain ⟨Q,k⟩ := lt_pto.mp b
  have l := (Q.product P).height_lt
  rw [Presentation.product_height] at l
  grw [h.le,k.le]
  exact l

theorem omega_power_le : ω ^ ω ≤ pto := by
  have cont : ω ^ ω = ⨆ n : Nat, ω ^ (n : Ordinal) :=
    (apply_omega0_of_isNormal (isNormal_opow one_lt_omega0)).symm
  rw [cont]
  apply Ordinal.iSup_le
  intro n
  have h := (Natural.presentation.powers n).height_lt
  rw [Presentation.powers_height,Natural.height] at h
  exact ((isNormal_opow one_lt_omega0).strictMono (Order.lt_succ _)).le.trans
    (by rw [Order.succ_eq_add_one];exact h.le)

end Googology.Z2
