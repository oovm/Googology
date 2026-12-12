import GoogologyProofs.Z2.DigitOrder
import Mathlib.Logic.Godel.GodelBetaFunction

noncomputable section
namespace Googology.Z2.Digits
open Ordinal

def digit (x i : ℕ) : ℕ := if i < x.unpair.1 then Nat.beta x.unpair.2 i else 0

def decode (P : Presentation) (x : ℕ) : Vector P :=
  ⟨digit x,⟨x.unpair.1,fun _ hi => ite_eq_right (not_lt_of_ge hi)⟩,
    fun i hi => ((typein_lt_type P.earlier i).not_ge hi).elim⟩

theorem onto (P : Presentation) : Function.Surjective (decode P) := by
  intro u
  obtain ⟨n,e⟩ := u.property.1
  let l := (List.range n).map u.val
  have len : l.length = n := by simp [l]
  refine ⟨Nat.pair n (Nat.unbeta l),Subtype.ext (funext fun i => ?_)⟩
  change digit _ _ = _
  simp only [digit,Nat.unpair_pair]
  split
  next h =>
    have v := Nat.beta_unbeta_coe l ⟨i,by omega⟩
    simpa [l] using v
  next h => exact (e i (le_of_not_gt h)).symm

def Address (P : Presentation) (x y : ℕ) :=
  Before P (decode P x) (decode P y) ∨ (decode P x = decode P y ∧ x < y)

abbrev Double (P : Presentation) := Prod.Lex (Before P) (fun i j : ℕ => i < j)

def embed (P : Presentation) : Address P ↪r Double P where
  toFun x := (decode P x,x)
  inj' _ _ h := congrArg Prod.snd h
  map_rel_iff' := by
    intro x y
    change Double P (decode P x,x) (decode P y,y) ↔ _
    unfold Address
    generalize decode P x = a
    generalize decode P y = b
    constructor
    · intro h
      cases h with
      | left _ _ g => exact .inl g
      | right _ g => exact .inr ⟨rfl,g⟩
    · rintro (g | ⟨rfl,g⟩)
      · exact .left _ _ g
      · exact .right _ g

instance addressOrder (P : Presentation) : IsWellOrder ℕ (Address P) where
  wf := Subrelation.wf (r := InvImage (Double P) (embed P))
    (fun h => (embed P).map_rel_iff.mpr h) (InvImage.wf _ IsWellOrder.wf)
  trichotomous _ _ h g := (embed P).injective
    ((inferInstance : IsWellOrder _ (Double P)).trichotomous _ _
      (fun l => h ((embed P).map_rel_iff.mp l)) (fun l => g ((embed P).map_rel_iff.mp l)))

def sectionMap (P : Presentation) : Before P ↪r Address P :=
  RelEmbedding.ofMonotone (Function.surjInv (onto P)) (by
    intro a b h
    left
    rwa [Function.surjInv_eq (onto P) a,Function.surjInv_eq (onto P) b])

theorem infinite_height (P : Presentation) : ω ≤ P.height := by
  by_contra! l
  obtain ⟨n,e⟩ := lt_omega0.mp l
  have c := congrArg Ordinal.card e
  simp [Presentation.height] at c
  exact Cardinal.natCast_lt_aleph0.ne c.symm

theorem address_height (P : Presentation) : type (Address P) = ω ^ P.height := by
  apply le_antisymm
  · have h := (embed P).ordinal_type_le
    unfold Double at h
    rw [type_prod_lex,type_nat_lt,height] at h
    have e : ω * ω ^ P.height = ω ^ P.height := by
      calc
        _ = ω ^ ((1 : O)+P.height) := by rw [opow_add,opow_one]
        _ = _ := by rw [one_add_of_omega0_le (infinite_height P)]
    exact h.trans_eq e
  · rw [← height P]
    exact (sectionMap P).ordinal_type_le

end Googology.Z2.Digits
