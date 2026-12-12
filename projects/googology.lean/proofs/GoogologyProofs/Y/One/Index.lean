import GoogologyProofs.Y.One.Prime

noncomputable section
namespace Googology.Y.One.Prime
open Triangle Ordinal

variable {x y : State}

theorem path_iff (a : Acc program.Step y.val) : machine.Steps x y ↔ Earlier x y := by
  constructor
  · exact machine.sound_paths Earlier (fun _ _ e => sound e) (fun l r => lt_trans l r)
  have b := (acc_iff y).mpr a
  clear a
  induction b with
  | intro y _ ih =>
    intro l
    obtain ⟨z,e,alt⟩ := covers_one l
    rcases alt with rfl | small
    · exact .single e
    · exact (ih z e small).tail e

abbrev Lower (x : State) := {u : State // Earlier u x}
abbrev OrderOn (x : State) := Subrel Earlier (fun u => Earlier u x)

theorem order (a : Acc program.Step x.val) : IsWellOrder (Lower x) (OrderOn x) where
  wf := by
    let _ := belowOrder a
    let forget : Lower x → Triangle.Below x.val := fun u => ⟨u.val.val,u.property⟩
    exact Subrelation.wf (r := InvImage (Prior x.val) forget) (fun h => h)
      (InvImage.wf _ (IsWellOrder.wf (r := Prior x.val)))
  trichotomous _ _ h g :=
    Subtype.ext (Subtype.ext (Subtype.ext (le_antisymm (le_of_not_gt g) (le_of_not_gt h))))

def index (x : State) (a : Acc program.Step x.val) : Ordinal.{0} :=
  letI := order a
  type (OrderOn x)

theorem position (a : Acc program.Step x.val) (b : Acc program.Step y.val) (h : Earlier x y) :
    letI := order b
    index x a = typein (OrderOn y) ⟨x,h⟩ := by
  let _ := order a
  let _ := order b
  let e : OrderOn x ≃r Subrel (OrderOn y) (fun t => OrderOn y t ⟨x,h⟩) := {
    toEquiv := {
      toFun := fun t => ⟨⟨t.val,lt_trans t.property h⟩,t.property⟩
      invFun := fun t => ⟨t.val.val,t.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    map_rel_iff' := Iff.rfl }
  change type (OrderOn x) = _
  rw [← type_subrel]
  exact type_eq.mpr ⟨e⟩

theorem index_lt (a : Acc program.Step x.val) (b : Acc program.Step y.val) (h : Earlier x y) :
    index x a < index y b := by
  let _ := order b
  rw [position a b h]
  exact typein_lt_type _ _

theorem index_le (b : Acc program.Step y.val) (c : Ordinal.{0}) :
    index y b ≤ c ↔ ∀ x, ∀ e : machine.Step x y, index x (b.inv e) < c := by
  let _ := order b
  constructor
  · exact fun l _ e => (index_lt _ b (sound e)).trans_le l
  intro all
  apply le_of_not_gt
  intro lt
  obtain ⟨u,eq⟩ := typein_surj (OrderOn y) lt
  obtain ⟨v,e,r⟩ := covers_one u.property
  have l : Earlier v y := sound e
  have g : typein (OrderOn y) u ≤ typein (OrderOn y) ⟨v,l⟩ := by
    rcases r with eq | small
    · exact (congrArg (typein (OrderOn y)) (show u = ⟨v,l⟩ from Subtype.ext eq)).le
    · exact ((typein_lt_typein (OrderOn y)).mpr (show OrderOn y u ⟨v,l⟩ from small)).le
  rw [eq,← position (b.inv e) b l] at g
  exact (all v e).not_ge g

theorem copies_succ (v : List ℕ) (d) : copies v (d+1) = copies v d ++ v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change v ++ copies v (d+1) = (v ++ copies v d) ++ v
    rw [ih,List.append_assoc]

theorem copies_rank {u v : Term} (a : Acc program.Step u) (b : Acc program.Step v)
    (d) (eq : v.val = copies u.val d) : before b = before a * (↑d+1) := by
  induction d generalizing v with
  | zero =>
    obtain rfl : v = u := Subtype.ext eq
    simp
  | succ d ih =>
    rw [copies_succ] at eq
    let w : Term := ⟨_,prefix_standard v.property (show copies u.val d <+: v.val from ⟨_,eq.symm⟩)⟩
    have c : Acc program.Step w := copies_acc a d rfl
    rw [Offset.append_rank c a eq,ih c rfl,Nat.cast_succ,mul_add_one (before a) (↑d + 1)]

end Googology.Y.One.Prime
