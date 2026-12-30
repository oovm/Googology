import GoogologyProofs.GrahamCube.GridWitness

namespace GoogologyProofs.GrahamCube.Grid
open Slice

def Axes (v : Nat → Bool) (m : Nat) := ∀ k : Fin 4, v (2^k.val) = decide (k.val < m)

theorem cases_of_masks (v : Nat → Bool) (a : Holds v 2 0) (b : Holds v 20 2)
    (c : Holds v 4 18) (d : Holds v 16 262) : Axes v 2 ∨ Axes v 3 ∨ Axes v 4 := by
  have one : v 1 = true := by
    obtain ⟨i,hi⟩ := a
    rw [show 2 = 2^1 by rfl] at hi
    rw [Nat.testBit_two_pow] at hi
    simp at hi
    exact (congrArg v hi.1).trans hi.2
  have two : v 2 = true := by
    obtain ⟨i,hi⟩ := b
    obtain ⟨j,hj⟩ := c
    rw [show 2 = 2^1 by rfl,show 20 = 2^2 ||| 2^4 by rfl] at hi
    rw [show 4 = 2^2 by rfl,show 18 = 2^1 ||| 2^4 by rfl] at hj
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi hj
    rcases hi with ⟨e|e,h⟩|⟨e,h⟩ <;> subst i <;> rcases hj with ⟨e,g⟩|⟨e|e,g⟩ <;> subst j <;> simp_all
  have ord : v 8 = true → v 4 = true := by
    intro h
    obtain ⟨i,hi⟩ := d
    rw [show 16 = 2^4 by rfl,show 262 = 2^1 ||| 2^2 ||| 2^8 by rfl] at hi
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi
    rcases hi with ⟨e,g⟩|⟨(e|e)|e,g⟩ <;> subst i <;> simp_all
  have finish (m : Nat) (a : v 4 = decide (2 < m)) (b : v 8 = decide (3 < m))
      (k : 2 ≤ m) : Axes v m := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl|rfl|rfl|rfl
    · exact one.trans (decide_eq_true (by change 0 < m; omega)).symm
    · exact two.trans (decide_eq_true (by change 1 < m; omega)).symm
    · exact a
    · exact b
  cases h : v 8
  · cases g : v 4
    · exact .inl (finish 2 g h (by decide))
    · exact .inr (.inl (finish 3 g h (by decide)))
  · exact .inr (.inr (finish 4 (ord h) h (by decide)))

theorem axis (v : Nat → Bool) (m : Nat) (h : Axes v m) (k : Nat) (hk : decide (k < 4) = true) :
    Holds v (if k < m then 1 <<< (2^k) else 0) (if k < m then 0 else 1 <<< (2^k)) := by
  have e : v (2^k) = decide (k < m) := h ⟨k,of_decide_eq_true hk⟩
  refine ⟨2^k,?_⟩
  by_cases he : k < m <;> simp [he,e,Nat.shiftLeft_eq]

theorem branch (v : Nat → Bool) (a b : Formula) (l : a.Sat v) (r : b.Sat v) :
    Formula.Sat v (.fork a b) := ⟨l,r⟩

open Lean

/-- Assemble the already checked geometric clauses and four axis units into
exactly the formula consumed by the corresponding resolution proof. -/
private partial def assemble (root : Name) (v m : Expr) (i j : Nat) : Expr :=
  if i+1 == j then
    if i ≤ 4944 then mkApp2 (mkConst (seedName i)) (mkBVar 2) (mkBVar 1)
    else
      let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
      mkApp5 (mkConst ``axis) v m (mkBVar 0) (mkRawNatLit (i-4945)) refl
  else
    let mid := (i+j)/2
    let l := mkConst (Name.str root s!"f{i}_{mid}")
    let r := mkConst (Name.str root s!"f{mid}_{j}")
    mkApp5 (mkConst ``branch) v l r (assemble root v m i mid) (assemble root v m mid j)

def closeCase (m : Nat) : CoreM Unit := do
  let root := Name.str `GoogologyProofs.GrahamCube.Grid s!"Case{m}"
  let val := fun x => mkApp2 (mkConst ``value) x (mkConst tableName)
  let v := val (mkBVar 2)
  let a := mkRawNatLit m
  let proof := mkApp2 (mkConst (Name.str root "refute")) v (assemble root v a 1 4949)
  let f := mkConst ``Paint
  let h := mkApp (mkConst ``Best) (mkBVar 0)
  let u := mkApp2 (mkConst ``Axes) (val (mkBVar 1)) a
  let wrap := fun (b : Name → BinderInfo → Expr → Expr → Expr) p =>
    b `f .default f (b `h .default h (b `u .default u p))
  addDecl (.thmDecl {
    name := Name.str root "excluded", levelParams := []
    type := wrap mkForall (mkConst ``False), value := wrap mkLambda proof })


end GoogologyProofs.GrahamCube.Grid
