import Lean
import GoogologyProofs.GrahamCube.Resolution

/-! Generate ordinary theorem declarations from a resolution trace. The kernel
checks the bounds, disjoint flips, signs, pivot operations and resulting masks
by definitional equality. No evaluation oracle is used in the proof. -/

namespace GoogologyProofs.GrahamCube.Slice
open Lean

private structure Clause where
  p : Nat
  n : Nat
  proof : Expr
  deriving Inhabited

private def combine (i : Nat) (a b : Clause) : Clause :=
  ⟨eraseBit a.p i ||| b.p, a.n ||| eraseBit b.n i,
    mkApp8 (mkConst ``resolve) (mkBVar 1) (mkRawNatLit i)
      (mkRawNatLit a.p) (mkRawNatLit a.n) (mkRawNatLit b.p) (mkRawNatLit b.n) a.proof b.proof⟩

private def derive (db : Array Clause) (row : List Nat) : CoreM Clause := do
  let v := mkBVar 1
  let h := mkBVar 0
  match row with
  | 2 :: start :: tail =>
    let mut cur ← fetch start
    let ops := tail.toArray
    unless ops.size % 2 == 0 do throwError "missing pivot at {db.size}"
    for k in [:ops.size / 2] do
      let other ← fetch ops[2*k]!
      let pivot := ops[2*k+1]!
      cur := if pivot % 2 == 0 then combine (pivot/2) other cur else combine (pivot/2) cur other
    return cur
  | [s,x,y,z,w] =>
    unless s ≤ 1 do throwError "bad sign at {db.size}"
    let m := edges x y z w
    let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    let sign := mkConst (if s == 1 then ``Bool.true else ``Bool.false)
    return ⟨if s == 1 then m else 0, if s == 1 then 0 else m,
      mkApp8 (mkConst ``seed) v h (mkRawNatLit x) (mkRawNatLit y) (mkRawNatLit z) (mkRawNatLit w) refl sign⟩
  | _ => throwError "bad record at {db.size}"
where
  fetch (i : Nat) : CoreM Clause := do
    unless i > 0 && i < db.size do throwError "bad premise {i} at {db.size}"
    return db[i]!

/-- Line 1 is implicit (choose the colour of orbit 1). For every other line,
store the inferred masks with a checked theorem, sharing earlier derivations. -/
def replay (data : String) : CoreM Unit := do
  let v := mkBVar 1
  let h := mkBVar 0
  let vt := mkForall .anonymous .default (mkConst ``Nat) (mkConst ``Bool)
  let ht := mkApp (mkConst ``Avoids) (mkBVar 0)
  let mut db : Array Clause := #[default, ⟨2,0,mkApp2 (mkConst ``initial) v h⟩]
  for raw in data.splitOn "
" do
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    let some row := (line.splitOn " ").mapM String.toNat? | throwError "invalid number at {db.size}"
    let c ← derive db row
    let name := Name.str `GoogologyProofs.GrahamCube.Slice.Step s!"c{db.size}"
    let goal := mkApp3 (mkConst ``Holds) v (mkRawNatLit c.p) (mkRawNatLit c.n)
    addDecl (.thmDecl {
      name, levelParams := []
      type := mkForall `v .default vt (mkForall `h .default ht goal)
      value := mkLambda `v .default vt (mkLambda `h .default ht c.proof) })
    db := db.push {c with proof := mkApp2 (mkConst name) v h}

end GoogologyProofs.GrahamCube.Slice
