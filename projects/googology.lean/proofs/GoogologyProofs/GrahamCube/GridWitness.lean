import GoogologyProofs.GrahamCube.GridCheck

/-! Build a theorem for each concrete witness. Each conclusion is a literal
mask; the kernel checks the premise of rectangle or symmetry by reduction. -/
namespace GoogologyProofs.GrahamCube.Grid
open Lean Slice

def seedName (i : Nat) := Name.str `GoogologyProofs.GrahamCube.Grid.Seed s!"c{i}"

def tableName := `GoogologyProofs.GrahamCube.Grid.lookup

private def naturalList (xs : List Nat) : Expr :=
  let nat := mkConst ``Nat
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [.zero]) nat (mkRawNatLit x) t)
    (mkApp (mkConst ``List.nil [.zero]) nat)

def nums (line : String) : CoreM (List Nat) := do
  let some xs := (line.trimAscii.toString.splitOn " ").mapM String.toNat? | throwError "invalid witness"
  return xs

def witnesses (src wit : String) (stop := 4944) : CoreM Unit := do
  let rows := (wit.splitOn "\n").toArray
  let masks := (src.splitOn "\n").toArray
  let [tab] ← nums rows[0]! | throwError "missing table"
  addDecl (.defnDecl {
    name := tableName, levelParams := [], type := mkConst ``Nat,
    value := mkRawNatLit tab, hints := .abbrev, safety := .safe})
  let f := mkBVar 1
  let h := mkBVar 0
  let v := mkApp2 (mkConst ``value) f (mkConst tableName)
  let ht := mkApp (mkConst ``Best) (mkBVar 0)
  let refl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  for i in [1:stop+1] do
    let [p,n] ← nums masks[i-1]! | throwError "invalid mask {i}"
    let s::xs ← nums rows[i]! | throwError "missing witness {i}"
    let boolLit := fun k : Nat => mkConst (if k == 1 then ``Bool.true else ``Bool.false)
    let common := #[f,h,mkConst tableName,mkRawNatLit p,mkRawNatLit n]
    let pf ← if s == 2 then do
      let code::t::b::dest := xs | throwError "bad symmetry {i}"
      pure (mkAppN (mkConst ``symmetry) (common ++ #[mkRawNatLit code,mkRawNatLit t,boolLit b,naturalList dest,refl]))
    else pure (mkAppN (mkConst ``rectangle) (common ++ #[boolLit s] ++ xs.toArray.map mkRawNatLit ++ #[refl]))
    let goal := mkApp3 (mkConst ``Holds) v (mkRawNatLit p) (mkRawNatLit n)
    let wrap := fun g => mkForall `f .default (mkConst ``Paint) (mkForall `h .default ht g)
    addDecl (.thmDecl {
      name := seedName i, levelParams := [], type := wrap goal
      value := mkLambda `f .default (mkConst ``Paint) (mkLambda `h .default ht pf) })

end GoogologyProofs.GrahamCube.Grid
