import Lean
import GoogologyProofs.GrahamCube.Resolution

namespace GoogologyProofs.GrahamCube.Grid
open Lean Slice

inductive Formula where
  | leaf (p n : Nat)
  | fork (l r : Formula)

def Formula.Sat (v : Nat → Bool) : Formula → Prop
  | .leaf p n => Holds v p n
  | .fork l r => l.Sat v ∧ r.Sat v

theorem goLeft (v : Nat → Bool) (l r : Formula) (h : Formula.Sat v (.fork l r)) : l.Sat v := h.1
theorem goRight (v : Nat → Bool) (l r : Formula) (h : Formula.Sat v (.fork l r)) : r.Sat v := h.2

structure Item where
  p : Nat
  n : Nat
  proof : Expr
  deriving Inhabited

private def proofOf (name : Name) := mkApp2 (mkConst name) (mkBVar 1) (mkBVar 0)

private def save (ht : Expr) (name : Name) (goal pf : Expr) : CoreM Expr := do
  let vt := mkForall .anonymous .default (mkConst ``Nat) (mkConst ``Bool)
  addDecl (.thmDecl {
    name, levelParams := []
    type := mkForall `v .default vt (mkForall `h .default ht goal)
    value := mkLambda `v .default vt (mkLambda `h .default ht pf) })
  return proofOf name

private def combine (i : Nat) (a b : Item) : Item :=
  ⟨eraseBit a.p i ||| b.p, a.n ||| eraseBit b.n i,
    mkApp8 (mkConst ``resolve) (mkBVar 1) (mkRawNatLit i)
      (mkRawNatLit a.p) (mkRawNatLit a.n) (mkRawNatLit b.p) (mkRawNatLit b.n) a.proof b.proof⟩

private partial def readInt (buf : ByteArray) (pos : Nat) : Nat × Nat :=
  let b := buf[pos]!.toNat
  if b < 128 then (b,pos+1) else
    let (w,j) := readInt buf (pos+1)
    (b-128 + w*128,j)

private def exprOf (a : Array Item) (i : Nat) : Expr :=
  mkApp2 (mkConst ``Formula.leaf) (mkRawNatLit a[i]!.p) (mkRawNatLit a[i]!.n)

private partial def tree (root : Name) (a : Array Item) (i j : Nat) : CoreM Expr := do
  let name := Name.str root s!"f{i}_{j}"
  let e ← if i+1 == j then pure (exprOf a i) else do
    let m := (i+j)/2
    pure (mkApp2 (mkConst ``Formula.fork) (← tree root a i m) (← tree root a m j))
  addDecl (.defnDecl {name, levelParams := [], type := mkConst ``Formula, value := e, hints := .abbrev, safety := .safe})
  return mkConst name

private partial def unpack (root : Name) (ht : Expr) (a : Array Item) (i j : Nat) (h : Expr)
    (res : Array Item) : CoreM (Array Item) := do
  let e := mkConst (Name.str root s!"f{i}_{j}")
  let pf ← save ht (Name.str root s!"h{i}_{j}") (mkApp2 (mkConst ``Formula.Sat) (mkBVar 1) e) h
  if i+1 == j then return res.push {a[i]! with proof := pf}
  let m := (i+j)/2
  let l := mkConst (Name.str root s!"f{i}_{m}")
  let r := mkConst (Name.str root s!"f{m}_{j}")
  let res ← unpack root ht a i m (mkApp4 (mkConst ``goLeft) (mkBVar 1) l r pf) res
  unpack root ht a m j (mkApp4 (mkConst ``goRight) (mkBVar 1) l r pf) res

/-- All inputs are explicit hypotheses in a balanced conjunction. -/
def replayGrid (m : Nat) (source : String) (buf : ByteArray)
    (offset := 0) (startIndex := 4949) (stop := buf.size) : CoreM Unit := do
  let root := Name.str `GoogologyProofs.GrahamCube.Grid s!"Case{m}"
  let mut a : Array Item := #[default]
  for line in source.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let some [p,n] := (line.splitOn " ").mapM String.toNat? | throwError "bad seed"
    a := a.push ⟨p,n,default⟩
  for k in [:4] do
    let bit := 1 <<< (2^k)
    a := a.push (if k < m then ⟨bit,0,default⟩ else ⟨0,bit,default⟩)
  let name := Name.str root "formula"
  let ht := mkApp2 (mkConst ``Formula.Sat) (mkBVar 0) (mkConst name)
  let mut db ← if offset == 0 then do
    let e ← tree root a 1 a.size
    addDecl (.defnDecl {name, levelParams := [], type := mkConst ``Formula, value := e, hints := .abbrev, safety := .safe})
    unpack root ht a 1 a.size (mkBVar 0) #[default]
  else do
    -- Recover masks from earlier theorems, using their proofs by name.
    let mut old : Array Item := #[default]
    for i in [1:a.size] do
      old := old.push {a[i]! with proof := proofOf (Name.str root s!"h{i}_{i+1}")}
    for i in [a.size:startIndex] do
      let prior := Name.str root s!"s{i}"
      let info ← getConstInfo prior
      let goal := info.type.bindingBody!.bindingBody!
      let some p := goal.appFn!.appArg!.rawNatLit? | throwError "missing positive literals"
      let some n := goal.appArg!.rawNatLit? | throwError "missing negative literals"
      old := old.push ⟨p,n,proofOf prior⟩
    pure old
  let mut pos := offset
  while pos < stop do
    let (start,u) := readInt buf pos
    let (count,j) := readInt buf u
    pos := j
    let mut c := db[start]!
    for _ in [:count] do
      let (k,w) := readInt buf pos
      let (pv,t) := readInt buf w
      pos := t
      c := if pv%2 == 0 then combine (pv/2) db[k]! c else combine (pv/2) c db[k]!
    let goal := mkApp3 (mkConst ``Holds) (mkBVar 1) (mkRawNatLit c.p) (mkRawNatLit c.n)
    let p ← save ht (Name.str root s!"s{db.size}") goal c.proof
    db := db.push {c with proof := p}
  if pos != stop then throwError "misaligned grid proof record"
  if stop != buf.size then return
  let _ ← save ht (Name.str root "refute") (mkConst ``False)
    (mkApp2 (mkConst ``Slice.empty) (mkBVar 1) db.back!.proof)

end GoogologyProofs.GrahamCube.Grid
