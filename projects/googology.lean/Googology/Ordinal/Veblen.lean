import Googology.Ordinal.Path

/-! Strict comparisons of binary Veblen terms. Sums are right-associated,
with a principal head and nonzero tail. A strict head win requires that
the rest also fits below the larger term; no sorting of addends is used.
Comparison derivations are distinct from the path order used to bound them. -/
namespace Googology.Veblen

inductive Term where
  | zero
  | phi (index arg : Term)
  | sum (head tail : Term)

open Term

inductive Less : Term → Term → Prop where
  | zero {i a} : Less .zero (phi i a)
  | beforeSum {x a b} : Less x a → Less x (sum a b)
  | properPrefix {a b} : Less zero b → Less a (sum a b)
  | sameHead {a x y} : Less x y → Less (sum a x) (sum a y)
  | belowPhi {a b i y} : Less a (phi i y) → Less b (phi i y) → Less (sum a b) (phi i y)
  | sameIndex {i x y} : Less x y → Less (phi i x) (phi i y)
  | lowerIndex {i j x y} : Less i j → Less x (phi j y) → Less (phi i x) (phi j y)
  | higherIndex {i j x y} : Less j i → Less (phi i x) y → Less (phi i x) (phi j y)

/-- Normal sums have at least two principals in non-increasing order.
Writing φᵢ(x) requires x < φᵢ(x), excluding fixed-point aliases. -/
def leading : Term → Term
  | sum h _ => h
  | t => t

inductive Normal : Term → Prop where
  | zero : Normal .zero
  | principal {i x} : Normal i → Normal x → Less x (phi i x) → Normal (phi i x)
  | more {i a tail} : Normal (phi i a) → Normal tail → tail ≠ .zero →
      (leading tail = phi i a ∨ Less (leading tail) (phi i a)) →
      Normal (sum (phi i a) tail)

def label : Term → Path.Tree
  | zero => .zero
  | phi i a => .node 1 (label i) (label a)
  | sum a b => .node 0 (label a) (label b)

theorem decreases {x y} (h : Less x y) : Path.Below (label x) (label y) := by
  induction h with
  | zero => exact .zero
  | beforeSum _ ih => exact .underLeft ih
  | properPrefix _ _ => exact .left
  | sameHead _ ih => exact .second ih
  | belowPhi _ _ h₁ h₂ => exact .prec (by decide) h₁ h₂
  | sameIndex _ ih => exact .second ih
  | lowerIndex _ _ h₁ h₂ => exact .first h₁ h₂
  | higherIndex _ _ _ ih => exact .underRight ih

def machine : VM Term Unit := ⟨fun y _ x => Less x y⟩

theorem terminates : machine.Terminates :=
  machine.terminates_of_rank Path.wellFounded label (fun h => decreases h)

theorem wellFounded : WellFounded Less :=
  machine.wellFounded_of_realizations terminates Eq (fun x => ⟨x, rfl⟩)
    (by rintro a b _ rfl h; exact ⟨a, .single ⟨(), h⟩, rfl⟩)

theorem normal_wellFounded : WellFounded (fun a b : {t // Normal t} => Less a.val b.val) :=
  InvImage.wf Subtype.val wellFounded

end Googology.Veblen
