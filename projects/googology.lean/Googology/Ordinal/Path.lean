import Googology.VM.Descent

/-! Binary lexicographic path order for proof labels. These are not the
syntax of the machines that use them. A smaller root may have larger
children than before, provided both are below the whole old tree. -/
namespace Googology.Path

inductive Tree where
  | zero
  | node (op : Nat) (left right : Tree)

open Tree

inductive Below : Tree → Tree → Prop where
  | zero {k a b} : Below .zero (node k a b)
  | left {k a b} : Below a (node k a b)
  | right {k a b} : Below b (node k a b)
  | underLeft {x k a b} : Below x a → Below x (node k a b)
  | underRight {x k a b} : Below x b → Below x (node k a b)
  | prec {j x y k a b} : j < k → Below x (node k a b) → Below y (node k a b) →
      Below (node j x y) (node k a b)
  | first {x y k a b} : Below x a → Below y (node k a b) →
      Below (node k x y) (node k a b)
  | second {y k a b} : Below y b → Below (node k a y) (node k a b)

private theorem base : Acc Below zero := by
  constructor
  intro y h
  cases h

private theorem join (k : Nat) {a b : Tree} (ha : Acc Below a) (hb : Acc Below b) :
    Acc Below (node k a b) := by
  induction k using Nat.strongRecOn generalizing a b with
  | ind k lower =>
    induction ha generalizing b with
    | intro a left smallerLeft =>
      induction hb with
      | intro b right smallerRight =>
        constructor
        intro t
        induction t with
        | zero => exact fun _ => base
        | node j x y hx hy =>
          intro step
          cases step with
          | left => exact Acc.intro _ left
          | right => exact Acc.intro _ right
          | underLeft h => exact left _ h
          | underRight h => exact right _ h
          | prec h u v => exact lower _ h (hx u) (hy v)
          | first h v => exact smallerLeft _ h (hy v)
          | second h => exact smallerRight _ h

theorem wellFounded : WellFounded Below := by
  constructor
  intro t
  induction t with
  | zero => exact base
  | node k _ _ l r => exact join k l r

end Googology.Path
