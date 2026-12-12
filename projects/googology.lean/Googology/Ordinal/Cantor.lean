import Googology.Ordinal.Veblen

/-! A nonempty CNF has a leading exponent and a possibly empty tail.
Coefficients are repeated adjacent powers. The strictly smaller head case
carries the remaining tail comparison, as required for ordinal sums. -/
namespace Googology.Cantor

inductive Term where
  | zero
  | cons (exponent tail : Term)

open Term

inductive Less : Term → Term → Prop where
  | zero {a b} : Less .zero (cons a b)
  | equalExponent {a x y} : Less x y → Less (cons a x) (cons a y)
  | smallerExponent {a b x y} : Less a b → Less x (cons b zero) → Less (cons a x) (cons b y)

inductive Normal : Term → Prop where
  | zero : Normal .zero
  | single {e} : Normal e → Normal (cons e zero)
  | more {e d r} : Normal e → Normal (cons d r) → (d = e ∨ Less d e) →
      Normal (cons e (cons d r))

def encode : Term → Veblen.Term
  | zero => .zero
  | cons e zero => .phi .zero (encode e)
  | cons e (cons d r) => .sum (.phi .zero (encode e)) (encode (cons d r))

theorem strict {a b} (h : Less a b) : Veblen.Less (encode a) (encode b) := by
  induction h with
  | @zero a b =>
    cases b with
    | zero => exact .zero
    | cons => exact .beforeSum .zero
  | @equalExponent a x y h ih =>
    cases y with
    | zero => cases h
    | cons =>
      cases x with
      | zero =>
        apply Veblen.Less.properPrefix
        rename_i d r
        cases r with
        | zero => exact .zero
        | cons => exact .beforeSum .zero
      | cons => exact .sameHead ih
  | @smallerExponent a b x y _ _ he ht =>
    cases x <;> cases y
    · exact .sameIndex he
    · exact .beforeSum (.sameIndex he)
    · exact .belowPhi (.sameIndex he) ht
    · exact .beforeSum (.belowPhi (.sameIndex he) ht)

theorem wellFounded : WellFounded Less :=
  Subrelation.wf (fun h => strict h) (InvImage.wf encode Veblen.wellFounded)

theorem normal_wellFounded : WellFounded (fun a b : {t // Normal t} => Less a.val b.val) :=
  InvImage.wf Subtype.val wellFounded

end Googology.Cantor
