import Googology.Ordinal.Cantor
import Mathlib.SetTheory.Ordinal.Veblen

/-! Independent semantic check on the syntactic descent proofs. -/
noncomputable section
namespace Googology.Veblen
open Ordinal
open Term

def denote : Term → Ordinal.{0}
  | Term.zero => 0
  | phi i a => veblen (denote i) (denote a)
  | sum a b => denote a + denote b

private theorem principal (i a : Term) : IsPrincipal (· + ·) (denote (phi i a)) := by
  obtain ⟨x, hx⟩ := veblen_mem_range_opow (denote i) (denote a)
  rw [denote, ← hx]
  exact isPrincipal_add_omega0_opow x

theorem sound {x y} (h : Less x y) : denote x < denote y := by
  induction h with
  | zero => exact veblen_pos
  | beforeSum _ ih => exact ih.trans_le le_self_add
  | properPrefix _ ih => exact lt_add_of_pos_right _ ih
  | sameHead _ ih => exact add_lt_add_right ih _
  | belowPhi _ _ ha hb => exact principal _ _ ha hb
  | sameIndex _ ih => exact veblen_right_strictMono _ ih
  | lowerIndex _ _ hi hx => exact veblen_lt_veblen_iff.mpr (.inr (.inl ⟨hi, hx⟩))
  | higherIndex _ _ hi hx => exact veblen_lt_veblen_iff.mpr (.inr (.inr ⟨hi, hx⟩))

end Googology.Veblen

namespace Googology.Cantor
open Ordinal
open scoped Ordinal

def denote : Term → Ordinal.{0}
  | .zero => 0
  | .cons e tail => ω ^ denote e + denote tail

theorem encode_value (a : Term) : Veblen.denote (encode a) = denote a := by
  induction a with
  | zero => rfl
  | cons e tail he ht =>
    cases tail with
    | zero => simp [encode, Veblen.denote, denote, he]
    | cons d r =>
      change veblen 0 (Veblen.denote (encode e)) + Veblen.denote (encode (.cons d r)) =
        ω ^ denote e + denote (.cons d r)
      rw [veblen_zero_apply, he, ht]

theorem sound {a b} (h : Less a b) : denote a < denote b := by
  rw [← encode_value, ← encode_value]
  exact Veblen.sound (strict h)

end Googology.Cantor
