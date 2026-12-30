module

public import GoogologyProofs.Fusible.Profiles
public import GoogologyProofs.Fusible.InitialValues

/-! Exact integer values of the original (tame) recurrence. The three
exponents are closed natural expressions; none refer to f or its graph. -/

@[expose] public section
namespace Googology.Fusible
namespace Dyadic

def M : ℕ := 1541023937 + 1 + jump (tree 3) 1541023937
def N : ℕ := M + 1 + jump (tree 4) M
def P : ℕ := N + 1 + jump (tree 5) N

theorem exponent_four : depth (tree 5) = M := exponent_step (n := 3) exponent_three
theorem exponent_five : depth (tree 6) = N := exponent_step (n := 4) exponent_four
theorem exponent_six : depth (tree 7) = P := exponent_step (n := 5) exponent_five

theorem of_exponent {n d : ℕ} (h : depth (tree (n+1)) = d) : f n = tick d :=
  (f_integer n).trans (congrArg tick h)

end Dyadic
open Googology.Fusible.Dyadic

theorem f_three : f 3 = tick 1541023937 := by
  simpa only [Nat.cast_ofNat] using of_exponent (n := 3) exponent_three

theorem f_four : f 4 = tick M := by
  simpa only [Nat.cast_ofNat] using of_exponent (n := 4) exponent_four

theorem f_five : f 5 = tick N := by
  simpa only [Nat.cast_ofNat] using of_exponent (n := 5) exponent_five

theorem f_six : f 6 = tick P := by
  simpa only [Nat.cast_ofNat] using of_exponent (n := 6) exponent_six

end Googology.Fusible
